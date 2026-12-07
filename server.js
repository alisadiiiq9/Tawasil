import express from 'express';import helmet from 'helmet';import rateLimit from 'express-rate-limit';
import jwt from 'jsonwebtoken';import {WebSocketServer} from 'ws';import admin from 'firebase-admin';
import crypto from 'node:crypto';import http from 'node:http';
const {PORT=3000,JWT_SECRET,ORIGIN='http://localhost:8080',FIREBASE_SERVICE_ACCOUNT,FIREBASE_PROJECT_ID='asave-19e7c',CF_TURN_KEY_ID,CF_TURN_API_TOKEN,TURN_URLS,TURN_SECRET}=process.env;
const ORIGINS=ORIGIN.split(',').map(x=>x.trim().replace(/\/$/,''));
if(!JWT_SECRET||JWT_SECRET.length<32)throw new Error('JWT_SECRET must be 32+ chars');
let cred;try{const sa=FIREBASE_SERVICE_ACCOUNT&&JSON.parse(FIREBASE_SERVICE_ACCOUNT);if(sa)sa.private_key=sa.private_key.replace(/\\n/g,'\n');cred=sa?admin.credential.cert(sa):admin.credential.applicationDefault()}
catch(e){throw new Error('Firebase credentials missing: set FIREBASE_SERVICE_ACCOUNT (one-line JSON) or GOOGLE_APPLICATION_CREDENTIALS (file path)')}
admin.initializeApp({projectId:FIREBASE_PROJECT_ID,credential:cred});
const db=admin.firestore(),FV=admin.firestore.FieldValue,col=n=>db.collection(n);

/* ---- helpers ---- */
const err=(m,c=400)=>Object.assign(new Error(m),{status:c});
const wrap=f=>(q,s)=>f(q,s).catch(e=>{if(e.code===6)e=err('مستخدم مسبقاً',409);if(!e.status)console.error(e.message);s.status(e.status||500).json({error:e.status?e.message:'خطأ في الخادم'})});
const isU=s=>typeof s==='string'&&/^[a-z0-9_]{4,20}$/.test(s),isS=(s,n)=>typeof s==='string'&&s.length>0&&s.length<=n;
const chkId=i=>{if(typeof i!=='string'||!/^[A-Za-z0-9_]{1,80}$/.test(i))throw err('معرّف غير صالح')};
const prof=(id,d)=>({id,name:d.name,username:d.username,pub:d.pub,hideSeen:!!d.hideSeen,seen:d.hideSeen?0:d.seen});
const fid=(a,b)=>[a,b].sort().join('_');
const pc=(id,{wk,...x})=>({id,...x,admins:x.admins||[]});
const SK=crypto.createHash('sha256').update('wk:'+(process.env.CHAT_KEY_SECRET||JWT_SECRET)).digest();
const encSrv=t=>{const iv=crypto.randomBytes(12),c=crypto.createCipheriv('aes-256-gcm',SK,iv),x=Buffer.concat([c.update(t,'utf8'),c.final()]);return Buffer.concat([iv,c.getAuthTag(),x]).toString('base64')};
const decSrv=b=>{const x=Buffer.from(b,'base64'),d=crypto.createDecipheriv('aes-256-gcm',SK,x.subarray(0,12));d.setAuthTag(x.subarray(12,28));return Buffer.concat([d.update(x.subarray(28)),d.final()]).toString('utf8')};
const GK=/^[A-Za-z0-9+/]{43}=$/;
const friendsOf=async u=>(await col('friends').where('m','array-contains',u).get()).docs.map(d=>d.data().m.find(x=>x!==u));
const scrypt=(s,salt)=>new Promise((r,j)=>crypto.scrypt(s,salt,32,{N:16384},(e,k)=>e?j(e):r(k)));
const hashAuth=async a=>{const s=crypto.randomBytes(16);return s.toString('hex')+':'+(await scrypt(a,s)).toString('hex')};
const checkAuth=async(a,h)=>{const[s,k]=h.split(':'),x=await scrypt(a,Buffer.from(s,'hex'));return crypto.timingSafeEqual(x,Buffer.from(k,'hex'))};
const token=uid=>jwt.sign({uid},JWT_SECRET,{algorithm:'HS256',expiresIn:'30d'});
const auth=(q,s,n)=>{try{q.uid=jwt.verify((q.headers.authorization||'').slice(7),JWT_SECRET,{algorithms:['HS256']}).uid;n()}catch{s.status(401).json({error:'غير مصرح'})}};
async function access(uid,id){chkId(id);
 if(id.startsWith('d_')){const p=id.split('_');if(p.length!==3||!p.includes(uid)||p[1]===p[2]||!(await col('friends').doc(fid(p[1],p[2])).get()).exists)throw err('ممنوع',403);return{type:'dm',ids:[p[1],p[2]]}}
 const d=await col('chats').doc(id).get();if(!d.exists||!d.data().members.includes(uid))throw err('ممنوع',403);return{...d.data(),ids:d.data().members}}

/* ---- realtime (WebSocket) ---- */
const conns=new Map(),push=(ids,o)=>{const m=JSON.stringify(o);for(const i of new Set(ids))for(const w of conns.get(i)||[])w.readyState===1&&w.send(m)};

/* ---- app ---- */
const app=express();app.disable('x-powered-by');app.use(helmet());if(process.env.TRUST_PROXY)app.set('trust proxy',1);app.get('/health',(q,s)=>s.json({ok:1}));
app.use((q,s,n)=>{if(ORIGINS.includes(q.headers.origin))s.set({'Access-Control-Allow-Origin':q.headers.origin,'Access-Control-Allow-Headers':'Content-Type,Authorization','Access-Control-Allow-Methods':'GET,POST,PUT,PATCH,DELETE',Vary:'Origin'});if(q.method==='OPTIONS')return s.sendStatus(204);n()});
app.use(express.json({limit:'400kb'}));app.use(rateLimit({windowMs:6e4,limit:240}));
const strict=rateLimit({windowMs:15*6e4,limit:20}),r=express.Router();

app.get('/api/salt',wrap(async(q,s)=>{const u=String(q.query.u||'').toLowerCase();let salt=crypto.createHmac('sha256',JWT_SECRET).update('salt:'+u).digest().subarray(0,16).toString('base64');
 if(isU(u)){const n=await col('usernames').doc(u).get();if(n.exists&&n.data().uid)salt=(await col('priv').doc(n.data().uid).get()).data().salt}s.json({salt})}));
app.post('/api/register',strict,wrap(async(q,s)=>{const{username:u,name,auth:a,salt,pub,encPriv,ring}=q.body||{};
 if(!isU(u)||!isS(name,40)||!/^[0-9a-f]{64}$/.test(a||'')||!isS(salt,40)||!isS(pub,1000)||!isS(encPriv,4000)||!isS(ring,200000))throw err('بيانات غير صالحة');
 const id=col('users').doc().id,b=db.batch(),seen=Date.now();b.create(col('usernames').doc(u),{uid:id});b.create(col('users').doc(id),{username:u,name,pub,seen,hideSeen:false});
 b.create(col('priv').doc(id),{salt,encPriv,ring,ah:await hashAuth(a)});await b.commit();s.json({token:token(id),me:prof(id,{username:u,name,pub,seen})})}));
app.post('/api/login',strict,wrap(async(q,s)=>{const{username:u,auth:a}=q.body||{},bad=err('بيانات الدخول غير صحيحة',401);
 if(!isU(u)||!/^[0-9a-f]{64}$/.test(a||''))throw bad;const n=await col('usernames').doc(u).get(),uid=n.exists&&n.data().uid;
 if(!uid){await scrypt(a,Buffer.alloc(16));throw bad}const[p,m]=await Promise.all([col('priv').doc(uid).get(),col('users').doc(uid).get()]);
 if(!(await checkAuth(a,p.data().ah)))throw bad;const{salt,encPriv,ring}=p.data();s.json({token:token(uid),priv:{salt,encPriv,ring},me:prof(uid,m.data())})}));
app.use('/api',auth,r);

r.get('/state',wrap(async(q,s)=>{const u=q.uid,[f,ri,rs,c,st,me]=await Promise.all([col('friends').where('m','array-contains',u).get(),col('reqs').where('to','==',u).get(),col('reqs').where('from','==',u).get(),col('chats').where('members','array-contains',u).get(),col('stories').where('viewers','array-contains',u).get(),col('users').doc(u).get()]);
 s.json({me:prof(u,me.data()),friends:f.docs.map(d=>d.data().m.find(x=>x!==u)),reqs:ri.docs.map(d=>d.data().from),sent:rs.docs.map(d=>d.data().to),chats:c.docs.map(d=>pc(d.id,d.data())),
  stories:st.docs.filter(d=>d.data().exp>Date.now()).map(d=>{const x=d.data();return{id:d.id,uid:x.uid,t:x.t,exp:x.exp,ct:x.ct,keys:{[u]:x.keys[u]}}})})}));
r.get('/users',wrap(async(q,s)=>{const ids=String(q.query.ids||'').split(',').filter(Boolean).slice(0,30);ids.forEach(chkId);
 s.json((await Promise.all(ids.map(i=>col('users').doc(i).get()))).filter(d=>d.exists).map(d=>prof(d.id,d.data())))}));
r.get('/search',wrap(async(q,s)=>{const x=String(q.query.q||'').toLowerCase().replace(/^@/,'');if(!/^[a-z0-9_]{1,20}$/.test(x))return s.json({u:[],c:[]});
 const rg=n=>col(n).where('username','>=',x).where('username','<=',x+'\uf8ff').limit(15).get(),[a,b]=await Promise.all([rg('users'),rg('chats')]);
 s.json({u:a.docs.filter(d=>d.id!==q.uid).map(d=>prof(d.id,d.data())),c:b.docs.filter(d=>d.data().pub).map(d=>pc(d.id,d.data()))})}));
r.post('/heartbeat',wrap(async(q,s)=>{await col('users').doc(q.uid).update({seen:Date.now()});s.json({ok:1})}));
r.patch('/me',wrap(async(q,s)=>{const{name,hideSeen}=q.body||{};if(!isS(name,40)||typeof hideSeen!=='boolean')throw err('بيانات غير صالحة');
 const ref=col('users').doc(q.uid);await ref.update({name,hideSeen});s.json(prof(q.uid,(await ref.get()).data()))}));
r.put('/ring',wrap(async(q,s)=>{if(!isS((q.body||{}).ring,200000))throw err('غير صالح');await col('priv').doc(q.uid).update({ring:q.body.ring});s.json({ok:1})}));

r.get('/ice',wrap(async(q,s)=>{let ice=[{urls:['stun:stun.cloudflare.com:3478']}];
 try{if(CF_TURN_KEY_ID&&CF_TURN_API_TOKEN){const x=await fetch(`https://rtc.live.cloudflare.com/v1/turn/keys/${CF_TURN_KEY_ID}/credentials/generate-ice-servers`,{method:'POST',headers:{Authorization:'Bearer '+CF_TURN_API_TOKEN,'Content-Type':'application/json'},body:JSON.stringify({ttl:3600})});
   if(x.ok){const j=await x.json();ice=[].concat(j.iceServers||[]).map(i=>({...i,urls:[].concat(i.urls).filter(u=>!u.includes(':53'))}))}}
  else if(TURN_URLS&&TURN_SECRET){const u=(Math.floor(Date.now()/1e3)+3600)+':'+q.uid;ice.push({urls:TURN_URLS.split(',').map(x=>x.trim()),username:u,credential:crypto.createHmac('sha1',TURN_SECRET).update(u).digest('base64')})}}
 catch(e){console.error('ice',e.message)}s.json({iceServers:ice})}));
r.post('/refresh',(q,s)=>s.json({token:token(q.uid)}));
r.get('/ring',wrap(async(q,s)=>s.json({ring:(await col('priv').doc(q.uid).get()).data().ring})));
/* friends */
r.post('/reqs',wrap(async(q,s)=>{const to=(q.body||{}).to;chkId(to);if(to===q.uid)throw err('غير صالح');
 if(!(await col('users').doc(to).get()).exists)throw err('المستخدم غير موجود',404);if((await col('friends').doc(fid(q.uid,to)).get()).exists)throw err('أنتم أصدقاء');
 await col('reqs').doc(q.uid+'_'+to).set({from:q.uid,to,t:Date.now()});push([to,q.uid],{t:'sync'});s.json({ok:1})}));
r.post('/reqs/:from/accept',wrap(async(q,s)=>{const f=q.params.from;chkId(f);const ref=col('reqs').doc(f+'_'+q.uid);if(!(await ref.get()).exists)throw err('لا يوجد طلب',404);
 const b=db.batch();b.set(col('friends').doc(fid(f,q.uid)),{m:[f,q.uid]});b.delete(ref);await b.commit();push([f,q.uid],{t:'sync'});s.json({ok:1})}));
r.delete('/reqs/:o',wrap(async(q,s)=>{const o=q.params.o;chkId(o);await Promise.all([col('reqs').doc(o+'_'+q.uid).delete(),col('reqs').doc(q.uid+'_'+o).delete()]);push([o,q.uid],{t:'sync'});s.json({ok:1})}));

/* chats */
r.post('/chats',wrap(async(q,s)=>{const{type,name,username='',pub=false,gk}=q.body||{};if(!['group','channel'].includes(type)||!isS(name,60))throw err('بيانات غير صالحة');
 if(username&&!isU(username))throw err('اليوزر غير صالح');const ref=col('chats').doc(),b=db.batch();if(username)b.create(col('usernames').doc(username),{chat:ref.id});
 const pu=!!pub&&!!username;if(pu&&!GK.test(gk||''))throw err('مفتاح غير صالح');b.set(ref,{type,name,username,pub:pu,owner:q.uid,admins:[],members:[q.uid],t:Date.now(),...(pu?{wk:encSrv(gk)}:{})});await b.commit();s.json({id:ref.id})}));
r.post('/chats/:id/join',wrap(async(q,s)=>{chkId(q.params.id);const ref=col('chats').doc(q.params.id),d=await ref.get();if(!d.exists)throw err('غير موجود',404);
 await ref.update({members:FV.arrayUnion(q.uid)});push([...d.data().members,q.uid],{t:'sync'});const x=d.data();s.json({ok:1,key:x.pub&&x.wk?decSrv(x.wk):undefined})}));
r.post('/chats/:id/leave',wrap(async(q,s)=>{const c=await access(q.uid,q.params.id);if(c.owner===q.uid)throw err('المالك لا يغادر',403);
 await col('chats').doc(q.params.id).update({members:FV.arrayRemove(q.uid),admins:FV.arrayRemove(q.uid)});push(c.ids,{t:'sync'});s.json({ok:1})}));
r.get('/chats/:id/msgs',wrap(async(q,s)=>{await access(q.uid,q.params.id);
 const x=await col('chats').doc(q.params.id).collection('msgs').orderBy('t','desc').limit(200).get();s.json(x.docs.map(d=>({id:d.id,...d.data()})).reverse())}));
r.post('/chats/:id/msgs',wrap(async(q,s)=>{const c=await access(q.uid,q.params.id),ct=(q.body||{}).ct;if(!isS(ct,20000))throw err('رسالة غير صالحة');
 if(c.type==='channel'&&c.owner!==q.uid&&!(c.admins||[]).includes(q.uid))throw err('المالك والمشرفون فقط ينشرون',403);const m={from:q.uid,t:Date.now(),ct},ref=await col('chats').doc(q.params.id).collection('msgs').add(m),msg={id:ref.id,...m};
 push(c.ids,{t:'msg',chat:q.params.id,msg});s.json(msg)}));

/* chat settings / roles / delete */
r.patch('/chats/:id',wrap(async(q,s)=>{const c=await access(q.uid,q.params.id);if(c.type==='dm'||c.owner!==q.uid)throw err('المدير فقط',403);const{name,username='',pub,gk}=q.body||{};
 if(!isS(name,60)||(username&&!isU(username))||typeof pub!=='boolean')throw err('بيانات غير صالحة');const pu=pub&&!!username,hasK=GK.test(gk||'');if(pu&&!hasK&&!c.wk)throw err('مفتاح مفقود');
 const b=db.batch(),upd={name,username,pub:pu};if(username!==(c.username||'')){if(username)b.create(col('usernames').doc(username),{chat:q.params.id});if(c.username)b.delete(col('usernames').doc(c.username))}
 if(pu){if(hasK)upd.wk=encSrv(gk)}else upd.wk=FV.delete();b.update(col('chats').doc(q.params.id),upd);await b.commit();push(c.ids,{t:'sync'});s.json({ok:1})}));
r.post('/chats/:id/admins',wrap(async(q,s)=>{const c=await access(q.uid,q.params.id);if(c.type==='dm'||c.owner!==q.uid)throw err('المدير فقط',403);const{uid,on}=q.body||{};chkId(uid);
 if(!c.members.includes(uid)||uid===c.owner)throw err('غير صالح');await col('chats').doc(q.params.id).update({admins:on?FV.arrayUnion(uid):FV.arrayRemove(uid)});push(c.ids,{t:'sync'});s.json({ok:1})}));
r.delete('/chats/:id',wrap(async(q,s)=>{const c=await access(q.uid,q.params.id);if(c.type==='dm'||c.owner!==q.uid)throw err('المدير فقط',403);
 if(c.username)await col('usernames').doc(c.username).delete();await db.recursiveDelete(col('chats').doc(q.params.id));push(c.ids,{t:'sync'});s.json({ok:1})}));
r.delete('/chats/:id/msgs/:mid',wrap(async(q,s)=>{const c=await access(q.uid,q.params.id);chkId(q.params.mid);const ref=col('chats').doc(q.params.id).collection('msgs').doc(q.params.mid),d=await ref.get();
 if(!d.exists)throw err('غير موجودة',404);const adm=c.type!=='dm'&&(c.owner===q.uid||(c.admins||[]).includes(q.uid));if(d.data().from!==q.uid&&!adm)throw err('ممنوع',403);
 await ref.delete();push(c.ids,{t:'del',chat:q.params.id,id:q.params.mid});s.json({ok:1})}));

/* stories */
r.post('/stories',wrap(async(q,s)=>{const{keys,ct}=q.body||{};if(!isS(ct,300000)||!keys||typeof keys!=='object')throw err('غير صالح');
 const k={};for(const i of [q.uid,...await friendsOf(q.uid)])if(isS(keys[i],500))k[i]=keys[i];const t=Date.now(),ref=await col('stories').add({uid:q.uid,t,exp:t+864e5,viewers:Object.keys(k),keys:k,ct});
 push(Object.keys(k),{t:'sync'});s.json({id:ref.id})}));
r.post('/stories/:id/view',wrap(async(q,s)=>{chkId(q.params.id);const d=await col('stories').doc(q.params.id).get();
 if(d.exists&&d.data().viewers.includes(q.uid)&&d.data().uid!==q.uid)await d.ref.collection('views').doc(q.uid).set({t:Date.now()});s.json({ok:1})}));
r.get('/stories/:id/views',wrap(async(q,s)=>{chkId(q.params.id);const d=await col('stories').doc(q.params.id).get();if(!d.exists||d.data().uid!==q.uid)throw err('ممنوع',403);const x=await d.ref.collection('views').get();s.json({n:x.size,v:x.docs.map(z=>({uid:z.id,t:z.data().t}))})}));
r.delete('/stories/:id',wrap(async(q,s)=>{chkId(q.params.id);const d=await col('stories').doc(q.params.id).get();if(!d.exists||d.data().uid!==q.uid)throw err('ممنوع',403);
 await d.ref.delete();push(d.data().viewers,{t:'sync'});s.json({ok:1})}));
setInterval(async()=>{try{(await col('stories').where('exp','<',Date.now()).limit(100).get()).docs.forEach(d=>d.ref.delete())}catch(e){}},36e5);

app.use((e,q,s,n)=>s.status(400).json({error:'طلب غير صالح'}));
const server=http.createServer(app),wss=new WebSocketServer({server,path:'/ws',maxPayload:32768});
wss.on('connection',(w,rq)=>{if(!ORIGINS.includes(rq.headers.origin))return w.close();let uid,n=0,tm=Date.now();const ok=new Set(),t=setTimeout(()=>w.close(),5000);
 w.on('message',async d=>{let m;try{m=JSON.parse(d)}catch{return w.close()}
  if(!uid){try{uid=jwt.verify(m.token,JWT_SECRET,{algorithms:['HS256']}).uid}catch{return w.close()}clearTimeout(t);(conns.get(uid)||conns.set(uid,new Set()).get(uid)).add(w);return w.send('{"t":"ready"}')}
  /* إشارات المكالمات: السيرفر يمرّر بيانات مشفّرة فقط ولا يقرأها، وللأصدقاء فقط */
  if(m.t!=='sig'||typeof m.to!=='string'||!/^[A-Za-z0-9]{1,40}$/.test(m.to)||!m.d||typeof m.d!=='object'||JSON.stringify(m.d).length>20000)return;
  const now=Date.now();if(now-tm>1000){tm=now;n=0}if(++n>40)return;
  try{if(!ok.has(m.to)){if(!(await col('friends').doc(fid(uid,m.to)).get()).exists)return;ok.add(m.to)}push([m.to],{t:'sig',from:uid,d:m.d})}catch(e){}});
 w.on('close',()=>uid&&conns.get(uid)?.delete(w))});
server.listen(PORT,()=>console.log('API on :'+PORT));
