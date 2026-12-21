// When does WebKit's index cursor return old records? node webkit-trigger.mjs
import { inPages } from "../differential/pages.mjs";
const run = async ({programs})=>{const out=[];for(const [rows,range,dir,when,how] of programs){const name="w"+crypto.randomUUID();
 const db=await new Promise(ok=>{const r=indexedDB.open(name);r.onupgradeneeded=()=>{const s=r.result.createObjectStore("s",{keyPath:"id"});s.createIndex("k","k");for(const[id,k]of rows)s.put({id,k});};r.onsuccess=()=>ok(r.result)});
 out.push(await new Promise(ok=>{const s=db.transaction("s","readwrite").objectStore("s"),seen=[];s.index("k").openCursor(range===null?null:IDBKeyRange.only(range),dir).onsuccess=e=>{const c=e.target.result;if(!c||seen.length>=25)return ok(seen.join(" ")+(c?" ...":""));seen.push(c.key+"/"+c.primaryKey);
  if(when==="all"||seen.length===when){if(how==="update")c.update(c.value);else if(how==="delete")c.delete();else s.put({id:99,k:99});} c.continue();}}));
 db.close();indexedDB.deleteDatabase(name);}return out;};
const R=[[1,1],[2,1],[3,2],[4,3],[5,4]];
const cases={"WK192987 (only James, update each)":[[[1,1],[2,2],[3,1]],1,"next","all","update"],"WK178995 (4 rows 2 keys, update each)":[[[1,2],[2,1],[3,2],[4,1]],null,"next","all","update"],
"update every record":[R,null,"next","all","update"],"update 1st only":[R,null,"next",1,"update"],"update 2nd only":[R,null,"next",2,"update"],"delete at 1st":[R,null,"next",1,"delete"],"delete every":[R,null,"next","all","delete"],"unrelated put at 1st":[R,null,"next",1,"put"],
"unique keys, update 1st only":[[[1,1],[2,2],[3,3]],null,"next",1,"update"],"prevunique, dup at start, update 1st":[[[1,1],[2,2],[3,3],[4,3],[5,3]],null,"prevunique",1,"update"],"prevunique, update 2nd":[[[1,1],[2,2],[3,2],[4,3]],null,"prevunique",2,"update"]};
const n=Object.keys(cases),r=await inPages(run,Object.values(cases),20,{pages:1});n.forEach((k,i)=>{console.log(k);for(const[b,x]of Object.entries(r))console.log("   ",b.padEnd(9),x.results[i]);});
