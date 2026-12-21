// Splits the programs that differ from the amended model: tx.error only, S5 (an idle blocked transaction refuses abort()), or other.
// node classify.mjs ../differential/results/FILE.json ...
import {readFileSync} from "node:fs"; import {classify,bare} from "../differential/report.mjs";
for(const f of process.argv.slice(2)){const rows=JSON.parse(readFileSync(f));console.log(f.split("/").pop());
 for(const b of ["chromium","firefox","webkit"]){let n={};for(const r of rows){const o=r.a.amended.outcomes,c=classify(r.p,o,r.t[b]);if(c==="ok"||c==="order")continue;
  let k=c; if(c==="TRACE"){ const t=r.t[b]; const m=[...t.matchAll(/abort(\d)!InvalidStateError/g)].map(m=>m[1]);
    // S5: a transaction without any placed requests refused abort()
    const s5=m.some(x=>!r.p.reqs.some((q,i)=>q.tx==x&&new RegExp(`(^| )r${i}[=~]`).test(t)) && !o.some(a=>a.includes(`abort${x}!`)));
    k=s5?"S5: idle blocked tx refuses abort()":"TRACE other"; }
  n[k]=(n[k]??0)+1;} console.log("  ",b,JSON.stringify(n));}}
