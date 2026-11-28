// Reproduce the owner's full-catalog double-major case outside the browser UI.
import {readFile} from 'node:fs/promises';
import loadHighs from 'highs';
import {solveSchedule} from './solve.mjs';
const {instance:{exports:core}}=await WebAssembly.instantiate(await readFile(new URL('../target/wasm32-unknown-unknown/debug/ross_rebuild_core.wasm',import.meta.url)),{});
function call(input){
  const start=performance.now();
  const bytes=new TextEncoder().encode(JSON.stringify(input)),ptr=core.qa_alloc(bytes.length);
  new Uint8Array(core.memory.buffer,ptr,bytes.length).set(bytes);
  let packed;try{packed=core.qa_request(ptr,bytes.length);}finally{core.qa_free(ptr,bytes.length);}
  const out=Number(packed&0xffffffffn),len=Number(packed>>32n);let result;
  try{result=JSON.parse(new TextDecoder().decode(new Uint8Array(core.memory.buffer,out,len)));}finally{core.qa_free(out,len);}
  if(result.error)throw Error(result.error);
  if(result.ok.lp)console.log(JSON.stringify({stage:input.stage,compileMs:Math.round(performance.now()-start),lpBytes:result.ok.lp.length}));
  return result.ok;
}
const data=call({op:'catalog'});
const input={courses:data.courses.filter(c=>!c.incomingOnly).map(c=>({code:c.code,credits:c.credits})),programs:['mathematics-minor','chemistry-ba','biochemistry-ba'],nativeLanguages:['english'],maxima:Array(8).fill(18),includeGeneds:true,includeCourseRules:true,allowPermission:true};
const highs=await loadHighs();
const solver={solve(lp,options){const start=performance.now();const result=highs.solve(lp,options);console.log(JSON.stringify({status:result.Status,solveMs:Math.round(performance.now()-start),columns:Object.keys(result.Columns??{}).length,objective:result.ObjectiveValue}));return result;}};
try{const result=solveSchedule(input,call,solver,console.log);console.log(JSON.stringify({credits:result.credits,peak:result.peak,proven:result.proven,selected:result.placements.filter(Number.isInteger).length}));}catch(error){console.log(error.message);process.exitCode=1;}
