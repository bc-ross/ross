import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import loadHighs from 'highs';

const {instance:{exports:core}}=await WebAssembly.instantiate(await readFile(new URL('../target/wasm32-unknown-unknown/debug/ross_rebuild_core.wasm',import.meta.url)),{});
const highs=await loadHighs();
function call(input){const bytes=new TextEncoder().encode(JSON.stringify(input));const ptr=core.qa_alloc(bytes.length);new Uint8Array(core.memory.buffer,ptr,bytes.length).set(bytes);let packed;try{packed=core.qa_request(ptr,bytes.length);}finally{core.qa_free(ptr,bytes.length);}const out=Number(packed&0xffffffffn),len=Number(packed>>32n);let result;try{result=JSON.parse(new TextDecoder().decode(new Uint8Array(core.memory.buffer,out,len)));}finally{core.qa_free(out,len);}if(result.error)throw Error(result.error);return result.ok;}
const data=call({op:'catalog'});
const codes=['ACCT-2090','ACCT-2100','ACCT-3270','ACCT-3280','ACCT-3630','ACCT-3730','ACCT-3820','ACCT-4200','ECON-2100','FINC-3100','FINC-4100','FINC-4650','FINC-4900','FINC-4910','FINC-4950'];
const fixture=()=>({includeGeneds:false,programs:['accounting-minor','finance-minor'],maxima:Array(8).fill(18),courses:codes.map(code=>({code,credits:data.courses.find(c=>c.code===code).credits}))});
function solve(input){let credits,peak,solution;for(const stage of ['credits','peak','deviation']){const {lp}=call({...input,stage,credits,peak});solution=highs.solve(lp,{output_flag:false,time_limit:10,mip_rel_gap:0,mip_abs_gap:0});assert.equal(solution.Status,'Optimal');if(stage==='credits')credits=Math.round(solution.ObjectiveValue);if(stage==='peak')peak=Math.round(solution.ObjectiveValue);}const values=Object.fromEntries(Object.entries(solution.Columns).map(([k,v])=>[k,v.Primal]));return {credits,audit:call({...input,op:'audit',values}),values};}

test('real WASM ABI solves two programs and audits sharing',()=>{const {credits,audit}=solve(fixture());assert.equal(credits,36);const i=codes.indexOf('ACCT-2090');assert.equal(audit.allocations.filter(r=>r.courses.includes(i)).length,2);});
test('accepted history reduces additional credits; semester locks are honored',()=>{const input=fixture();input.courses[0].completed=true;input.courses[1].term=1;const {credits,audit}=solve(input);assert.equal(credits,33);assert.equal(audit.placements[0],'completed');assert.equal(audit.placements[1],1);});
test('impossible capacity returns infeasible, not an audited result',()=>{const input=fixture();input.maxima=[1];const result=highs.solve(call(input).lp,{output_flag:false,time_limit:10});assert.equal(result.Status,'Infeasible');});
test('corrupt witnesses are rejected independently',()=>{const input=fixture();const result=solve(input);for(const key of Object.keys(result.values))result.values[key]=0;assert.throws(()=>call({...input,op:'audit',values:result.values}));});
test('explicit prerequisites are prior only in WASM boundary',()=>{const input=fixture();input.maxima=[100];input.courses[1].prerequisites=['ACCT-2090'];const result=highs.solve(call(input).lp,{output_flag:false,time_limit:10});assert.equal(result.Status,'Infeasible');input.courses[1].prerequisites=[];input.courses[1].corequisites=['ACCT-2090'];assert.equal(solve(input).credits,36);});
test('same subject declarations and absent dependencies fail before solve',()=>{const input=fixture();input.programs=['accounting-ba','accounting-minor'];assert.throws(()=>call(input));const missing=fixture();missing.courses[0].prerequisites=['NOT-A-COURSE'];assert.throws(()=>call(missing),/Missing dependency/);});

function genedFixture(){const input=fixture();input.includeGeneds=true;input.courses=data.courses.filter(c=>c.genedCandidate||codes.includes(c.code)).map(c=>({code:c.code,credits:c.credits}));return input;}
test('full geneds and Core are solved alongside both program scopes',()=>{const input=genedFixture();const relevant=new Set([...codes,'ENGL-1010','THEO-1100','EXSC-1115','EXSC-1100','PHIL-2100','FREN-1000','FREN-1020','ENGL-1020','ENGL-1550','THEO-2000','THEO-2100','PHIL-3250','PHIL-2550','HIST-1100','HIST-1101','MATH-1020','ASTR-1300','NASC-2300','BUSI-2230']);input.courses=input.courses.filter(c=>relevant.has(c.code));const {credits,audit}=solve(input);assert.ok(credits>36);assert.equal(audit.geneds.pathway,'full');for(const id of ['core:composition','core:theology','core:wellness','core:fitness','core:philosophy','core:language','gened:NW','gened:WC','gened:AE'])assert.ok(audit.allocations.some(r=>r.id===id));const wc=audit.allocations.find(r=>r.id==='gened:WC');assert.ok(wc.courses.length>=2);const nw=audit.allocations.find(r=>r.id==='gened:NW');assert.ok(new Set(nw.courses.map(i=>input.courses[i].code.split('-')[0])).size>=2);});
test('transfer source tags drive pathway; AP/IB/CLEP and BC do not qualify',()=>{const input=genedFixture();input.transferredFromCollege=true;input.courses.push({code:'QA-TRANSFER',credits:60,completed:true,source:'college'});assert.equal(call({...input,op:'inspect'}).pathway,'reduced');for(const source of ['ap','ib','clep','bc']){input.courses.at(-1).source=source;assert.equal(call({...input,op:'inspect'}).pathway,'full');}input.courses.at(-1).source='unknown';assert.throws(()=>call({...input,op:'inspect'}),/pathway unresolved/);});

test('reduced pathway solves all four alternatives and still requires Fitness and course-specific labs',()=>{
  const input=genedFixture();input.transferredFromCollege=true;
  const keep=new Set([...codes,'ENGL-1010','THEO-1100','EXSC-1115','EXSC-1100','PHIL-2310','FREN-1000','ENGL-1550','THEO-2000','PHIL-3250','HIST-1100','MATH-1020','CHEM-1200','CHEM-1201']);
  input.courses=input.courses.filter(c=>keep.has(c.code));
  input.courses.push({code:'QA-TRANSFER',credits:60,completed:true,source:'college'});
  const lecture=input.courses.find(c=>c.code==='CHEM-1200');lecture.completed=true;lecture.source='bc';
  for(const faithBranch of ['faith','inquiry'])for(const perspectiveBranch of ['global','language']){
    const branch={...input,faithBranch,perspectiveBranch};
    const {audit}=solve(branch);assert.equal(audit.geneds.pathway,'reduced');
    assert.ok(audit.allocations.some(r=>r.id==='core:fitness'));
    const nw=audit.allocations.find(r=>r.id==='gened:NW');assert.equal(nw.courses.length,1);
    assert.equal(input.courses[nw.courses[0]].code,'CHEM-1200');
    assert.notEqual(audit.placements[input.courses.findIndex(c=>c.code==='CHEM-1201')],null);
    assert.equal(audit.allocations.some(r=>r.id==='core:language'),perspectiveBranch==='language');
  }
  input.courses=input.courses.filter(c=>c.code!=='CHEM-1201');
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
});

test('Both corrected College Physics lecture/lab pairs remain schedulable',()=>{
  const input=genedFixture();input.transferredFromCollege=true;
  const keep=new Set([...codes,'ENGL-1010','THEO-1100','EXSC-1115','EXSC-1100','PHIL-2310','FREN-1000','ENGL-1550','THEO-2000','PHIL-3250','HIST-1100','MATH-1020','PHYS-2000']);
  input.courses=input.courses.filter(c=>keep.has(c.code));
  input.courses.push({code:'QA-TRANSFER',credits:60,completed:true,source:'college'},
    {code:'PHYS-2101',credits:1},{code:'PHYS-2010',credits:3,term:0},{code:'PHYS-2111',credits:1});
  const {audit}=solve(input);
  for(const code of ['PHYS-2000','PHYS-2101','PHYS-2010','PHYS-2111'])assert.notEqual(audit.placements[input.courses.findIndex(c=>c.code===code)],null);
  assert.equal(audit.placements[input.courses.findIndex(c=>c.code==='PHYS-2010')],0);
  assert.ok(!JSON.stringify(audit.geneds.limitations).match(/Honors context|Florence context/));
  const duplicate=structuredClone(input);duplicate.courses.push({code:'PHYS-2101',credits:1});
  assert.throws(()=>call(duplicate),/unique equivalent/);
});
