import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import loadHighs from 'highs';
import {solveSchedule} from './solve.mjs';

const {instance:{exports:core}}=await WebAssembly.instantiate(await readFile(new URL('../target/wasm32-unknown-unknown/debug/ross_rebuild_core.wasm',import.meta.url)),{});
const highs=await loadHighs();
function call(input){const bytes=new TextEncoder().encode(JSON.stringify(input));const ptr=core.qa_alloc(bytes.length);new Uint8Array(core.memory.buffer,ptr,bytes.length).set(bytes);let packed;try{packed=core.qa_request(ptr,bytes.length);}finally{core.qa_free(ptr,bytes.length);}const out=Number(packed&0xffffffffn),len=Number(packed>>32n);let result;try{result=JSON.parse(new TextDecoder().decode(new Uint8Array(core.memory.buffer,out,len)));}finally{core.qa_free(out,len);}if(result.error)throw Error(result.error);return result.ok;}
const data=call({op:'catalog'});
const codes=['ACCT-2090','ACCT-2100','ACCT-3270','ACCT-3280','ACCT-3630','ACCT-3730','ACCT-3820','ACCT-4200','ECON-2100','FINC-3100','FINC-4100','FINC-4650','FINC-4900','FINC-4910','FINC-4950'];
const fixture=()=>({includeGeneds:false,includeCourseRules:false,programs:['accounting-minor','finance-minor'],maxima:Array(8).fill(18),courses:codes.map(code=>({code,credits:data.courses.find(c=>c.code===code).credits}))});
test('browser orchestration solves and audits actual Rust WASM and HiGHS results',()=>{
  const result=solveSchedule(fixture(),call,highs);
  assert.equal(result.proven,true);assert.equal(result.credits,36);
  assert.ok(result.peak<=18);assert.ok(result.allocations.length>0);
});
function solve(input,stages=['credits','peak','deviation']){let credits,peak,solution;for(const stage of stages){const {lp}=call({...input,stage,credits,peak});solution=highs.solve(lp,{output_flag:false,time_limit:20,mip_rel_gap:0,mip_abs_gap:0});assert.equal(solution.Status,'Optimal');if(stage==='credits')credits=Math.round(solution.ObjectiveValue);if(stage==='peak')peak=Math.round(solution.ObjectiveValue);}const values=Object.fromEntries(Object.entries(solution.Columns).map(([k,v])=>[k,v.Primal]));return {credits,audit:call({...input,op:'audit',values}),values};}

test('real WASM ABI solves two programs and audits sharing',()=>{const {credits,audit}=solve(fixture());assert.equal(credits,36);const i=codes.indexOf('ACCT-2090');assert.equal(audit.allocations.filter(r=>r.courses.includes(i)).length,2);});
test('accepted history reduces additional credits; semester locks are honored',()=>{const input=fixture();input.courses[0].completed=true;input.courses[1].term=1;const {credits,audit}=solve(input);assert.equal(credits,33);assert.equal(audit.placements[0],'completed');assert.equal(audit.placements[1],1);});
test('impossible capacity returns infeasible, not an audited result',()=>{const input=fixture();input.maxima=[1];const result=highs.solve(call(input).lp,{output_flag:false,time_limit:10});assert.equal(result.Status,'Infeasible');});
test('corrupt witnesses are rejected independently',()=>{const input=fixture();const result=solve(input);for(const key of Object.keys(result.values))result.values[key]=0;assert.throws(()=>call({...input,op:'audit',values:result.values}));});
test('explicit prerequisites are prior only in WASM boundary',()=>{const input=fixture();input.maxima=[100];input.courses[1].prerequisites=['ACCT-2090'];const result=highs.solve(call(input).lp,{output_flag:false,time_limit:10});assert.equal(result.Status,'Infeasible');input.courses[1].prerequisites=[];input.courses[1].corequisites=['ACCT-2090'];assert.equal(solve(input).credits,36);});
test('same subject declarations and absent dependencies fail before solve',()=>{const input=fixture();input.programs=['accounting-ba','accounting-minor'];assert.throws(()=>call(input));const missing=fixture();missing.courses[0].prerequisites=['NOT-A-COURSE'];assert.throws(()=>call(missing),/Missing dependency/);});

function genedFixture(){const input=fixture();input.includeGeneds=true;input.courses=data.courses.filter(c=>c.genedCandidate||codes.includes(c.code)).map(c=>({code:c.code,credits:c.credits}));return input;}

test('full candidate universe combines course and gened exclusions without duplicate rules',()=>{
  const input=genedFixture();input.includeCourseRules=true;input.nativeLanguages=['english'];
  assert.doesNotThrow(()=>call({...input,op:'inspect'}));
});

test('catalog prerequisites expand recursively but accepted history is not re-enrolled',()=>{
  const input={op:'inspect',includeGeneds:false,includeCourseRules:true,programs:['accounting-minor'],maxima:[18,18,18,18],courses:[{code:'ASTR-3000',credits:3}]};
  const report=call(input);
  const expanded=new Set(report.courses.map(c=>c.code));
  for(const code of ['PHYS-2110','PHYS-2111','PHYS-2100','PHYS-2101','MATH-1300'])assert.ok(expanded.has(code),code);
  assert.ok(report.addedPrerequisites.length>0);
  const excluded=call({...input,excludedCodes:['PHYS-2101']});
  assert.ok(!excluded.courses.some(c=>c.code==='PHYS-2101'));
  input.courses[0].completed=true;
  assert.equal(call(input).addedPrerequisites.length,0);
  for(const code of ['CRIM-3225','CRIM-3400','CRIM-4200']){
    const advisory=call({...input,courses:[{code,credits:3}]});
    assert.equal(advisory.addedPrerequisites.length,0,'Suggested prerequisites must not force courses into the plan');
  }
});

test('provisional ACCT-4200 senior rule uses earned credits before enrollment',()=>{
  const input={includeGeneds:false,includeCourseRules:true,programs:['finance-minor'],maxima:[100],courses:[
    {code:'QA-PRIOR',credits:87,completed:true},
    {code:'ACCT-2090',credits:3,completed:true},{code:'FINC-3100',credits:3,completed:true},
    {code:'ACCT-4200',credits:3,term:0},
    {code:'ECON-2100',credits:3,completed:true},{code:'FINC-4100',credits:3,completed:true},
    {code:'FINC-4910',credits:3,completed:true},{code:'FINC-4950',credits:3,completed:true},
    {code:'FINC-4900',credits:3,completed:true},
  ]};
  // The extra accepted minor courses also count toward standing: set prior block
  // so the complete accepted total is exactly 93, then raise it to 94.
  input.courses[0].credits=72;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.courses[0].credits=73;
  const result=solve(input);assert.equal(result.audit.placements[3],0);
});

test('Architecture alternative preserves prior versus concurrent branches',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'ARCH-1410',credits:4,term:0},{code:'ARCH-1300',credits:3,term:0});
  input.excludedCodes=['ART-1000'];
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.excludedCodes=[];
  input.courses.push({code:'ART-1000',credits:3,term:0},{code:'ART-1010',credits:3,term:0});
  const result=solve(input,['credits']);
  assert.equal(result.credits,13);
  // Both branches remain available as candidates, but same-term ARCH-1300
  // cannot satisfy its prior-only branch. The concurrent Art branch must work.
  for(const code of ['ART-1000','ART-1010'])assert.equal(result.audit.placements[result.audit.courses.findIndex(c=>c.code===code)],0);
});

test('GPA is a verification flag, not collected evidence or a solver gate',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'ART-4790',credits:1,term:0});
  const result=solve(input,['credits']);
  assert.ok(result.audit.flags.some(flag=>flag.includes('ART-4790')&&flag.includes('GPA of 2.0')));
  assert.ok(result.audit.flags.some(flag=>/department chair/i.test(flag)));
  input.allowPermission=false;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.courses.at(-1).completed=true;delete input.courses.at(-1).term;
  assert.ok(!solve(input,['credits']).audit.flags.some(flag=>flag.includes('GPA')));
});

test('Business math credit exclusion rejects incompatible accepted history',()=>{
  const input=fixture();input.includeCourseRules=true;
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'BUSI-1650',credits:3,completed:true},{code:'MATH-1040',credits:3,completed:true});
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
});

test('Greek and Latin duplicate-credit exclusions apply without geneds',()=>{
  for(const pair of [['GREK-1000','GREK-1010'],['GREK-1020','GREK-1030'],['LATN-1000','LATN-1010'],['LATN-1020','LATN-1030']]){
    const input=fixture();input.includeCourseRules=true;
    input.courses=input.courses.map(c=>({...c,completed:true}));
    input.courses.push(...pair.map(code=>({code,credits:data.courses.find(c=>c.code===code).credits,completed:true})));
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible',pair.join(' / '));
    input.courses.pop();assert.equal(solve(input,['credits']).credits,0);
  }
});

test('placement awards are accepted-only zero-credit prerequisite evidence',()=>{
  const input=fixture();input.includeCourseRules=true;input.nativeLanguages=['english'];input.maxima=[100];
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'FREN-1000P',credits:0,completed:true,source:'placement'},{code:'FREN-1020',credits:4,term:0});
  assert.equal(solve(input,['credits']).credits,4);
  const excluded={...input,excludedCodes:['FREN-1000']};
  assert.equal(solve(excluded,['credits']).credits,4,'Excluding an ordinary class must not exclude already-earned placement');
  assert.throws(()=>call({...input,courses:input.courses.map(c=>c.code==='FREN-1000P'?{...c,completed:false}:c)}),/accepted zero-credit placement only/);
  assert.throws(()=>call({...input,courses:input.courses.map(c=>c.code==='FREN-1000P'?{...c,credits:4}:c)}),/accepted zero-credit placement only/);
  assert.equal(highs.solve(call({...input,nativeLanguages:['english','french']}).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
});

test('zero-credit placement fulfills Core, including 1000P plus ordinary 1020',()=>{
  const input=fixture();input.includeCourseRules=true;input.includeGeneds=true;input.nativeLanguages=['english'];input.maxima=[100];
  const keep=new Set([...codes,'ENGL-1010','THEO-1100','EXSC-1115','EXSC-1100','PHIL-2100','ENGL-1020','ENGL-1550','THEO-2000','THEO-2100','PHIL-3250','PHIL-2550','HIST-1100','HIST-1101','MATH-1020','ASTR-1300','NASC-2300','BUSI-2230']);
  input.courses=data.courses.filter(c=>keep.has(c.code)).map(c=>({code:c.code,credits:c.credits,completed:true,source:'bc'}));
  input.courses.push({code:'FREN-1020P',credits:0,completed:true,source:'placement'});
  assert.equal(solve(input,['credits']).credits,0);
  input.courses.pop();input.courses.push({code:'FREN-1000P',credits:0,completed:true,source:'placement'},{code:'FREN-1020',credits:4,term:0});
  assert.equal(solve(input,['credits']).credits,4);
});

test('English one-from prerequisite needs one prior option, not all six',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'ENGL-3010',credits:3,term:0});
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.courses.push({code:'ENGL-1500',credits:3,completed:true});
  const result=solve(input,['credits']);
  assert.equal(result.credits,3);
  assert.equal(result.audit.placements[input.courses.length-2],0);
});

test('Philosophy alternatives optimize the complete recursive chain',()=>{
  const base=fixture();base.includeCourseRules=true;base.maxima=[100,100,100];
  base.courses=base.courses.map(c=>({...c,completed:true}));
  base.courses.push({code:'PHIL-3820',credits:3,term:2});
  const direct=solve(base,['credits']);
  assert.equal(direct.credits,6,'Direct PHIL-2100 route costs two courses total');
  const directSelected=direct.audit.courses.filter((_,i)=>typeof direct.audit.placements[i]==='number').map(c=>c.code);
  assert.ok(directSelected.includes('PHIL-2100'));
  assert.ok(!directSelected.includes('PHIL-2010'));
  const chained=solve({...base,excludedCodes:['PHIL-2100']},['credits']);
  assert.equal(chained.credits,9,'PHIL-2310 route includes PHIL-2010 recursively');
  const term=code=>chained.audit.placements[chained.audit.courses.findIndex(c=>c.code===code)];
  assert.ok(term('PHIL-2010')<term('PHIL-2310'));
  assert.ok(term('PHIL-2310')<term('PHIL-3820'));
  assert.equal(highs.solve(call({...base,excludedCodes:['PHIL-2100','PHIL-2010']}).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  const shared=structuredClone(base);shared.courses.push({code:'PHIL-2010',credits:3,term:0});
  shared.courses.push({code:'PHIL-3730',credits:3,term:2});
  assert.equal(solve(shared,['credits']).credits,12,'Another requirement can make the longer branch equal in total cost through sharing');
  const requiredAlternative=structuredClone(base);requiredAlternative.courses.push({code:'PHIL-2310',credits:3,term:1});
  const joint=solve(requiredAlternative,['credits']);
  assert.equal(joint.credits,9,'A required PHIL-2310 is shared instead of adding the locally cheaper PHIL-2100 branch');
  assert.ok(!joint.audit.courses.some((c,i)=>c.code==='PHIL-2100'&&typeof joint.audit.placements[i]==='number'));
});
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
  // Pair feasibility is the regression here; balancing is covered separately.
  const {audit}=solve(input,['credits']);
  for(const code of ['PHYS-2000','PHYS-2101','PHYS-2010','PHYS-2111'])assert.notEqual(audit.placements[input.courses.findIndex(c=>c.code===code)],null);
  assert.equal(audit.placements[input.courses.findIndex(c=>c.code==='PHYS-2010')],0);
  assert.ok(!JSON.stringify(audit.geneds.limitations).match(/Honors context|Florence context/));
  const duplicate=structuredClone(input);duplicate.courses.push({code:'PHYS-2101',credits:1});
  assert.throws(()=>call(duplicate),/unique equivalent/);
});
