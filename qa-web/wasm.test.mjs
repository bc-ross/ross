import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import loadHighs from 'highs';
import {solveSchedule} from './solve.mjs';
import {includeLowerPlacementAwards} from './placement.mjs';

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

function genedFixture(){const input=fixture();input.includeGeneds=true;input.courses=data.courses.filter(c=>!c.incomingOnly&&(c.genedCandidate||codes.includes(c.code))).map(c=>({code:c.code,credits:c.credits}));return input;}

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
  input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code:'QA-PRIOR',credits:100,completed:true});
  input.courses.push({code:'ECON-4990',credits:1,term:0});
  const result=solve(input,['credits']);
  assert.ok(result.audit.flags.some(flag=>flag.includes('ECON-4990')&&flag.includes('3.00')));
  input.courses.at(-1).completed=true;delete input.courses.at(-1).term;
  assert.ok(!solve(input,['credits']).audit.flags.some(flag=>flag.includes('3.00')));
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

test('Psychology recommendations do not enter prerequisite closure',()=>{
  const input={...fixture(),includeCourseRules:true,op:'inspect',courses:[{code:'PSYC-4050',credits:3},{code:'PSYC-3901',credits:3}]};
  const report=call(input),expanded=new Set(report.courses.map(c=>c.code));
  for(const code of ['PSYC-2010','PSYC-2000','PSYC-1000'])assert.ok(expanded.has(code));
  assert.ok(!expanded.has('BIOL-1107'),'Recommended Biology must not be forced');
  assert.ok(!expanded.has('PSYC-2731'),'Recommended Personality must not be forced');
});

test('developmental Psychology exclusions preserve the two-course alternative',()=>{
  for(const code of ['PSYC-2631','PSYC-2641']){
    const input=fixture();input.includeCourseRules=true;
    input.courses=input.courses.map(c=>({...c,completed:true}));
    input.courses.push({code:'PSYC-2503',credits:3,completed:true},{code,credits:3,completed:true});
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  }
  const input=fixture();input.includeCourseRules=true;
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'PSYC-2631',credits:3,completed:true},{code:'PSYC-2641',credits:3,completed:true});
  assert.equal(solve(input,['credits']).credits,0);
});

test('MCOM instructor permission alternative does not force prior Journalism',()=>{
  const input=fixture();input.includeCourseRules=true;
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'MCOM-3330',credits:3,term:0});
  input.maxima=[18];input.excludedCodes=['JOUR-2620'];
  const result=solve(input,['credits']);
  assert.equal(result.credits,3);
  assert.ok(result.audit.flags.some(flag=>/MCOM-3330/.test(flag)));
  input.allowPermission=false;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
});

test('PSYC-4012 permission waives major and standing but not the prior course',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[18];
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'PSYC-2731',credits:3,completed:true},{code:'PSYC-4012',credits:3,term:0});
  const result=solve(input,['credits']);
  assert.ok(result.audit.flags.some(flag=>flag.includes('PSYC-4012')));
  input.allowPermission=false;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.allowPermission=true;
  input.courses=input.courses.filter(c=>c.code!=='PSYC-2731');
  input.excludedCodes=['PSYC-2731','PSYC-3901'];
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
});

test('PSYC-4820 always requires prior junior standing on either course path',()=>{
  for(const code of ['PSYC-1000','SOCI-1000']){
    const input=fixture();input.includeCourseRules=true;input.maxima=[18];
    input.courses=input.courses.map(c=>({...c,completed:true}));
    input.courses.push({code,credits:3,completed:true},{code:'PSYC-4820',credits:3,term:0});
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
    input.courses.push({code:'QA-PRIOR',credits:30,completed:true});
    assert.equal(solve(input,['credits']).credits,3);
  }
});

test('PSYC-3152 permission replaces only PSYC-3901, never PSYC-2010',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[18];
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'PSYC-2010',credits:3,completed:true},{code:'PSYC-3152',credits:3,term:0});
  input.excludedCodes=['PSYC-3901'];
  assert.ok(solve(input,['credits']).audit.flags.some(flag=>flag.includes('PSYC-3152')));
  input.allowPermission=false;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.excludedCodes=[];
  input.courses.push({code:'PSYC-3901',credits:3,completed:true});
  assert.ok(!solve(input,['credits']).audit.flags.some(flag=>flag.includes('PSYC-3152')));
  input.allowPermission=true;
  input.courses=input.courses.filter(c=>c.code!=='PSYC-2010');
  input.excludedCodes=['PSYC-2010'];
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
});

test('ensemble auditions use flagged permission and respect its toggle',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[18];
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'MUSC-1306',credits:1,term:0});
  const result=solve(input,['credits']);
  assert.ok(result.audit.flags.some(flag=>flag.includes('MUSC-1306')&&/audition/i.test(flag)));
  input.allowPermission=false;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
});

test('Exercise Science anatomy alternative requires both Biology courses',()=>{
  for(const target of ['EXSC-3366','EXSC-3380']){
    for(const prior of [['EXSC-2240'],['BIOL-2242','BIOL-2243']]){
      const input=fixture();input.includeCourseRules=true;input.maxima=[18];
      input.courses=input.courses.map(c=>({...c,completed:true}));
      input.courses.push(...prior.map(code=>({code,credits:data.courses.find(c=>c.code===code).credits,completed:true})),{code:target,credits:3,term:0});
      assert.equal(solve(input,['credits']).credits,3);
    }
    const input=fixture();input.includeCourseRules=true;input.maxima=[18];
    input.courses=input.courses.map(c=>({...c,completed:true}));
    input.courses.push({code:'BIOL-2242',credits:4,completed:true},{code:target,credits:3,term:0});
    input.excludedCodes=['BIOL-2243','EXSC-2240'];
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  }
});

test('Music explicit corequisite permits same term while recommendations stay outside solver',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[18];
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push(...['MUSC-1003','MUSC-1010','MUSC-1020'].map(code=>({code,credits:data.courses.find(c=>c.code===code).credits,completed:true})),{code:'MUSC-1004',credits:1,term:0},{code:'MUSC-1011',credits:3,term:0});
  const result=solve(input,['credits']);
  assert.equal(result.credits,4);
  assert.ok(result.audit.flags.some(flag=>flag.includes('C-')));
  assert.ok(!result.audit.courses.some(c=>c.code==='MUSC-1021'));
  const report=call({...input,op:'inspect',courses:[{code:'MUSC-1011',credits:3,completed:true},{code:'MUSC-2010',credits:3}]});
  assert.ok(!report.courses.some(c=>c.code==='MUSC-2020'));
});

test('Dance Chemistry and Theatre permission waives only the final prerequisite',()=>{
  for(const [target,mandatory,waivable] of [
    ['DANC-2020',['DANC-1010'],'DANC-2055'],
    ['CHEM-3150',['CHEM-1210','MATH-1350'],'PHYS-2110'],
    ['THTR-2210',['THTR-1150'],'THTR-2800'],
  ]){
    const row=code=>({code,credits:data.courses.find(c=>c.code===code).credits,completed:true});
    const input=fixture();input.includeCourseRules=true;input.maxima=[18];
    input.courses=input.courses.map(c=>({...c,completed:true}));
    input.courses.push(...mandatory.map(row),{...row(target),completed:false,term:0});
    input.excludedCodes=[waivable];
    assert.ok(solve(input,['credits']).audit.flags.some(flag=>flag.includes(target)));
    input.allowPermission=false;
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
    input.excludedCodes=[];input.courses.push(row(waivable));
    assert.ok(!solve(input,['credits']).audit.flags.some(flag=>flag.includes(target)));
    for(const missing of mandatory){
      const absent={...input,allowPermission:true,excludedCodes:[missing],courses:input.courses.filter(c=>c.code!==missing)};
      assert.equal(highs.solve(call(absent).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
    }
  }
});

test('varsity toggle gates the provisionally exempt Fitness credit',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[0];
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'EXSC-1111',credits:1,term:0});
  input.facts={'student:varsity-sport':true};
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.varsitySport=true;input.allowPermission=false;
  const result=solve(input,['credits']);
  assert.equal(result.credits,1);
  assert.equal(result.audit.courses.find(c=>c.code==='EXSC-1111').exempt,true);
});

test('Choral Conducting requires a same-term choir rather than historical credit',()=>{
  const choirs=data.courses.filter(c=>['Schola Corvorum','Harmonia Florentes','Chamber Singers','St Benedict Singers','St. Scholastica Singers','Liturgical Choir'].includes(c.title)).map(c=>c.code);
  assert.equal(choirs.length,48);
  const input=fixture();input.includeCourseRules=true;input.maxima=[18];
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'MUSC-4200',credits:1,completed:true},{code:'MUSC-1300',credits:1,completed:true},{code:'MUSC-4201',credits:1,term:0});
  input.excludedCodes=choirs.filter(code=>code!=='MUSC-1300');
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  const choir=input.courses.find(c=>c.code==='MUSC-1300');choir.completed=false;choir.term=0;
  assert.equal(solve(input,['credits']).credits,2);
  input.maxima=[18,18];input.courses.find(c=>c.code==='MUSC-4201').term=1;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
});

test('Instrumental Conducting accepts every confirmed ensemble type as a normal corequisite',()=>{
  for(const title of ['Wind Ensemble','Symphonic Band','Jazz Band','Chamber Ensemble - Brass','Chamber Ensemble - Woodwinds','Chamber Ensemble - Mixed','Percussion Ensemble','Orchestra']){
    const ensemble=data.courses.find(c=>c.title===title);
    assert.ok(ensemble,title);
    const input=fixture();input.includeCourseRules=true;input.maxima=[18];
    input.courses=input.courses.map(c=>({...c,completed:true}));
    input.courses.push({code:'MUSC-3201',credits:1,completed:true},{code:ensemble.code,credits:1,completed:true},{code:'MUSC-4200',credits:1,term:0});
    assert.equal(solve(input,['credits']).credits,1,title);
  }
});

test('GRDN-3900 uses spring and graduation horizon rather than credit standing',()=>{
  for(const [terms,allowed] of [[7,[5]],[8,[5]],[9,[5,7]]]){
    const input=fixture();input.includeCourseRules=true;input.maxima=Array(terms).fill(18);
    input.courses=input.courses.map(c=>({...c,completed:true}));
    input.courses.push({code:'QA-PRIOR',credits:100,completed:true},{code:'GRDN-3900',credits:2,term:allowed[0]});
    for(const term of allowed){input.courses.at(-1).term=term;assert.equal(solve(input,['credits']).credits,2);}
    for(const term of [terms-1,0]){input.courses.at(-1).term=term;assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');}
  }
  const input=fixture();input.includeCourseRules=true;input.startSeason='spring';input.maxima=[18,18];
  input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code:'GRDN-3900',credits:2,term:0});
  assert.equal(solve(input,['credits']).credits,2);
});

test('Spanish directed readings accepts declared minors but excludes unrelated programs',()=>{
  for(const target of ['SPAN-4710','SPAN-4720']){
    const input=fixture();input.includeCourseRules=true;input.maxima=[18];
    input.courses=input.courses.map(c=>({...c,completed:true}));
    // This fixture explicitly selects 1 credit from the published 1-3 range.
    input.courses.push({code:target,credits:1,term:0});
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
    input.programs=['spanish-minor'];
    input.courses=data.courses.filter(c=>c.code.startsWith('SPAN-')&&!c.incomingOnly).map(c=>({code:c.code,credits:c.credits,completed:true}));
    input.courses.push({code:target,credits:1,term:0});
    assert.equal(solve(input,['credits']).credits,1);
  }
});

test('Graphic Design software facts do not erase mandatory course prerequisites',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[18];
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'GRDN-2120',credits:3,completed:true},{code:'GRDN-3240',credits:3,term:0});
  input.excludedCodes=['GRDN-3000'];
  // Missing software evidence is reported separately, but cannot drop GRDN-3000.
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.excludedCodes=[];input.courses.push({code:'GRDN-3000',credits:3,completed:true});
  input.facts={'experience:adobe-photoshop':true,'experience:adobe-illustrator':false};
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.facts['experience:adobe-illustrator']=true;
  assert.equal(solve(input,['credits']).credits,3);
});

test('advanced accepted placement includes lower awards without adding earned credits or ordinary courses',()=>{
  for(const [base,target] of [['FREN-2010','FREN-3040'],['SPAN-2010','SPAN-2020'],['LATN-1030','LATN-3110']]){
    const input=fixture();input.includeCourseRules=true;input.nativeLanguages=['english'];input.maxima=[18];
    input.courses=input.courses.map(c=>({...c,completed:true}));
    input.courses.push({code:base+'P',credits:0,completed:true,source:'placement'},{code:target,credits:3,term:0});
    input.courses=includeLowerPlacementAwards(input.courses,data.courses);
    input.excludedCodes=[base];
    const result=solve(input,['credits']);
    assert.equal(result.credits,3);
    assert.ok(!result.audit.courses.some(c=>c.code===base));
    assert.equal(result.audit.courses.filter(c=>/\dP$/.test(c.code)).length,3);
    assert.throws(()=>call({...input,courses:input.courses.map(c=>c.code===base+'P'?{...c,completed:false}:c)}),/accepted zero-credit award only/);
  }
});

test('placement awards are accepted-only zero-credit prerequisite evidence',()=>{
  const input=fixture();input.includeCourseRules=true;input.nativeLanguages=['english'];input.maxima=[100];
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'FREN-1000P',credits:0,completed:true,source:'placement'},{code:'FREN-1020',credits:4,term:0});
  assert.equal(solve(input,['credits']).credits,4);
  const excluded={...input,excludedCodes:['FREN-1000']};
  assert.equal(solve(excluded,['credits']).credits,4,'Excluding an ordinary class must not exclude already-earned placement');
  assert.throws(()=>call({...input,courses:input.courses.map(c=>c.code==='FREN-1000P'?{...c,completed:false}:c)}),/accepted zero-credit award only/);
  assert.throws(()=>call({...input,courses:input.courses.map(c=>c.code==='FREN-1000P'?{...c,credits:4}:c)}),/accepted zero-credit award only/);
  assert.equal(highs.solve(call({...input,nativeLanguages:['english','french']}).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
});

test('zero-credit placement fulfills Core, including 1000P plus ordinary 1020',()=>{
  const input=fixture();input.includeCourseRules=true;input.includeGeneds=true;input.nativeLanguages=['english'];input.maxima=[100];
  const keep=new Set([...codes,'ENGL-1010','THEO-1100','EXSC-1115','EXSC-1100','PHIL-2100','ENGL-1020','ENGL-1550','THEO-2000','THEO-2100','PHIL-3250','PHIL-2550','HIST-1100','HIST-1101','MATH-1020','ASTR-1300','NASC-2300','BUSI-2230']);
  input.courses=data.courses.filter(c=>keep.has(c.code)).map(c=>({code:c.code,credits:c.credits,completed:true,source:'bc'}));
  input.courses.push({code:'FREN-1020P',credits:0,completed:true,source:'placement'});
  assert.equal(solve(input,['credits']).credits,0);
  input.courses.pop();
  input.courses.push({code:'FREN-2010P',credits:0,completed:true,source:'placement'});
  input.courses=includeLowerPlacementAwards(input.courses,data.courses);
  assert.equal(solve(input,['credits']).credits,0,'Higher placement supplies Core through lower accepted awards');
  input.courses=input.courses.filter(c=>!/^FREN-\d+P$/.test(c.code));
  input.courses.push({code:'FREN-1000P',credits:0,completed:true,source:'placement'},{code:'FREN-1020',credits:4,term:0});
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


test('Honors eligibility combines program context with recursive prior courses',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'HONR-2200',credits:3,term:0});
  input.facts={'program:honors-program':false};
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.facts['program:honors-program']=true;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Honors does not waive prior HONR-1030');
  input.courses.push({code:'HONR-1030',credits:3,completed:true});
  assert.equal(solve(input,['credits']).credits,3);
});

test('Military Science permission alternative and reciprocal corequisites remain distinct',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'MILS-1260',credits:1,term:0});
  input.allowPermission=false;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.allowPermission=true;
  const permitted=solve(input,['credits']);assert.equal(permitted.credits,1);
  assert.ok(permitted.audit.flags.some(f=>f.includes('MILS-1260')));
  input.allowPermission=false;input.courses.push({code:'MILS-1160',credits:1,completed:true});
  assert.equal(solve(input,['credits']).credits,1);
  input.courses.push({code:'MILS-3020',credits:1,term:0});
  const paired=solve(input,['credits']);
  const companion=paired.audit.courses.findIndex(c=>c.code==='MILS-3160');
  assert.equal(paired.audit.placements[companion],0,'Reciprocal prior-or-same courses can be taken together');
});

test('Nursing admission is an explicit context fact and unknown is a coverage gap',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];
  input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'NURS-3000',credits:2,term:0});
  assert.ok(JSON.stringify(call({...input,op:'inspect'})).includes('admission:nursing-major'));
  input.facts={'admission:nursing-major':false};
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.facts['admission:nursing-major']=true;
  assert.equal(solve(input,['credits']).credits,2);
});


test('Nursing level bundles require every listed prior course while retaining clinical corequisites',()=>{
  const cases=[['NURS-3400',['NURS-3120','NURS-3140','NURS-3200','NURS-3210','NURS-3350'],'NURS-3410'],
    ['NURS-4600',['NURS-3400','NURS-3410','NURS-3520','NURS-3530','NURS-3710','NURS-3800'],null],
    ['NURS-4900',['NURS-4100','NURS-4110','NURS-4200','NURS-4210','NURS-4220'],'NURS-4910']];
  for(const [target,prior,companion] of cases){
    const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.facts={'admission:nursing-major':true};
    input.courses=input.courses.map(c=>({...c,completed:true}));
    input.courses.push(...prior.map(code=>({code,credits:data.courses.find(c=>c.code===code).credits,completed:true})));
    input.courses.push({code:target,credits:data.courses.find(c=>c.code===target).credits,term:0});
    const result=solve(input,['credits']);
    if(companion)assert.equal(result.audit.placements[result.audit.courses.findIndex(c=>c.code===companion)],0);
    assert.ok(result.audit.flags.some(f=>f.includes('B-')),'Progression minimum is flagged without recording grades');
    input.courses=input.courses.filter(c=>c.code!==prior[0]);
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible',target+' cannot replace prior completion with same-term enrollment');
  }
});


test('Peer Mentor permission cannot waive junior standing; Theatre assignments impose no solver condition',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.allowPermission=true;
  input.courses=input.courses.map(c=>({...c,completed:true}));
  const priorCredits=input.courses.reduce((n,c)=>n+c.credits,0);
  input.courses.push({code:'QA-STANDING',credits:61-priorCredits,completed:true});
  input.courses.push({code:'GNST-3110',credits:3,term:0});
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.courses.find(c=>c.code==='QA-STANDING').credits++;
  const permitted=solve(input,['credits']);assert.equal(permitted.credits,3);
  assert.ok(permitted.audit.flags.some(f=>f.includes('GNST-3110')));
  input.allowPermission=false;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.courses=input.courses.filter(c=>c.code!=='GNST-3110');
  for(const code of ['THTR-3110','THTR-3120','THTR-4110','THTR-4120'])input.courses.push({code,credits:1,term:0});
  const theatre=solve(input,['credits']);assert.equal(theatre.credits,4);
  assert.ok(!theatre.audit.flags.some(f=>f.includes('THTR-')));
});


test('MENG-4830 has only prior-or-same course OR permission, with no major restriction',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'MENG-4830',credits:3,term:0});input.allowPermission=false;
  input.excludedCodes=['MENG-3240'];
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.allowPermission=true;assert.equal(solve(input,['credits']).credits,3);
  input.allowPermission=false;input.excludedCodes=[];
  input.courses.push({code:'MENG-3240',credits:3,completed:true});
  const result=solve(input,['credits']);assert.equal(result.credits,3);
  assert.ok(!result.audit.flags.some(f=>f.includes('MENG-4830')));
});

test('Great Books corrected alternatives remain prior-only and use current course codes',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'GRBK-3750',credits:3,term:0});
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  for(const code of ['GRBK-1750','GRBK-2750','GRBK-2850']){
    const accepted={...input,courses:[...input.courses,{code,credits:3,completed:true}]};
    assert.equal(solve(accepted,['credits']).credits,3,code);
  }
});

test('Education zero-credit field courses are connected and explicit concurrency is same-term',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'EDUC-2214',credits:2,term:0});
  const field=solve(input,['credits']);assert.equal(field.credits,2);
  assert.equal(field.audit.placements[field.audit.courses.findIndex(c=>c.code==='EDUC-2214F')],0);
  input.courses=input.courses.filter(c=>c.code!=='EDUC-2214');
  input.courses.push({code:'EDUC-3307',credits:1,term:0},{code:'EDUC-3301',credits:2,completed:true});
  input.facts={'admission:teacher-education-program':true};
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Past methods course cannot meet explicit concurrent enrollment');
  Object.assign(input.courses.at(-1),{completed:false,term:0});
  assert.equal(solve(input,['credits']).credits,3);
  input.facts['admission:teacher-education-program']=false;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
});

test('Biology clarified minimum C applies to both Biology prerequisites, not the Chemistry corequisite',()=>{
  for(const code of ['BIOL-3370','BIOL-4476']){
    const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));
    input.courses.push(...['BIOL-1121','BIOL-1122','CHEM-2200'].map(code=>({code,credits:4,completed:true})));
    input.courses.push({code,credits:4,term:0});
    const result=solve(input,['credits']);
    const gradeFlags=result.audit.flags.filter(f=>f.includes('requires grade C or better'));
    assert.ok(gradeFlags.some(f=>f.includes('BIOL-1121')));
    assert.ok(gradeFlags.some(f=>f.includes('BIOL-1122')));
    assert.ok(!gradeFlags.some(f=>f.includes('CHEM-2200')));
  }
});


test('Recital and Art exhibition require senior credits; Art also requires prior Professional Practices',()=>{
  for(const code of ['MUSC-4997','ART-4901']){
    const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));
    if(code==='ART-4901')input.courses.push({code:'ART-4900',credits:data.courses.find(c=>c.code==='ART-4900').credits,completed:true});
    const accepted=input.courses.reduce((n,c)=>n+c.credits,0);
    input.courses.push({code:'QA-STANDING',credits:93-accepted,completed:true},{code,credits:1,term:0});
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
    input.courses.find(c=>c.code==='QA-STANDING').credits++;
    assert.equal(solve(input,['credits']).credits,1);
    if(code==='ART-4901'){
      input.courses=input.courses.filter(c=>c.code!=='ART-4900');
      input.courses.find(c=>c.code==='QA-STANDING').credits+=data.courses.find(c=>c.code==='ART-4900').credits;
      assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Senior standing does not waive prior ART-4900');
    }
  }
});


test('Exercise Science concentration or permission routes do not grant unrelated-major eligibility',()=>{
  for(const target of ['EXSC-2220','EXSC-2222','EXSC-3302']){
    const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.allowPermission=false;input.courses=input.courses.map(c=>({...c,completed:true}));
    input.courses.push({code:target,credits:2,term:0});
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
    input.facts={'program:exercise-science-ba-teaching-physical-education-health-specialization':true};
    const eligible=solve(input,['credits']);assert.equal(eligible.credits,2);
    assert.ok(!eligible.audit.flags.some(f=>f.includes(target)),'Eligible program does not need permission flag');
    input.facts={};input.allowPermission=true;
    assert.ok(solve(input,['credits']).audit.flags.some(f=>f.includes(target)));
  }
});

test('provisional Biology grade scopes flag Chemistry only for all nine clarified courses',()=>{
  const groups=[[['BIOL-3347','BIOL-3353','BIOL-3355'],['BIOL-1121','BIOL-1122'],'CHEM-1210'],
    [['BIOL-3354','BIOL-3380'],['BIOL-3305','BIOL-3310'],'CHEM-1210'],
    [['BIOL-3360','BIOL-4410','BIOL-4475','BIOL-4484'],['BIOL-1121','BIOL-1122'],'CHEM-2200']];
  for(const [targets,bio,chem] of groups)for(const target of targets){
    const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));
    input.courses.push(...[...bio,chem].map(code=>({code,credits:data.courses.find(c=>c.code===code).credits,completed:true})));
    input.courses.push({code:target,credits:4,term:0});
    const result=solve(input,['credits']);const flags=result.audit.flags.filter(f=>f.includes('requires grade C or better'));
    assert.ok(flags.some(f=>f.includes(chem)),target);
    for(const code of bio)assert.ok(!flags.some(f=>f.includes(code)),target+' must not infer a Biology grade cutoff');
  }
});


test('BIOL-1107 excludes only the owner-confirmed majors and keeps Psychology eligible',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'BIOL-1107',credits:4,term:0});input.facts={'program:psychology-ba':true};
  assert.equal(solve(input,['credits']).credits,4);
  for(const id of ['biology-bs','biology-educ-ba','molecular-cell-bs','biochemistry-ba','biochemistry-bs','athletic-health-care-ba','nursing-bsn',
    'exercise-science-ba-coaching-specialization','exercise-science-ba-general-health-care-specialization','exercise-science-ba-sports-management-specialization',
    'exercise-science-ba-teaching-physical-education-health-specialization','strength-conditioning-ba']){
    input.facts={['program:'+id]:true};
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible',id);
  }
  input.facts={'program:biology-minor':true};
  assert.equal(solve(input,['credits']).credits,4,'A minor alone is not the stated major exclusion');
});


test('Classics capstone requires a prior 4000-level Latin alternative, including explicit-credit independent study',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'CLSC-4440',credits:2,term:0},{code:'LATN-4990',credits:3});
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Same-term advanced Latin is not prior completion');
  for(const code of ['LATN-4110','LATN-4120','LATN-4130','LATN-4140','LATN-4590','LATN-4600','LATN-4990']){
    const accepted=structuredClone(input);const existing=accepted.courses.find(c=>c.code===code);
    if(existing)existing.completed=true;else accepted.courses.push({code,credits:3,completed:true});
    const result=solve(accepted,['credits']);assert.equal(result.credits,2,code);
    assert.ok(!result.audit.ruleGaps.some(g=>g.startsWith('CLSC-4440:')),code+' is a fully connected capstone path');
  }
});


test('Adapted Physical Activity accepts all catalog-matched Education majors or full instructor waiver',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.allowPermission=false;input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'EXSC-3365',credits:2,term:0});
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  const ids=['art-education-ba','biology-educ-ba','chemistry-educ-ba','elementary-education-ba','secondary-education-ba','special-education-ba','english-secondary-education-ba',
    'exercise-science-ba-coaching-specialization','exercise-science-ba-teaching-physical-education-health-specialization','social-science-ba','mathematics-education-ba',
    'music-education-bme','physics-teaching-grades-6-12-certificate-ba','theology-secondary-ed-specialization','french-secondary-education-ba','spanish-secondary-education-ba'];
  for(const id of ids){input.facts={['program:'+id]:true};const result=solve(input,['credits']);assert.equal(result.credits,2,id);assert.ok(!result.audit.flags.some(f=>f.includes('EXSC-3365')));}
  input.facts={'program:education-minor':true,'program:teaching-physical-education-minor':true};
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Minors alone are not stated major eligibility');
  input.allowPermission=true;
  assert.ok(solve(input,['credits']).audit.flags.some(f=>f.includes('EXSC-3365')));
});

test('Enactus credit assignment stays internal while provisional Criminology permission remains required',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.allowPermission=false;input.courses=input.courses.map(c=>({...c,completed:true}));
  for(const code of ['ENTR-2241','ENTR-3241','ENTR-4241'])input.courses.push({code,credits:1,term:0});
  const labs=solve(input,['credits']);assert.equal(labs.credits,3);assert.ok(!labs.audit.flags.some(f=>f.includes('ENTR-')));
  input.courses.push({code:'CRIM-4780',credits:0,term:0});
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.allowPermission=true;
  const permitted=solve(input,['credits']);assert.equal(permitted.credits,3);assert.ok(permitted.audit.flags.some(f=>f.includes('CRIM-4780')));
});

test('confirmed cross-listed course requires the same prerequisite and cannot be taken twice in any QA mode',()=>{
  for(const code of ['ECON-3260','THEO-3260']){
    const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));
    input.courses.push({code,credits:3,term:0});
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible',code+' needs prior THEO-1100');
    input.courses.push({code:'THEO-1100',credits:3,completed:true});
    assert.equal(solve(input,['credits']).credits,3);
  }
  for(const includeCourseRules of [true,false])for(const history of ['neither','first','both']){
    const input=fixture();input.includeCourseRules=includeCourseRules;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));
    input.courses.push({code:'THEO-1100',credits:3,completed:true});
    input.courses.push(history==='neither'?{code:'ECON-3260',credits:3,term:0}:{code:'ECON-3260',credits:3,completed:true});
    input.courses.push(history==='both'?{code:'THEO-3260',credits:3,completed:true}:{code:'THEO-3260',credits:3,term:0});
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible',history+' accepted; courseRules='+includeCourseRules);
  }
});


test('Art junior wording is descriptive but Art Education methods needs both major and permission',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.allowPermission=false;input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'ART-3900',credits:3,term:0});
  assert.equal(solve(input,['credits']).credits,3,'Below-junior student may take Junior Seminar');
  input.courses.push({code:'ART-4457',credits:2,term:0});
  input.allowPermission=true;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Permission does not waive Art Education major');
  input.facts={'program:art-education-ba':true};input.allowPermission=false;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Major alone does not supply permission');
  input.allowPermission=true;
  const result=solve(input,['credits']);assert.equal(result.credits,5);assert.ok(result.audit.flags.some(f=>f.includes('ART-4457')));
});

test('remaining owner-confirmed Biology grade scopes distinguish all-three from Chemistry-only',()=>{
  const cases=[['BIOL-3313',['BIOL-1121','CHEM-1210','BIOL-1122'],['BIOL-1121','CHEM-1210','BIOL-1122']],
    ['BIOL-3346',['BIOL-3310','CHEM-1210'],['CHEM-1210']],['BIOL-4482',['BIOL-3305','CHEM-2200'],['CHEM-2200']]];
  for(const [target,prior,graded] of cases){
    const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));
    input.courses.push(...prior.map(code=>({code,credits:data.courses.find(c=>c.code===code).credits,completed:true})));
    input.courses.push({code:target,credits:4,term:0});
    const result=solve(input,['credits']);const flags=result.audit.flags.filter(f=>f.includes('requires grade C or better'));
    for(const code of prior)assert.equal(flags.some(f=>f.includes(code)),graded.includes(code),target+': '+code);
    assert.equal(result.credits,4);
  }
});


test('History methods allows major or minor or permission without a standing cutoff',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.allowPermission=false;input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code:'HIST-2000',credits:3,term:0});
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  for(const id of ['history-ba','history-minor']){input.facts={['program:'+id]:true};const result=solve(input,['credits']);assert.equal(result.credits,3);assert.ok(!result.audit.flags.some(f=>f.includes('HIST-2000')));}
  input.facts={};input.allowPermission=true;assert.ok(solve(input,['credits']).audit.flags.some(f=>f.includes('HIST-2000')));
});

test('Latin directed readings require both prior second-semester Latin and permission, including placement',()=>{
  for(const code of ['LATN-4590','LATN-4600']){
    const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.allowPermission=true;input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code,credits:3,term:0});
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Permission cannot waive prior Latin');
    input.courses.push({code:'LATN-1020P',credits:0,completed:true,source:'placement'});input.courses=includeLowerPlacementAwards(input.courses,data.courses);
    assert.equal(solve(input,['credits']).credits,3);
    input.allowPermission=false;assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Placement does not supply permission');
  }
});


test('deferred or owner-excluded courses cannot be planned but accepted history remains usable',()=>{
  for(const code of ['FREN-3500','SPAN-3500','INST-SA','GNST-3000','GNST-3200','ITAL-1000','ITAL-1020','MGMT-4450']){
    const input=fixture();input.includeCourseRules=false;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));
    const credits=data.courses.find(c=>c.code===code).credits;
    input.courses.push({code,credits,term:0});
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible',code);
    delete input.courses.at(-1).term;input.courses.at(-1).completed=true;
    assert.equal(solve(input,['credits']).credits,0,code+' accepted credit is retained');
  }
  assert.ok(!data.courses.some(c=>c.code==='JOUR-3399'));
});

test('optional Cooperative Education is excluded even when permission is allowed',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code:'GNST-4795',credits:0,term:0});
  for(const allowPermission of [false,true])assert.equal(highs.solve(call({...input,allowPermission}).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.courses.at(-1).completed=true;delete input.courses.at(-1).term;assert.equal(solve(input,['credits']).credits,0);
});

test('remaining Music ensembles use permission while demographic wording stays outside solver',()=>{
  const targets=data.courses.filter(c=>/^MUSC-[1234](304|305|326|327|320|321|324|325|340|341)$/.test(c.code));
  assert.equal(targets.length,40);
  for(const {code} of targets){
    const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code,credits:1,term:0});
    input.allowPermission=false;assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible',code);
    input.allowPermission=true;const r=solve(input,['credits']);assert.equal(r.credits,1);assert.ok(r.audit.flags.some(f=>f.includes(code)),code);
  }
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.allowPermission=false;input.courses=input.courses.map(c=>({...c,completed:true}));
  for(const code of ['MUSC-1308','MUSC-2309','MUSC-3308','MUSC-4309'])input.courses.push({code,credits:1,term:0});
  assert.equal(solve(input,['credits']).credits,4);
});

test('hyphenated Athletic Health Care corequisite allows prior or same term but not later',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100,100];input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'ATHC-2212',credits:3,term:0},{code:'EXSC-2263',credits:3,term:1});
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.courses.at(-1).term=0;assert.equal(solve(input,['credits']).credits,6);
  delete input.courses.at(-1).term;input.courses.at(-1).completed=true;assert.equal(solve(input,['credits']).credits,3);
});

test('Hebrew and corrected Organ lessons require their prior course; Theatre paperwork stays internal',()=>{
  for(const [target,prior,credits] of [['THEO-2020','THEO-2010',4],['MUSC-3821','MUSC-2831',1]]){
    const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code:target,credits,term:0},{code:prior,credits:1,term:0});
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible',target+' needs prior course');
    delete input.courses.at(-1).term;input.courses.at(-1).completed=true;assert.equal(solve(input,['credits']).credits,credits);
  }
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.allowPermission=false;input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code:'THTR-4950',credits:3,term:0});
  const r=solve(input,['credits']);assert.equal(r.credits,3);assert.ok(!r.audit.flags.some(f=>f.includes('THTR-4950')));
});

test('Education explicit concurrency cannot be replaced with historical enrollment',()=>{
  for(const [target,companion,credits] of [['EDUC-3333','EDUC-3332',1],['EDUC-3358','EDUC-3357',1]]){
    const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.facts={'program:music-education-bme':true};input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code:target,credits,term:0},{code:companion,credits:3,completed:true});
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible',target+' requires same term');
    input.courses.at(-1).completed=false;input.courses.at(-1).term=0;assert.equal(solve(input,['credits']).credits,4);
  }
});

test('Education major eligibility is distinct from permission and Teacher Education admission',()=>{
  for(const code of ['EDUC-3330','EDUC-4451','EDUC-4455']){
    const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code,credits:2,term:0});input.allowPermission=true;
    input.facts=Object.fromEntries(['art-education-ba','biology-educ-ba','chemistry-educ-ba','elementary-education-ba','secondary-education-ba','special-education-ba','english-secondary-education-ba','exercise-science-ba-coaching-specialization','exercise-science-ba-teaching-physical-education-health-specialization','social-science-ba','mathematics-education-ba','music-education-bme','physics-teaching-grades-6-12-certificate-ba','theology-secondary-ed-specialization','french-secondary-education-ba','spanish-secondary-education-ba'].map(id=>['program:'+id,false]));
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible',code);
    input.facts['program:music-education-bme']=true;assert.equal(solve(input,['credits']).credits,2);
  }
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code:'EXSC-4457',credits:3,term:0});input.facts={'program:elementary-education-ba':true,'admission:teacher-education-program':false};
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  input.facts['admission:teacher-education-program']=true;assert.equal(solve(input,['credits']).credits,3);
});

test('ESL Director consent is an alternative to the prior course and retains its named authority',()=>{
  for(const [code,prior] of [['ESLG-2220','ESLG-2050'],['ESLG-2930','ESLG-2040']]){
    const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code,credits:3,term:0});
    input.allowPermission=false;assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible',code);
    input.allowPermission=true;const r=solve(input,['credits']);assert.equal(r.credits,3);assert.ok(r.audit.flags.some(f=>f.includes('ESL Director')));
    input.allowPermission=false;input.courses.push({code:prior,credits:3,completed:true});assert.equal(solve(input,['credits']).credits,3);
  }
});


test('National Security retains the separate Leading People II course and recursive prior sequence',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100,100];input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'MILS-4040',credits:3,term:1},{code:'MILS-3480',credits:3,term:1},{code:'MILS-3440',credits:3,completed:true});
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Leading People II must precede National Security');
  input.courses.find(c=>c.code==='MILS-3480').term=0;
  const r=solve(input,['credits']);assert.equal(r.credits,6);assert.ok(!r.audit.ruleGaps.some(g=>g.startsWith('MILS-3480:')),'Owner-deferred lab does not create a solver condition or coverage flag');
  const prior=input.courses.find(c=>c.code==='MILS-3440');prior.completed=false;prior.term=0;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Leading People I must precede Leading People II');
});


test('Woodwind Methods accepts prior Theory I or prior Aural Skills I independently',()=>{
  for(const code of ['MUSC-1010','MUSC-1020']){
    const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.allowPermission=false;input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code:'MUSC-2211',credits:1,term:0},{code,credits:code==='MUSC-1010'?3:1,term:0});
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Alternative must be prior, not concurrent');
    delete input.courses.at(-1).term;input.courses.at(-1).completed=true;
    const r=solve(input,['credits']);assert.equal(r.credits,1);assert.ok(!r.audit.ruleGaps.some(g=>g.startsWith('MUSC-2211:')));
  }
});


test('Composition accepts prior Aural Skills I or Theory II for all five corrected courses',()=>{
  for(const target of ['MUSC-2002','MUSC-3001','MUSC-3002','MUSC-4001','MUSC-4002']){
    for(const code of ['MUSC-1020','MUSC-1011']){
      const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.allowPermission=false;input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code:target,credits:2,term:0},{code,credits:code==='MUSC-1020'?1:3,completed:true});
      const r=solve(input,['credits']);assert.equal(r.credits,2);assert.ok(!r.audit.ruleGaps.some(g=>g.startsWith(target+':')),target);
    }
    const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code:target,credits:2,term:0},{code:'MUSC-1020',credits:1,term:0});
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible',target+' cannot use concurrent aural skills');
  }
});


test('provisional Aesthetics pool derives from AE tags and needs two prior courses plus philosophy',async()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));
  input.courses.push({code:'PHIL-4800',credits:3,term:0},{code:'PHIL-2100',credits:3,completed:true},{code:'ART-1000',credits:3,completed:true},{code:'MUSC-1100',credits:3,term:0});
  const inspect=call({...input,op:'inspect'});const expanded=new Set(inspect.courses.map(c=>c.code));
  const authoritative=JSON.parse(await readFile(new URL('../catalog/2026-27/courses.json',import.meta.url),'utf8'));
  const ae=authoritative.courses.filter(c=>c.scope==='undergraduate'&&c.geneds.some(g=>g.category==='AE'));assert.ok(ae.length>0);
  for(const c of ae)assert.ok(expanded.has(c.code),c.code);
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','One prior and one concurrent AE cannot supply two prior courses');
  const music=input.courses.find(c=>c.code==='MUSC-1100');delete music.term;music.completed=true;
  assert.equal(solve(input,['credits']).credits,3,'Two prior AE courses suffice, with gened allocation disabled');
  input.courses=input.courses.filter(c=>!['ART-1000','MUSC-1100'].includes(c.code));input.courses.push({code:'SOCI-1000',credits:3,completed:true},{code:'POLS-1100',credits:3,completed:true});
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Unrelated completed courses cannot replace AE courses');
});


test('Civil capstone requires two prior technical electives and excludes the majors fixed requirements',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code:'CIVL-4600',credits:3,term:0},{code:'CIVL-3550',credits:3,completed:true},{code:'CIVL-4140',credits:3,term:0});
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Concurrent elective cannot satisfy prior-only count');
  const second=input.courses.find(c=>c.code==='CIVL-4140');delete second.term;second.completed=true;assert.equal(solve(input,['credits']).credits,3);
  input.courses=input.courses.filter(c=>!['CIVL-3550','CIVL-4140'].includes(c.code));input.courses.push({code:'CIVL-3010',credits:2,completed:true},{code:'CIVL-3510',credits:3,completed:true});
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Required-major courses cannot substitute for additional technical electives');
});


test('Philosophy Thesis requires Philosophy major and senior credit standing and department permission',()=>{
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));const base=input.courses.reduce((n,c)=>n+c.credits,0);input.courses.push({code:'QA-EARNED',credits:94-base,completed:true},{code:'PHIL-4920',credits:3,term:0});
  input.facts={'program:philosophy-ba':true,'program:philosophy-ba-professional-major':false};input.allowPermission=false;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Major and senior standing do not supply permission');
  input.allowPermission=true;input.courses.find(c=>c.code==='QA-EARNED').credits--;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Permission cannot waive senior standing');
  input.courses.find(c=>c.code==='QA-EARNED').credits++;input.facts['program:philosophy-ba']=false;input.facts['program:philosophy-minor']=true;
  assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible','Minor and permission cannot waive major');
  for(const id of ['philosophy-ba','philosophy-ba-professional-major']){input.facts['program:'+id]=true;const r=solve(input,['credits']);assert.equal(r.credits,3);assert.ok(r.audit.flags.some(f=>f.includes('PHIL-4920')&&f.includes('department')));input.facts['program:'+id]=false;}
});

test('zero-credit Junior Recital requires prior junior standing at ordinary and transfer thresholds',()=>{
  for(const transferredFromCollege of [false,true]){
    const input=fixture();input.includeCourseRules=true;input.transferredFromCollege=transferredFromCollege;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));const base=input.courses.reduce((n,c)=>n+c.credits,0);const threshold=transferredFromCollege?60:62;input.courses.push({code:'QA-EARNED',credits:threshold-1-base,completed:true},{code:'MUSC-3997',credits:0,term:0});
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
    input.courses.find(c=>c.code==='QA-EARNED').credits++;assert.equal(solve(input,['credits']).credits,0);
  }
});


test('international non-native English status controls ESL language Core and swimming proficiency supplies Fitness',()=>{
  const keep=new Set([...codes,'ENGL-1010','THEO-1100','EXSC-1115','PHIL-2100','ENGL-1020','ENGL-1550','THEO-2000','THEO-2100','PHIL-3250','PHIL-2550','HIST-1100','HIST-1101','MATH-1020','ASTR-1300','NASC-2300','BUSI-2230','ESLG-2930']);
  const input=fixture();input.includeGeneds=true;input.maxima=[100];input.internationalStudent=true;input.nativeLanguages=['spanish'];
  input.courses=data.courses.filter(c=>keep.has(c.code)).map(c=>({code:c.code,credits:c.credits,completed:true,source:'bc'}));
  input.courses.push({code:'EXSC-SWMP',credits:0,completed:true,source:'proficiency'});
  const result=solve(input,['credits']);assert.equal(result.credits,0);
  for(const [id,code] of [['core:language','ESLG-2930'],['core:fitness','EXSC-SWMP']])assert.ok(result.audit.allocations.find(r=>r.id===id).courses.some(i=>result.audit.courses[i].code===code));
  for(const patch of [{internationalStudent:false},{nativeLanguages:['english','spanish']},{nativeLanguages:[]}])assert.equal(highs.solve(call({...input,...patch}).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  const reduced={...input,transferredFromCollege:true,perspectiveBranch:'language',faithBranch:'faith',courses:[...input.courses,{code:'QA-TRANSFER',credits:60,completed:true,source:'college'}]};
  const reducedResult=solve(reduced,['credits']);assert.equal(reducedResult.audit.geneds.pathway,'reduced');assert.ok(reducedResult.audit.allocations.find(r=>r.id==='core:language').courses.some(i=>reducedResult.audit.courses[i].code==='ESLG-2930'));
  assert.equal(highs.solve(call({...reduced,internationalStudent:false}).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');
  assert.throws(()=>call({...input,internationalStudent:'yes'}),/must be a boolean/);
  for(const includeCourseRules of [false,true])assert.throws(()=>call({...input,includeGeneds:false,includeCourseRules,courses:[...fixture().courses,{code:'EXSC-SWMP',credits:0}]}),/accepted zero-credit award only/);
  assert.throws(()=>call({...input,courses:input.courses.map(c=>c.code==='EXSC-SWMP'?{...c,credits:1}:c)}),/zero-credit/);
  assert.throws(()=>call({...input,courses:input.courses.map(c=>c.code==='EXSC-SWMP'?{...c,source:'college'}:c)}),/proficiency source/);
});


test('comprehensive exams use the final fall-spring academic year for any horizon',()=>{
  for(const startSeason of ['fall','spring'])for(const terms of [6,7,8,9]){
    const input=fixture();input.includeCourseRules=true;input.startSeason=startSeason;input.maxima=Array(terms).fill(100);input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code:'CHEM-COMP',credits:0,term:0});
    const offset=Number(startSeason==='spring'),lastYear=Math.floor((terms-1+offset)/2);
    for(let t=0;t<terms;t++){input.courses.at(-1).term=t;const status=highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status;assert.equal(status,Math.floor((t+offset)/2)===lastYear?'Optimal':'Infeasible',startSeason+' '+terms+' term '+t);}
    delete input.courses.at(-1).term;input.courses.at(-1).completed=true;assert.equal(solve(input,['credits']).credits,0);
  }
});


test('optional topics internships and coops are never automatically scheduled but accepted credit remains usable',()=>{
  for(const code of ['CHEM-4980','GRDN-1980','EXSC-4790','ENGR-4799','INTB-4780'])for(const includeCourseRules of [false,true]){
    const input=fixture();input.includeCourseRules=includeCourseRules;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code,credits:data.courses.find(c=>c.code===code).credits,term:0});
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible',code);
    delete input.courses.at(-1).term;input.courses.at(-1).completed=true;assert.equal(solve(input,['credits']).credits,0);
  }
});

test('required internship remains available for its program',()=>{
  const def=data.definitions.find(p=>p.id==='evangelization-catechesis-ba-youth-ministry-catechesis-specialization');
  const input={includeGeneds:false,includeCourseRules:false,programs:[def.id],maxima:[100,100],courses:data.courses.filter(c=>def.fixed.includes(c.code)||c.code.startsWith('EVCA-')||c.code.startsWith('THEO-')).map(c=>({code:c.code,credits:c.credits,completed:true,source:'bc'}))};
  input.courses.find(c=>c.code==='EVCA-4790').completed=false;input.courses.find(c=>c.code==='EVCA-4790').term=0;
  assert.equal(solve(input,['credits']).credits,data.courses.find(c=>c.code==='EVCA-4790').credits);
});


test('source-owned mandatory prerequisites reject concurrent placement and independently reject corrupted witnesses',()=>{
  for(const [target,prior,credits] of [['THEO-2020','THEO-2010',4],['MGMT-2550','MGMT-1550',3],['ECON-4140','ECON-2100',3]]){
    const input=fixture();input.includeCourseRules=true;input.maxima=[100,100];input.courses=input.courses.map(c=>({...c,completed:true})).filter(c=>c.code!==prior);input.courses.push({code:prior,credits:data.courses.find(c=>c.code===prior).credits,term:0},{code:target,credits,term:1});
    if(target==='ECON-4140')input.courses.push({code:'ECON-2090',credits:3,completed:true});
    const result=solve(input,['credits']);const index=result.audit.courses.findIndex(c=>c.code===prior);
    const values={...result.values,['x_'+index+'_0']:0,['x_'+index+'_1']:1};assert.throws(()=>call({...input,op:'audit',values}),target+' corrupted prior timing');
    input.courses.find(c=>c.code===prior).term=1;
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible',target+' concurrent prerequisite');
  }
});

test('Core and gened audit rejects corrupted allocation witnesses from a valid complete plan',()=>{
  const keep=new Set([...codes,'ENGL-1010','THEO-1100','EXSC-1115','EXSC-1100','PHIL-2100','FREN-1000','FREN-1020','ENGL-1020','ENGL-1550','THEO-2000','THEO-2100','PHIL-3250','PHIL-2550','HIST-1100','HIST-1101','MATH-1020','ASTR-1300','NASC-2300','BUSI-2230']);
  const input=fixture();input.includeGeneds=true;input.maxima=[100];input.courses=data.courses.filter(c=>keep.has(c.code)).map(c=>({code:c.code,credits:c.credits,completed:true,source:'bc'}));
  const result=solve(input,['credits']);
  for(const id of ['core:language','core:fitness','gened:NW','gened:WC']){
    const r=result.audit.allocations.findIndex(r=>r.id===id);assert.ok(r>=0);const values={...result.values};
    for(const c of result.audit.allocations[r].courses)values['a_'+r+'_'+c]=0;
    assert.throws(()=>call({...input,op:'audit',values}),id+' missing allocation');
  }
});


test('French introductory courses exclude native speakers and Elementary student teaching requires senior standing plus permission',()=>{
  for(const code of ['FREN-1000','FREN-1020']){
    const input=fixture();input.includeCourseRules=true;input.nativeLanguages=['english','french'];input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));if(code==='FREN-1020')input.courses.push({code:'FREN-1000',credits:4,completed:true});input.courses.push({code,credits:4,term:0});
    assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');input.nativeLanguages=['english'];assert.equal(solve(input,['credits']).credits,4);
  }
  const input=fixture();input.includeCourseRules=true;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));const existing=input.courses.reduce((n,c)=>n+c.credits,0);input.courses.push({code:'QA-PRIOR',credits:93-existing,completed:true},{code:'EDUC-4492',credits:12,term:0});
  input.allowPermission=true;assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');input.courses.find(c=>c.code==='QA-PRIOR').credits++;
  input.allowPermission=false;assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');input.allowPermission=true;const result=solve(input,['credits']);assert.equal(result.credits,12);assert.ok(result.audit.flags.some(f=>f.toLowerCase().includes('instructor')&&f.includes('student teaching')),JSON.stringify(result.audit.flags));
});

test('deferred variable-credit Latin independent study cannot be scheduled but actual accepted credits are retained',()=>{
  const input=fixture();input.includeCourseRules=false;input.maxima=[100];input.courses=input.courses.map(c=>({...c,completed:true}));input.courses.push({code:'LATN-4990',credits:2,term:0});assert.equal(highs.solve(call(input).lp,{output_flag:false,time_limit:10}).Status,'Infeasible');delete input.courses.at(-1).term;input.courses.at(-1).completed=true;assert.equal(solve(input,['credits']).credits,0);
});
