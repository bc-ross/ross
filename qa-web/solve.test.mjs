import {test} from 'node:test';
import assert from 'node:assert/strict';
import {auditedSolution,solveSchedule} from './solve.mjs';

const solution=(Status='Optimal')=>({Status,ObjectiveValue:3,Columns:{x_0_0:{Primal:1}}});
const noIncumbent={Status:'Time limit reached',ObjectiveValue:NaN,Columns:{x_0_0:{Index:0,Lower:0,Upper:1}}};
const audit={courses:[{credits:3}],placements:[0]};
const call=input=>input.op==='inspect'?{pathway:'full'}:input.op==='audit'?audit:{lp:input.stage};
test('timeout column metadata is not treated as solution values',()=>{
  assert.equal(auditedSolution(noIncumbent,()=>assert.fail('must not audit metadata')),null);
  assert.equal(auditedSolution({...solution(),Columns:{x_0_0:{}}},()=>assert.fail()),null);
  assert.throws(()=>solveSchedule({maxima:[18]},call,{solve:()=>noIncumbent}),/Feasibility is still unknown/);
});
test('later timeout preserves earlier audited schedule without optimality claim',()=>{
  let calls=0;
  const result=solveSchedule({maxima:[18]},call,{solve:()=>++calls===1?solution():noIncumbent});
  assert.equal(calls,2);assert.equal(result.proven,false);
  assert.equal(result.credits,3);assert.equal(result.peak,3);assert.equal(result.deviation,0);
});
test('timeout incumbent must pass independent audit',()=>{
  assert.throws(()=>auditedSolution(solution('Time limit reached'),()=>{throw Error('invalid witness');}),/invalid witness/);
});
test('all optimal audited stages retain the optimality claim',()=>{
  const result=solveSchedule({maxima:[18]},call,{solve:()=>solution()});
  assert.equal(result.proven,true);
});
