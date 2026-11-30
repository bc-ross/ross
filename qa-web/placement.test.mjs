import test from 'node:test';
import assert from 'node:assert/strict';
import { includeLowerPlacementAwards } from './placement.mjs';
const catalog = ['FREN-1000P','FREN-1020P','FREN-2010P','SPAN-1000P','SPAN-1020P'].map(code=>({code,incomingOnly:true}));
test('higher accepted placement includes only lower awards in its language, once',()=>{
  const input=[{code:'FREN-2010P',credits:0,completed:true,source:'placement'}];
  const result=includeLowerPlacementAwards(input,catalog);
  assert.deepEqual(result.map(c=>c.code),['FREN-2010P','FREN-1000P','FREN-1020P']);
  assert.ok(result.every(c=>c.completed&&c.credits===0&&c.source==='placement'));
  assert.deepEqual(includeLowerPlacementAwards(result,catalog),result);
  assert.equal(input.length,1);
});
test('1020P includes 1000P; ordinary and unaccepted courses imply no awards',()=>{
  assert.equal(includeLowerPlacementAwards([{code:'SPAN-1020P',completed:true}],catalog).length,2);
  for(const row of [{code:'FREN-2010',completed:true},{code:'FREN-2010P',completed:false}])
    assert.deepEqual(includeLowerPlacementAwards([row],catalog),[row]);
});
test('an existing lower award is accepted without duplication or future lock',()=>{
  const result=includeLowerPlacementAwards([{code:'FREN-1020P',completed:true},{code:'FREN-1000P',completed:false,term:2}],catalog);
  assert.equal(result.length,2);
  assert.equal(result[1].completed,true);
  assert.equal(result[1].term,undefined);
});
