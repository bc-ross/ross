import loadHighs from '/highs.mjs';
const ready = Promise.all([
  WebAssembly.instantiateStreaming(fetch('/core.wasm'),{}).then(r=>r.instance.exports),
  loadHighs({locateFile:()=>new URL('/highs.wasm',self.location.href).href}),
]);
function call(core,input) {
  const bytes = new TextEncoder().encode(JSON.stringify(input));
  const ptr = core.qa_alloc(bytes.length);
  new Uint8Array(core.memory.buffer,ptr,bytes.length).set(bytes);
  let packed;
  try { packed = core.qa_request(ptr,bytes.length); }
  finally { core.qa_free(ptr,bytes.length); }
  const out = Number(packed & 0xffffffffn), len = Number(packed >> 32n);
  let result;
  try { result = JSON.parse(new TextDecoder().decode(new Uint8Array(core.memory.buffer,out,len))); }
  finally { core.qa_free(out,len); }
  if (result.error) throw Error(result.error);
  return result.ok;
}
self.onmessage = async ({data}) => {
  const {id,input} = data;
  try {
    const [core,highs] = await ready;
    if (input.op === 'catalog') { self.postMessage({id,result:call(core,input)}); return; }
    const report=call(core,{...input,op:'inspect'});
    const branches=report.pathway==='reduced'?['faith','inquiry'].flatMap(faithBranch=>['global','language'].map(perspectiveBranch=>({faithBranch,perspectiveBranch}))):[{}];
    let best,proven=true;
    for(const branch of branches){
      let credits,peak,result,infeasible=false;
      for (const stage of ['credits','peak','deviation']) {
        self.postMessage({id,progress:`${report.pathway} ${branch.faithBranch??''} ${branch.perspectiveBranch??''}: solving ${stage}…`});
        const {lp} = call(core,{...input,...branch,stage,credits,peak});
        result = highs.solve(lp,{output_flag:false,mip_rel_gap:0,mip_abs_gap:0,time_limit:20});
        if(result.Status==='Infeasible'){infeasible=true;break;}
        if (result.Status !== 'Optimal') {
          if(result.Status!=='Time limit reached'||!result.Columns)throw Error(`${stage}: ${result.Status}. No audited schedule returned.`);
          proven=false;
          // Only an independently decoded/audited incumbent may be returned.
          const incumbent=Object.fromEntries(Object.entries(result.Columns).map(([k,v])=>[k,v.Primal]));
          call(core,{...input,...branch,op:'audit',values:incumbent});
        }
        if (stage === 'credits') credits = Math.round(result.ObjectiveValue);
        if (stage === 'peak') peak = Math.round(result.ObjectiveValue);
      }
      if(infeasible)continue;
      const values = Object.fromEntries(Object.entries(result.Columns).map(([k,v])=>[k,v.Primal]));
      const audit = call(core,{...input,...branch,op:'audit',values});
      const candidate={...audit,credits,peak,deviation:result.ObjectiveValue};
      if(!best||credits<best.credits||(credits===best.credits&&(peak<best.peak||(peak===best.peak&&candidate.deviation<best.deviation))))best=candidate;
    }
    if(!best)throw Error('Infeasible for the supplied candidates, requirements and semester limits. No audited schedule returned.');
    self.postMessage({id,result:{...best,proven}});
  } catch (error) { self.postMessage({id,error:String(error.message ?? error)}); }
};
