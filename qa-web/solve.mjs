// A terminal status alone does not establish that HiGHS found an incumbent.
export function auditedSolution(result, audit) {
  const entries=Object.entries(result.Columns??{});
  if(!Number.isFinite(result.ObjectiveValue)||!entries.length||entries.some(([,c])=>!Number.isFinite(c.Primal)))return null;
  const values=Object.fromEntries(entries.map(([name,c])=>[name,c.Primal]));
  return audit(values);
}

function metrics(audit, terms) {
  const loads=Array(terms).fill(0);let credits=0;
  audit.placements.forEach((term,i)=>{
    if(!Number.isInteger(term))return;
    const course=audit.courses[i];credits+=course.credits;
    if(!course.exempt)loads[term]+=course.credits;
  });
  const total=loads.reduce((a,b)=>a+b,0);
  return {credits,peak:Math.max(...loads),deviation:loads.reduce((sum,v)=>sum+Math.abs(terms*v-total),0)};
}

export function solveSchedule(input, call, highs, progress=()=>{}) {
  const report=call({...input,op:'inspect'});
  const branches=report.pathway==='reduced'?['faith','inquiry'].flatMap(faithBranch=>['global','language'].map(perspectiveBranch=>({faithBranch,perspectiveBranch}))):[{}];
  let best,proven=true,timedOut=false;
  for(const branch of branches){
    let credits,peak,candidate;
    for(const stage of ['credits','peak','deviation']){
      progress(`${report.pathway} ${branch.faithBranch??''} ${branch.perspectiveBranch??''}: solving ${stage}...`);
      const {lp}=call({...input,...branch,stage,credits,peak});
      const result=highs.solve(lp,{output_flag:false,mip_rel_gap:0,mip_abs_gap:0,time_limit:20});
      if(result.Status==='Infeasible'){
        if(candidate)throw Error(`${stage}: infeasible after an audited feasible stage; solver/model inconsistency.`);
        break;
      }
      if(!['Optimal','Time limit reached'].includes(result.Status))throw Error(`${stage}: ${result.Status}. No audited schedule returned.`);
      const audit=auditedSolution(result,values=>call({...input,...branch,op:'audit',values}));
      if(result.Status==='Time limit reached'){proven=false;timedOut=true;}
      if(!audit){
        if(result.Status==='Optimal')throw Error(`${stage}: solver reported optimal without complete solution values.`);
        // Keep the previous independently audited stage, if one exists.
        break;
      }
      candidate={...audit,...metrics(audit,input.maxima.length)};
      if(stage==='credits')credits=candidate.credits;
      if(stage==='peak')peak=candidate.peak;
    }
    if(candidate&&(!best||candidate.credits<best.credits||(candidate.credits===best.credits&&(candidate.peak<best.peak||(candidate.peak===best.peak&&candidate.deviation<best.deviation)))))best=candidate;
  }
  if(!best)throw Error(timedOut?'Solver time limit reached before finding an audited feasible schedule. Feasibility is still unknown; this does not mean your plan is impossible.':'Infeasible for the supplied candidates, requirements and semester limits. No audited schedule returned.');
  return {...best,proven};
}
