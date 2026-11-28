// Explicit clause forms reviewed for this normalization batch. Unsupported forms
// and additional prose remain unresolved; this is not general natural-language parsing.
import fs from 'node:fs';
const path=new URL('../catalog/2026-27/courses.json',import.meta.url);
const data=JSON.parse(fs.readFileSync(path,'utf8'));
const all=children=>children.length===1?children[0]:{kind:'all',children};
const any=children=>children.length===1?children[0]:{kind:'any',children};
function clause(raw,timing,code){
  const text=raw.replaceAll('\u00a0',' ').trim().replace(/\.$/,'').trim();
  const permissionAlternative=/^(.+) or ((?:permission|consent|approval) of (?:the )?(?:instructor|department chair|chair|department chairman))$/i.exec(text);
  if(permissionAlternative){const left=clause(permissionAlternative[1],timing,code),right=clause(permissionAlternative[2],timing,code);if(left&&right)return any([left,right]);}
  const course=/^([A-Z]{2,6}-\d{4})$/.exec(text);
  if(course)return {kind:'course',code:course[1],timing,minimum_grade:null};
  const standing=/^(Sophomore|Junior|Senior) standing$/i.exec(text);
  if(standing)return {kind:'standing_at_least',level:standing[1].toLowerCase()};
  if(/^Junior or senior standing$/i.test(text))return {kind:'standing_at_least',level:'junior'};
  const permission=/^(?:Permission|Consent|Approval) of (?:the )?(instructor|department chair|chair|department chairman)$/i.exec(text);
  if(permission)return {kind:'permission',id:`course:${code}:permission`,authority:permission[1].toLowerCase(),reason:text};
  const grade=/^(?:Grade of )?([A-C][+\-–]?) or better in (?:both )?(.+)$/i.exec(text);
  if(grade){const inner=clause(grade[2],timing,code);if(inner&&['course','all'].includes(inner.kind)){const mark=c=>{if(c.kind==='course')c.minimum_grade=grade[1].replace('–','-');else c.children.forEach(mark);};mark(inner);return inner;}}
  if(/^[A-Z]{2,6}-\d{4}(?:\s*,\s*[A-Z]{2,6}-\d{4})+$/.test(text))return all(text.split(',').map(s=>clause(s.trim(),timing,code)));
  const trailingGrade=/^([A-Z]{2,6}-\d{4}) with (?:a )?minimum grade of ([A-C][+\-–]?)$/i.exec(text);
  if(trailingGrade)return {kind:'course',code:trailingGrade[1],timing,minimum_grade:trailingGrade[2].replace('–','-')};
  if(/^Freshman or sophomore standing$/i.test(text))return {kind:'standing_below_junior'};
  // Explicit comma-separated conjunction with final 'and': all listed items required.
  if(!/\bor\b/i.test(text)&&/\band\b/i.test(text)){
    const parts=text.split(/\s*,\s*|\s+and\s+/i).map(s=>s.replace(/^and\s+/i,'').trim()).filter(Boolean);
    const children=parts.map(s=>clause(s,timing,code));if(children.length>1&&children.every(Boolean))return all(children);
  }
  if(!/\band\b|,/i.test(text)&&/\s+or\s+/i.test(text)){
    const children=text.split(/\s+or\s+/i).map(s=>clause(s,timing,code));if(children.every(Boolean))return any(children);
  }
  return null;
}
let changed=0;
for(const c of data.courses){
  if(c.scope!=='undergraduate'||!['needs-review','exact-explicit-grammar'].includes(c.condition_status))continue;
  // Labels such as "Pre or Corequisite(s)" must not leave a dangling "Pre or"
  // on the preceding prerequisite clause. All label wording stays as evidence.
  c.clause_evidence=[...c.source_text.matchAll(/((?:Pre[- ]?or\s+)?(?:Prerequisite|Corequisite|Co-requisite)(?:\(s\)|s)?):\s*(.*?)(?=(?:(?:Pre[- ]?or\s+)?(?:Prerequisite|Corequisite|Co-requisite)(?:\(s\)|s)?):|General Education Categories:|$)/gis)].map(m=>({type:/corequisite|co-requisite|pre[- ]?or/i.test(m[1])?'corequisite':'prerequisite',source_text:m[2].trim()}));
  const expressions=[],unresolved=[];
  for(const evidence of c.clause_evidence??[]){const expression=clause(evidence.source_text,evidence.type==='prerequisite'?'prior':'prior_or_same',c.code);if(expression)expressions.push(expression);else unresolved.push(evidence);}
  unresolved.push(...c.unresolved.filter(u=>u.type==='prose_condition'));
  if(expressions.length)c.enrollment_condition=all(expressions);
  if(unresolved.length===0&&(c.clause_evidence??[]).length){c.condition_status='reviewed-explicit-clauses';changed++;}
  c.unresolved=unresolved;
}
const acct=data.courses.find(c=>c.code==='ACCT-4200');
acct.enrollment_condition=all([
  any(['accounting-ba','finance-ba','finance-minor'].map(id=>({kind:'fact',id:'program:'+id}))),
  {kind:'standing_at_least',level:'senior'},
  ...['ACCT-2090','FINC-3100'].map(code=>({kind:'course',code,timing:'prior',minimum_grade:null})),
]);
acct.condition_status='reviewed-owner-provisional';acct.unresolved=[];
acct.owner_decisions=['Senior standing applies to everyone provisionally; revisit as deferred D12.'];
const prerequisite=(code,grade=null,timing='prior')=>({kind:'course',code,timing,minimum_grade:grade});
for(const [code,expression] of Object.entries({
  'CHEM-3511':all([prerequisite('CHEM-3500','C'),prerequisite('CHEM-3501','C')]),
  'ATHC-2213':all([prerequisite('ATHC-2212'),prerequisite('EXSC-2263',null,'prior_or_same')]),
  'ATHC-3312':all([prerequisite('ATHC-2213'),prerequisite('BIOL-2242',null,'prior_or_same'),prerequisite('BIOL-2243',null,'prior_or_same')]),
  'ATHC-3364':any([prerequisite('EXSC-2263'),all([prerequisite('BIOL-2242'),prerequisite('BIOL-2243')])]),
  'ATHC-4407':any([prerequisite('EXSC-2263'),prerequisite('EXSC-3366')]),
  'BIOL-2260':prerequisite('BIOL-1121','C'),
  'BIOL-3305':all([prerequisite('BIOL-1122','C'),prerequisite('CHEM-1210',null,'prior_or_same')]),
  'BIOL-3310':all(['BIOL-1121','BIOL-1122','CHEM-1200'].map(c=>prerequisite(c,'C'))),
})){
  const c=data.courses.find(c=>c.code===code);if(!c)throw Error(`Missing reviewed course ${code}`);
  c.enrollment_condition=expression;
  c.unresolved=c.unresolved.filter(u=>u.type!=='prerequisite'&&u.type!=='corequisite');
  if(code==='BIOL-2260'){c.non_enrollment_notes=c.unresolved.map(u=>u.source_text);c.unresolved=[];}
  if(c.unresolved.length===0)c.condition_status=code==='CHEM-3511'?'reviewed-owner':'reviewed-source-batch';
}
const paired={
 'CHEM-1010':['CHEM-1011'],'CHEM-1011':['CHEM-1010'],
 'CHEM-1200':['CHEM-1201'],'CHEM-1201':['CHEM-1200'],
 'CHEM-1210':['CHEM-1211'],'CHEM-1211':['CHEM-1210'],
 'PHYS-2000':['PHYS-2101'],'PHYS-2010':['PHYS-2111'],
 'PHYS-2100':['PHYS-2101'],'PHYS-2101':['PHYS-2000','PHYS-2100'],
 'PHYS-2110':['PHYS-2111'],'PHYS-2111':['PHYS-2010','PHYS-2110'],
};
const labs=new Set(['ASTR-1300','ASTR-1400','BIOL-1105','BIOL-1107','BIOL-1121','BIOL-1122','BIOL-2243','CHEM-1011','CHEM-1201','CHEM-1211','PHYS-1100','PHYS-1200','PHYS-2101','PHYS-2111']);
for(const c of data.courses){
  if(c.geneds.some(g=>g.category==='NW'))c.natural_world_lab=labs.has(c.code);
  if(paired[c.code]){
    c.gened_companion_codes=paired[c.code];
    for(const g of c.geneds){g.fulfillment_condition={kind:'any_credited_course',codes:paired[c.code]};g.condition_status='reviewed-companion-completion';}
    c.unresolved=c.unresolved.filter(u=>!/^Students must also take and successfully complete .+ to fulfill the general education requir/i.test(u.source_text));
  }
  const prior=[];const collect=node=>{if(!node)return;if(node.kind==='course'&&node.timing==='prior')prior.push(node);for(const child of node.children??[])collect(child);};collect(c.enrollment_condition);
  c.unresolved=c.unresolved.filter(u=>{
    const count=/^C or better in both pre-reqs\.$/.test(u.source_text)?2:/^C or better in the pre-req\.$/.test(u.source_text)?1:0;
    if(count&&prior.length===count&&(!c.enrollment_condition.children||c.enrollment_condition.kind==='all')){prior.forEach(n=>n.minimum_grade='C');return false;}return true;
  });
  if(c.unresolved.length===0&&c.condition_status==='needs-review')c.condition_status=c.code==='CHEM-3511'?'reviewed-owner':'reviewed-source-batch';
}
fs.writeFileSync(path,JSON.stringify(data,null,2)+'\n');
console.log(`Reviewed explicit-clause records: ${changed}; owner-provisional ACCT-4200 recorded.`);
