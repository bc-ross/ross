// Course-oriented source normalization. Unsupported prose remains unresolved evidence.
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
const root=fileURLToPath(new URL('../',import.meta.url));
if(fs.existsSync(path.join(root,'catalog/2026-27/courses.json'))&&!process.argv.includes('--refresh-source'))throw Error('Course records already exist. Source reimport requires --refresh-source and review of the resulting diff; it must not overwrite authored rules automatically.');
const read=p=>JSON.parse(fs.readFileSync(path.join(root,p),'utf8'));
const source=read('catalog/2026-27/source-extraction.json');
const reviewed=read('catalog/2026-27/math-cs.json');
const categories={
  'Global Perspective':'GP','Aesthetic Experience':'AE','Faith':'F','Historical Inquiry':'HI',
  'Mathematical Reasoning':'MR','Understanding the Natural World':'NW','Philosophical Inquiry':'PI',
  'Person & Community':'PC','Person and Community':'PC','Oral Communication':'OC',
  'Person and Community in the Contemporary World':'PC',
  'Scientific Method':'SM','Visual Communication':'VC','Western Perspective':'WP','Written Communication':'WC',
};
const canonical=code=>code==='MKTG-3100'?'MKTG-2100':code.replace(/^MTKG-/,'MKTG-');
const entries=new Map();
const join=(kind,children)=>children.length===1?children[0]:{kind,children};
function exactExpression(raw,timing){
  const text=raw.replace(/\u00a0/g,' ').trim().replace(/\.$/,'').trim();
  if(/^[A-Z]{2,6}-\d{4}$/.test(text))return {kind:'course',code:canonical(text),timing,minimum_grade:null};
  // Only homogeneous, explicitly worded conjunctions/disjunctions. Mixed logic
  // and prose are retained for review, never assigned guessed precedence.
  for(const operator of ['and','or']){
    const parts=text.split(new RegExp(`\\s+${operator}\\s+`,'i'));
    if(parts.length>1&&parts.every(s=>/^[A-Z]{2,6}-\d{4}$/.test(s.trim())))return join(operator==='and'?'all':'any',parts.map(s=>exactExpression(s.trim(),timing)));
  }
  return undefined;
}
const cue=/\b(?:prerequisit|corequisit|permission|consent|approval|standing|must\s+(?:be|have|take|also|complete)|may\s+(?:not|only)|cannot|not\s+(?:open|available|eligible)|only\s+for|restricted|require[ds]?|concurrent|previously|prior\s+to|C[-–]?\s+or\s+better|placement|admission|admitted|accepted\s+into|majors?\s+only)/i;
for(const row of source.courses){
  const code=canonical(row.code);
  if(entries.has(code)){
    if(code==='MKTG-2100'&&row.code==='MKTG-3100'){
      entries.get(code).alternate_source_evidence=[...(entries.get(code).alternate_source_evidence??[]),row];
      continue; // Owner explicitly identifies these as the same Principles course.
    }
    throw Error(`Duplicate course after normalization: ${code}`);
  }
  const number=code.split('-')[1];
  const graduate=/^\d+$/.test(number)&&Number(number)>=5000;
  const clauses=[...row.text.matchAll(/(Prerequisite\(s\)|Corequisite\(s\)):\s*(.*?)(?=(?:Prerequisite\(s\)|Corequisite\(s\)|General Education Categories):|$)/gs)].map(m=>({type:m[1].startsWith('Pre')?'prerequisite':'corequisite',source_text:m[2].trim()}));
  const prose=row.text.split(/Prerequisite\(s\):|Corequisite\(s\):|General Education Categories:/)[0];
  const body=row.term?prose.slice(prose.indexOf(row.term)+row.term.length):prose;
  const proseConditions=body.split(/(?<=[.!?])\s+/).filter(s=>cue.test(s));
  const enrollment=[];const unresolved=[];
  for(const c of clauses){const expression=exactExpression(c.source_text,c.type==='prerequisite'?'prior':'prior_or_same');if(expression)enrollment.push(expression);else unresolved.push(c);}
  for(const text of proseConditions)unresolved.push({type:'prose_condition',source_text:text});
  const approved=reviewed.courses.find(c=>c.code===code);
  const fixed=/^\((NULL|\d+)(?:\s+credits?)?\)$/i.exec((row.hours??'').trim());
  entries.set(code,{
    code,title:row.title,scope:graduate?'graduate-description':'undergraduate',
    credits:fixed?(fixed[1].toUpperCase()==='NULL'?0:Number(fixed[1])):null,
    credit_source_text:row.hours,offering_source_text:row.term,
    geneds:[],
    enrollment_condition:approved?approved.condition:(enrollment.length?join('all',enrollment):null),
    condition_status:approved?'reviewed-existing':unresolved.length?'needs-review':clauses.length?'exact-explicit-grammar':'no-condition-cue-found',
    unresolved:approved?[]:unresolved,
    clause_evidence:clauses,
    source_url:'https://coursecatalog.benedictine.edu'+row.path,
    source_text:row.text,
    reviewed_definition:approved??null,
  });
}
for(const category of source.categories){
  const id=categories[category.name];if(!id)throw Error(`Unknown category name: ${category.name}`);
  for(const raw of category.codes){
    const code=canonical(raw);
    if(!entries.has(code))entries.set(code,{code,title:null,scope:'description-missing',credits:null,geneds:[],condition_status:'description-missing',enrollment_condition:null,unresolved:[{type:'missing_description',source_text:'Listed on gened category page but missing from the saved course-description extraction.'}],source_url:'https://coursecatalog.benedictine.edu'+category.path});
    const course=entries.get(code);
    if(!course.geneds.some(g=>g.category===id))course.geneds.push({category:id,fulfillment_condition:null,condition_status:'eligibility-only-see-course-conditions',source_url:'https://coursecatalog.benedictine.edu'+category.path});
  }
}
const courses=[...entries.values()].sort((a,b)=>a.code.localeCompare(b.code));
const counts={};for(const c of courses)counts[c.condition_status]=(counts[c.condition_status]??0)+1;
const output={schema_version:1,edition:'2026-2027',scope_note:'Course-owned gened memberships. Condition coverage is explicitly partial: exact grammar is not a complete manual prose audit; unresolved evidence is never a permission waiver.',courses};
fs.writeFileSync(path.join(root,'catalog/2026-27/courses.json'),JSON.stringify(output,null,2)+'\n');
const cell=s=>String(s??'').replaceAll('|','\\|').replaceAll('\n',' ');
const undergraduate=courses.filter(c=>c.scope==='undergraduate');
const md=['# Course rule normalization coverage','',
  'Course records own gened eligibility. Reverse category indexes are derived at build time; edit [course records](../../catalog/2026-27/courses.json), not a second hand-maintained course list. The generator imports the saved evidence once; it is not a runtime policy interpreter.','',
  `Records: **${courses.length}**; undergraduate descriptions: **${undergraduate.length}**; gened memberships: **${courses.reduce((n,c)=>n+c.geneds.length,0)}**.`,
  '', '## Review boundaries','',
  'Existing Math/CS rules retain their previous reviewed status. Homogeneous explicit course-code AND/OR clauses can be represented exactly. Mixed logic, permission/standing/placement text, and prose conditions remain in the unresolved queue. “No condition cue found” means a scan found no recognized cue; it does not certify unrestricted enrollment. No unresolved rule is converted into an approval or silently omitted from a complete audit claim.',
  '', '## Status counts','', ...Object.entries(counts).map(([k,v])=>`- ${k}: ${v}`),
  '', '## Undergraduate course register','', '| Course | Geneds | Condition status | Evidence needing review |','| --- | --- | --- | --- |',
  ...undergraduate.map(c=>`| ${cell(c.code)} | ${c.geneds.map(g=>g.category).join(', ')} | ${c.condition_status} | ${cell(c.unresolved.map(u=>u.source_text).join(' / '))} |`),
  '', '## Gened references missing descriptions','',...courses.filter(c=>c.scope==='description-missing').map(c=>`- ${c.code}: ${c.geneds.map(g=>g.category).join(', ')}`),''];
fs.mkdirSync(path.join(root,'rebuild/courses'),{recursive:true});
fs.writeFileSync(path.join(root,'rebuild/courses/coverage.md'),md.join('\n'));
console.log(JSON.stringify({records:courses.length,undergraduate:undergraduate.length,genedMemberships:courses.reduce((n,c)=>n+c.geneds.length,0),statuses:counts},null,2));
