import fs from 'node:fs';
import {fileURLToPath} from 'node:url';
const root=new URL('../',import.meta.url);
const data=JSON.parse(fs.readFileSync(new URL('catalog/2026-27/courses.json',root),'utf8'));
const counts={};for(const c of data.courses)counts[c.condition_status]=(counts[c.condition_status]??0)+1;
const undergraduate=data.courses.filter(c=>c.scope==='undergraduate');
const cell=s=>String(s??'').replaceAll('|','\\|').replaceAll('\n',' ');
const lines=['# Course rule normalization coverage','',
  'Course records own gened eligibility. Reverse indexes are generated from [course records](../../catalog/2026-27/courses.json). This report is regenerated from those records without reimporting or overwriting authored rules.','',
  `Records: **${data.courses.length}**; undergraduate records: **${undergraduate.length}** (${undergraduate.filter(c=>!c.incoming_only).length} non-incoming-only course records and ${undergraduate.filter(c=>c.incoming_only).length} incoming-only award records); distinct gened memberships: **${data.courses.reduce((n,c)=>n+c.geneds.length,0)}**.`,
  '', '## Review boundaries','',
  'Existing Math/CS definitions retain their reviewed status. Exact explicit grammar and reviewed clause batches preserve source logic; unresolved prose remains in the register. No-condition-cue-found is a scan result, not proof of unrestricted admission. Course normalization coverage and browser enforcement coverage are different; this report does not claim complete prerequisite support.',
  '', '## Status counts (including graduate source evidence)','',...Object.entries(counts).sort().map(([k,v])=>`- ${k}: ${v}`),
  '', '## Undergraduate course register','', '| Course | Geneds | Enrollment condition status | Additional gened-condition review | Evidence needing review |','| --- | --- | --- | --- | --- |',
  ...undergraduate.map(c=>`| ${cell(c.code)} | ${c.geneds.map(g=>g.category).join(', ')} | ${c.condition_status} | ${cell(c.gened_condition_review?.status??(c.geneds.length?'not separately reviewed':'not applicable'))} | ${cell(c.unresolved.map(u=>u.source_text).join(' / '))} |`),''];
fs.writeFileSync(fileURLToPath(new URL('rebuild/courses/coverage.md',root)),lines.join('\n'));
console.log(JSON.stringify(counts));
