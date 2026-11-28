import fs from 'node:fs';

const path = new URL('../catalog/2026-27/courses.json', import.meta.url);
const data = JSON.parse(fs.readFileSync(path, 'utf8'));
const rows = [];
const otherRows = [];
const escape = text => text.replaceAll('|', '\\|').replaceAll('\n', ' ');
for (const course of data.courses.filter(c => c.scope === 'undergraduate')) {
  const clauses = (course.clause_evidence ?? []).filter(clause =>
    new Set(clause.source_text.match(/[A-Z]{2,6}-\d{4}/g) ?? []).size > 1 &&
    /minimum grade|grade of|or better|C or|C- or/i.test(clause.source_text));
  course.internal_review = (course.internal_review ?? []).filter(item => item.kind !== 'minimum-grade-scope');
  for (const clause of clauses) {
    const resolved = ['BIOL-3312', 'BIOL-3345'].includes(course.code);
    const status = resolved ? 'Owner clarified; retain for wording review' : 'Review candidate; no new interpretation authorized';
    course.internal_review.push({kind: 'minimum-grade-scope', status, source_text: clause.source_text});
    rows.push(`| ${course.code} | ${escape(clause.source_text)} | ${status} | ${escape((course.owner_decisions ?? []).join(' '))} |`);
  }
  if (!course.internal_review.length) delete course.internal_review;
  for (const item of (course.internal_review ?? []).filter(item => item.kind !== 'minimum-grade-scope')) {
    otherRows.push(`| ${course.code} | ${escape(item.source_text)} | ${escape(item.status)} | ${escape((course.owner_decisions ?? []).join(' '))} |`);
  }
}
fs.writeFileSync(path, JSON.stringify(data, null, 2) + '\n');
fs.writeFileSync(new URL('../rebuild/courses/internal-review.md', import.meta.url), `# Internal catalog wording review

Owner requests preservation of every confusing instance for later internal review. The [complete unresolved-clause register](./coverage.md) retains other prerequisite, eligibility and missing-reference issues. This supplementary list flags multi-course prerequisite clauses mentioning a grade minimum for scope review. It is a conservative candidate scan, not a claim that each clause is ambiguous or that every possible ambiguity has already been discovered. Future reviews must retain newly discovered confusing wording here or in the coverage register. These are internal notes, not student-facing warnings or new academic rules.

BIOL-3312: minimum C applies to BIOL-1121 and BIOL-1122 only. BIOL-3345: minimum C applies only to CHEM-1210. Both remain listed because the published wording warrants review even though the owner resolved executable behavior. Do not generalize either answer to other courses.

Regenerate with \`node scripts/course-internal-review.mjs\`. Review markers live on the course records and do not alter solver conditions. Graduate evidence is outside this review's scope.

| Course | Published clause | Internal status | Owner clarification |
|---|---|---|---|
${rows.join('\n')}

## Other retained confusing wording

These entries include owner-clarified rules and pending wording questions. Their status distinguishes them; retaining a note does not authorize a new solver restriction.

| Course | Published clause | Internal status | Owner clarification |
|---|---|---|---|
${otherRows.join('\n')}
`);
console.log(`Flagged ${rows.length} multi-course grade-scope clauses for internal review.`);
