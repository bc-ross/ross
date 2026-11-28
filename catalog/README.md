# Catalog evidence and executable coverage

[Research index](../REBUILD.md) · [Owner decisions](../rebuild/decisions.md) · [Questions](../rebuild/questions.md)

Target edition: 2026-2027. Source extraction is deliberately separate from reviewed executable policy.

## Current checkpoint — supersedes historical batch counts below

See the [consolidated review](../rebuild/review-2026-11-28.md) and [course register](../rebuild/courses/coverage.md). The authoritative course inventory has 1,646 records: 1,551 undergraduate and 95 graduate evidence entries. Saved extraction has 1,647 entries after retired ARCH-3100 removal; the normalized Marketing-code consolidation accounts for the remaining difference. NULL credits are owner-confirmed zero; missing/variable credits are not zero. Course records own 530 distinct operative gened memberships; the 531 raw memberships include that Marketing duplication.

There are 79 executable program course-selection profiles, not complete credentials. Browser QA compares all four reduced-gened branches, checks accepted-history companion fulfillment, expands reviewed course prerequisites and computes standing from prior credits. Remaining course clauses, offerings, repeats, proficiency input, residency, total-BC horizon orchestration and degree-capacity checks are incomplete. Earlier batch sections below document development history and do not override this checkpoint.

## Saved evidence

First normalized department bundle: [Math/CS course rules](./2026-27/math-cs.json), 46 course definitions with source text, credits/offering evidence, code-referenced conditions, and owner corrections. The loader parses these declarative records, applies them to a restricted candidate universe, and reports uncertain offerings/external references. It does not yet compute prerequisite closure, placement/standing evidence, or all departmental administrative policies.

- [Course/category extraction](./2026-27/source-extraction.json): 1,648 description blocks from 61 subjects and 531 memberships across 13 gened categories. Includes graduate description records from the source index; graduate programs remain excluded. Structured/raw credit and offering fields and full description text are retained. NULL is not converted to zero.
- [Program source extraction](./2026-27/program-sources.json): 126 discovered undergraduate/non-major program pages, including the separately discovered Liberal Studies page. Includes exact extracted requirement-table cells and prose. Deferred pages remain evidence, not active requirements. All records explicitly remain unreviewed source.

Both files were saved from the shared catalog browser extraction during the current research. The category source URLs are stored in each category; each course stores its subject-page path. Program URLs and review status are explicit. These snapshots are reproducible inputs for normalization, not a declaration that the catalog is complete or correct.

## Executable coverage now

| Area | Implemented | Still needed |
| --- | --- | --- |
| Gened eligibility | All 531 source memberships; tests compare each category against the saved source | Ongoing course-specific conditions and source changes |
| Foundations / Skills | Full and reduced requirements, Foundation/Skills sharing limits, NW lab/prefix distribution, distinct WC fulfillments | Automatic comparison of reduced alternative branches; remaining individual-course reviews |
| Core | Composition, theology, conditional Nursing wellness substitution, PHIL-2100/2310 alternatives, Fitness; Core/Foundation exclusion; PHIL course credit exclusion | Deferred Honors substitution scope and whole-student orchestration |
| Language | Explicit same-language competency levels, accepted first-semester history, second-semester completion requirement, approved evidence with no synthetic credits | Review/normalize every language course's placement and enrollment restrictions; advanced/alternative evidence ingestion |
| Reduced transfer selection | Transfer-entry AND 60 college-earned credits; AP/IB/CLEP/placement excluded; unresolved origins remain unresolved | Integration with full accepted-award/student input model |
| Nested course conditions | AND/OR, prerequisite timing, corequisite timing, immediately-previous term, contextual facts, scoped permission, grade notes, unresolved nodes | Normalize/review all 1,648 source descriptions; compute standing/proficiency facts from full student model |
| Course-specific gened conditions | Explicit allocation conditions compiled and audited for planned courses | Reviewed historical fulfillment-evidence contract; do not treat missing historical evidence as automatic satisfaction |
| Programs | 30 course-selection slices: original 10 plus 20 declarative profiles listed in the additional-program batches below | Remaining program normalizations, including combined Math/Secondary Education; administrative/residency/other non-course rules remain separate and incomplete |
| Source contradictions | Preserved as evidence; explicit unresolved nodes refuse authoritative solving | Owner/faculty resolution of outstanding questions |

`programs::append` is a course-selection slice, not certification of a complete credential audit. Source extraction and candidate eligibility must never silently enable unreviewed rules. The existing limited program allocation scopes are not a universal model of all internal overlapping requirements.

## Important open policy

Owner has confirmed that Core courses cannot also satisfy Foundations. PHIL-2100 and PHIL-2310 are not Foundation-eligible in the saved lists, and their descriptions prohibit taking both for credit. The Core builder now installs both exclusions explicitly. PHIL-2310 can always replace PHIL-2100, including reduced geneds. No Foundation eligibility is inferred from the philosophy prefix.

The reduced Philosophy substitution is resolved. Physics lab identity, program-table discrepancies, and explicit deferrals remain in the question register. AP conversion, external transfer-equivalency integration, distinction-program requirements, residency interpretation, and Summer remain deferred as recorded there.

## Additional minor bundle

Fourteen additional [data-backed minor profiles](./2026-27/program-slices.json) bring the total to 24 course-selection slices. See [scope and remaining questions](../rebuild/programs/additional-minors.md). Accepted-history allocation coverage does not certify future enrollment or a complete credential audit.

The second batch adds Physics, History, French, Spanish, and Political Economy minors, plus Economics BA: **30 total course-selection slices**. Physics uses the owner-confirmed lecture pool; ASTR eligibility remains deferred. Economics uses the four-credit MATH-1220 definition, consistent with its program table.

The third batch adds Finance minor, Marketing minor, and Theology BA: **33 total course-selection slices**. Allocation-subset limits enforce Marketing's at-most-one SALE elective and Theology's at-most-one EVCA elective in both the auditor and MIP solver. See [batch details](../rebuild/programs/additional-minors.md).
