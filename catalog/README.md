# Catalog evidence and executable coverage

[Research index](../REBUILD.md) · [Owner decisions](../rebuild/decisions.md) · [Questions](../rebuild/questions.md)

Target edition: 2026-2027. Source extraction is deliberately separate from reviewed executable policy.

## Saved evidence

- [Course/category extraction](./2026-27/source-extraction.json): 1,648 description blocks from 61 subjects and 531 memberships across 13 gened categories. Includes graduate description records from the source index; graduate programs remain excluded. Structured/raw credit and offering fields and full description text are retained. NULL is not converted to zero.
- [Program source extraction](./2026-27/program-sources.json): 126 discovered undergraduate/non-major program pages, including the separately discovered Liberal Studies page. Includes exact extracted requirement-table cells and prose. Deferred pages remain evidence, not active requirements. All records explicitly remain unreviewed source.

Both files were saved from the shared catalog browser extraction during the current research. The category source URLs are stored in each category; each course stores its subject-page path. Program URLs and review status are explicit. These snapshots are reproducible inputs for normalization, not a declaration that the catalog is complete or correct.

## Executable coverage now

| Area | Implemented | Still needed |
| --- | --- | --- |
| Gened eligibility | All 531 source memberships; tests compare each category against the saved source | Ongoing course-specific conditions and source changes |
| Foundations / Skills | Full and reduced requirements, Foundation/Skills sharing limits, NW lab/prefix distribution, distinct WC fulfillments | Core, complete proficiency evidence, automatic comparison of reduced alternative branches |
| Reduced transfer selection | Transfer-entry AND 60 college-earned credits; AP/IB/CLEP/placement excluded; unresolved origins remain unresolved | Integration with full accepted-award/student input model |
| Nested course conditions | AND/OR, prerequisite timing, corequisite timing, immediately-previous term, contextual facts, scoped permission, grade notes, unresolved nodes | Normalize/review all 1,648 source descriptions; compute standing/proficiency facts from full student model |
| Course-specific gened conditions | Explicit allocation conditions compiled and audited for planned courses | Reviewed historical fulfillment-evidence contract; do not treat missing historical evidence as automatic satisfaction |
| Programs | Course/selection slices for Math minor, CS minor/BS, History BA, Chemistry BA/BS, Biochemistry BA/BS | All other program normalizations; administrative/residency/other non-course rules remain separate and unimplemented |
| Source contradictions | Preserved as evidence; explicit unresolved nodes refuse authoritative solving | Owner/faculty resolution of outstanding questions |

`programs::append` is a course-selection slice, not certification of a complete credential audit. Source extraction and candidate eligibility must never silently enable unreviewed rules. The existing limited program allocation scopes are not a universal model of all internal overlapping requirements.

## Important open policy

Owner has confirmed that Core courses cannot also satisfy Foundations. PHIL-2100 and PHIL-2310 are not Foundation-eligible in the saved lists, and their descriptions prohibit taking both for credit. Preserve the restriction during Core integration; do not invent eligibility from the philosophy prefix. The Core/Foundation exclusion is confirmed policy awaiting Core integration, not an unanswered question.

The reduced Philosophy substitution, Physics lab identity, program-table discrepancies, and explicit deferrals remain in the question register. AP conversion, external transfer-equivalency integration, distinction-program requirements, residency interpretation, and Summer remain deferred as recorded there.
