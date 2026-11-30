# Nursing, Honors eligibility and Military Science review

This batch directly edits the [course catalog](../../catalog/2026-27/courses.json). It resolves 52 previously pending undergraduate records, reducing the undergraduate review queue from 138 to 86. Gened memberships remain unchanged at 530. A reviewed course condition is not a claim of a complete degree or program audit.

## Nursing level definitions and prerequisites

The saved [BSN program evidence](../programs/source-records/nursing--nursing-bsn.md) explicitly defines the levels. These are published lists, not deductions from course numbers or a sample schedule:

| Level | Courses |
| --- | --- |
| I | NURS-3120, NURS-3140, NURS-3200, NURS-3210, NURS-3350 |
| II | NURS-3400, NURS-3410, NURS-3520, NURS-3530, NURS-3710, NURS-3800 |
| III | NURS-4100, NURS-4110, NURS-4200, NURS-4210, NURS-4220 |
| IV (reference only) | NURS-4600, NURS-4700, NURS-4800, NURS-4810, NURS-4900, NURS-4910 |

The [published BSN page](https://coursecatalog.benedictine.edu/courses-instruction/nursing/nursing-bsn/) also states a B- minimum in each Nursing course for progression. Expanded prior-course predicates retain that minimum as a student-verification note; ROSS does not collect grades. Examination-average, GPA, clinical documentation and other program progression policies still require a complete program-level pass; this batch does not claim to enforce them.

| Courses | Explicit prior bundle |
| --- | --- |
| NURS-3400, 3410, 3500, 3510, 3520, 3530, 3710, 3800, 4200, 4210, 4220, 4310 | All Level I courses |
| NURS-4500, 4510, 4600, 4700 | All Level II courses |
| NURS-4900, 4910 | All Level III courses |

Existing clinical corequisites are retained with ordinary prior-or-same timing. No general next-level prerequisite was invented. In particular, NURS-4200/4210/4220 explicitly say Level I; NURS-4100/4110 and 4800/4810 list reciprocal corequisites without explicit prior-level bundles. That unevenness remains an internal review question. Older NURS-3500/3510/4310/4500/4510 descriptions are preserved; their absence from the current BSN level lists does not authorize deleting them.

NURS-3000, 3140, 3200, 3210, 3300 and 3350 explicitly require admission to Nursing. This is represented as `admission:nursing-major`, separately from a declared or intended program. QA missing admission evidence produces a coverage gap; explicit false evidence prevents enrollment. NURS-1100's age requirement and other remaining course questions remain unresolved.

The earlier owner question requesting level membership is answered by the saved source. No owner answer is needed for the explicit membership lists themselves.

## Honors course eligibility

HONR-1030, 2400, 2600 and SMST1 through SMST9 require `program:honors-program`. HONR-2200 additionally requires prior HONR-1030; HONR-2450 additionally requires prior THEO-1100. The AE suffix on the HONR-2200 prerequisite is a gened label, not an alternative.

This connects individual course eligibility only. Honors curriculum, the recurring participation obligation, project approval and program-specific composition substitution remain within deferred program work. No invented sequence is attached to the nine participation codes. The existing internal program unlock approach is retained.

Evidence: saved [course records](../../catalog/2026-27/courses.json), [Honors descriptions](https://coursecatalog.benedictine.edu/course-descriptions/honr/). Live retrieval of Honors and Nursing pages encountered the site's browser verification/403 response; the pre-existing saved catalog evidence was used, rather than treating that response as missing academic requirements.

## Military Science and other rules

- MILS-1260: prior MILS-1160 OR department chair consent. Consent follows normal permission handling, not a mandatory additional course.
- MILS-3020/3120/4020/4120 retain the explicitly listed corequisites MILS-3160/3260/4160/4260 respectively. Reciprocal corequisites can be scheduled together.
- MILS-4040: prior MILS-3480 plus prior-or-same MILS-1000. MILS-4080: prior MILS-4040 plus prior-or-same MILS-1000. Designed-for-seniors wording alone is not converted to an extra standing restriction.
- MILS-1020/1120/2020/2120: tactical exercises and physical conditioning describe coursework. Continuation wording alone is not an explicit course prerequisite.
- GRBK-1500 cannot earn credit with GRBK-1750. Series membership does not itself impose program admission.
- POLS-1100 cannot earn credit with POLS-3800. The latter is absent from current course descriptions; retain the exclusion without fabricating a course or replacement.
- MCOM-4990 requires prior chair approval and a pre-approved educational-goals contract, included in the permission action reason. Variable credits still need explicit input.

Military Science live evidence was checked against the [2026-27 descriptions](https://coursecatalog.benedictine.edu/course-descriptions/mils/).

## Outstanding questions and limits

Owner resolved both: GNST-3110 requires mandatory junior standing AND instructor permission. The lead production assignment for THTR-3110/3120/4110/4120 is internal stage-play administration and is entirely excluded from solver conditions and action flags. Nursing progression inconsistencies and older course availability remain questions. Explicit deferrals remain in the [single register](../questions.md).

The prior batch is documented in [Language, Physics and Graphic Design](./language-physics-graphic.md). It added the advanced accepted placement awards and the GRDN-3900 spring/non-final-term rule. The owner subsequently confirmed automatic lower placement awards in QA: selecting 1020P includes 1000P; selecting 2010P includes both. Tests now exercise that normalization through actual WASM Core allocation. Ordinary earned courses never imply placement awards.

## Validation

Meaningful WASM/HiGHS regressions cover Honors eligibility plus prior-course timing, the Military Science permission alternative and reciprocal corequisites, explicit versus missing Nursing admission, and complete prior Level I/II/III bundles with clinical companions. Placement regressions verify lower awards supply Core at zero additional credits. Final results are recorded in the handoff checkpoint after verification.

Final verification: Rust workspace tests pass; WASM rebuild passes; all 50 browser-orchestration/WASM/HiGHS tests pass; editor diagnostics and JavaScript syntax checks pass; diff whitespace check passes. The running server returns HTTP 200 for the placement helper. No new visual browser interaction was claimed.
