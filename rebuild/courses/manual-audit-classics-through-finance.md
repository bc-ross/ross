# Manual audit: Classics through Finance

Read all 66 remaining no-condition-cue descriptions in the CLSC/CLST/CRIM/CSCI/DANC/ECON/EENG/ENGL/ENTR/EVCA/EXSC/FINC/FIAR/FORL subject group. Forty-eight have now been substantively reviewed without adding an unstated entry prerequisite. One missed Latin prerequisite was connected. Six other records were moved into needs-review. Eleven bare/NULL or comprehensive-exam records remain unverified.

Current undergraduate queues: 45 needs-review and 416 no-condition-cue-found. The pending count increased because manual review found previously missed clauses; it is not a measure of lost work. Other counts: 404 reviewed-source-batch, 152 reviewed-owner, 11 owner-provisional, 490 reviewed-explicit-clauses, 46 reviewed-existing. Total records and gened memberships remain 1564 and 530 respectively. Graduate evidence is outside scope.

## CLSC-4440: missed explicit prerequisite

The [Classics description](https://coursecatalog.benedictine.edu/course-descriptions/clsc/) says a 4000-level Latin course must have been completed. The course-owned condition now requires at least one prior course from all seven current qualifying records:

- LATN-4110, LATN-4120, LATN-4130, LATN-4140.
- LATN-4590, LATN-4600, LATN-4990.

Same-term Latin does not qualify. No additional senior-standing or Classics-major-only restriction was inferred from capstone context. LATN-4990 remains an alternative even though its credits are variable. QA needs explicit credits to plan that alternative; it does not invent a credit amount. The regression's supplied credits are test input only. A catalog-wide Rust regression checks that the pool includes every current undergraduate LATN course numbered 4000–4999, so a future catalog addition cannot silently be omitted from this reviewed pool.

## New questions, not guessed rules

| Records | Evidence / question | Status |
| --- | --- | --- |
| EXSC-3365 | One eligibility sentence permits Health/PE, Coaching, Secondary/Elementary Education OR instructor discretion; the next narrows this to Teaching PE/Education. Which governs? | Owner asked whether broader list plus permission applies. No rule selected. |
| ENTR-2241/3241/4241 | Enactus advisor initiates credit after assignment to an agreed project; course also says open to all. Internal administration, or an approval/action flag? | Owner asked. No approval gate invented. |
| CRIM-4780 | Business-professional, business-challenge and Business-faculty-recommendation wording appears on a Criminology course. Which faculty authority is intended? | Owner asked to choose Criminology authority, preserve Business authority, or leave unresolved. |
| ECON-3260 | Cross-listed THEO-3260 explicitly requires THEO-1100, while ECON-3260 lists no prerequisite. Are prerequisites meant to match, and how should the credit identity work? | Internal question preserved; no prerequisite or credit exclusion inferred from cross-listing alone. |

These records retain original descriptions and an internal manual-audit note. Deferred Secondary Education work is not resumed by preserving the EXSC discrepancy.

## Forty-eight descriptions manually reviewed

CRIM-1000/3200/4790; DANC-3800; ECON-1000/1010/2090/2100/3010/3980; EENG-2010; ENGL-1500/1550/1575/1600/1650/1700/1750/3020/4310; ENTR-1241/2100/3120/4100; EVCA-2100/2150/3200/3300/3400/4500/4790; EXSC-1150/2209/2211/2240/2250/2263/3340/3351/3352/3353/3354/3355/3356/3357/3358; FIAR-1100; FINC-4940.

This means no additional entry predicate is stated in those complete saved descriptions. It does not certify unwritten institutional rules or implement all program obligations. Gened memberships and previously authored conditions remain unchanged.

Important distinctions retained in the [course records](../../catalog/2026-27/courses.json):

- CRIM-4790's chair consultation is advice, not an explicit enrollment-permission requirement. Its four-credit graduation applicability cap and 50 work hours per academic credit are recorded; aggregate repeated-enrollment credit handling is incomplete.
- ENTR-1241 and ENTR-2241/3241/4241 state six-credit graduation caps using Cray Lab/Enactus wording. The texts are preserved without assuming the differently named caps are one group. Advisor/project administration remains a separate open question on the latter three records.
- ECON-3980 permits repeated enrollment when subject matter differs. Owner's distinct-topic enrollment-instance rule remains; current QA cannot represent repeated instances of a single code.
- ECON-1010's designed-for-non-business/non-economics audience does not state a prohibition comparable to BIOL-1107's explicit “do not enroll.” No major exclusion was inferred.
- EXSC-2240's intended audience and historical Leisure Management wording do not themselves establish a current majors-only restriction or a new supported program.
- EVCA-4790's usual multi-semester or summer delivery does not authorize an invented fixed duration or resume deferred Summer scheduling.
- Bare comprehensive and pilot-course descriptions remain unverified, rather than receiving guessed entry rules.

## Verification

WASM rebuild passes. The actual WASM/HiGHS Classics regression checks all seven prior Latin alternatives, variable-credit independent study with supplied credits, no capstone rule gap on those supplied cases, and infeasibility with only same-term Latin. The new catalog-wide Rust pool regression and the other course-record checks are run together. Final results are recorded in the handoff checkpoint. No new visual browser verification or optimizer-specific workaround was introduced.

Final verification for this batch: all seven course-record Rust tests pass; focused actual WASM/HiGHS Classics regression passes; WASM rebuild, editor diagnostics, JavaScript syntax and diff whitespace checks pass. The QA suite now contains 60 tests; the full suite was not repeated for this targeted prerequisite and source-review batch.
