# Manual audit: first subjects and remaining eligibility rules

Read the complete saved descriptions for the initial no-condition-cue subject group rather than trusting the scanner. Thirty-nine records now have a substantive source review; three missed clauses were moved into review. One of those, BIOL-1107, was then resolved by the owner. Five older pending eligibility rules and nine provisional Biology grade scopes were also connected.

Current undergraduate counts: 39 needs-review; 471 no-condition-cue-found; 355 reviewed-source-batch; 152 reviewed-owner; 11 owner-provisional; 490 reviewed-explicit-clauses; 46 reviewed-existing. Total undergraduate records remain 1564. There are 530 gened memberships, unchanged. Graduate evidence remains outside scope.

## BIOL-1107 restriction missed by the scanner

The description explicitly tells students intending biology- or health-related majors not to enroll. Owner confirmed this exact excluded-major group:

- Biology BS; Biology Education BA; Molecular and Cell Biology BS.
- Biochemistry BA and BS.
- Athletic Health Care BA; Nursing BSN.
- All four Exercise Science BA specializations: Coaching, General Health Care, Sports Management, Teaching Physical Education and Health.
- Strength and Conditioning BA.

Psychology remains eligible. The [PSYC-4050 description](https://coursecatalog.benedictine.edu/course-descriptions/psyc/) explicitly recommends BIOL-1107, which prompted the owner to confirm that Psychology should not be excluded. This is a major restriction; a Biology minor alone is not an excluded major. No blanket science-major exclusion was inferred.

The course owns a NOT/ANY condition over the explicit program identities. Future/deferred program identities `molecular-cell-bs` and `biology-educ-ba` follow their saved catalog program slugs; their presence in an eligibility condition does not implement their degree profiles or resume Secondary Education. Existing supported program selections provide their corresponding facts; QA can explicitly supply context for profiles not yet executable.

Evidence: [course records](../../catalog/2026-27/courses.json), [Biology descriptions](https://coursecatalog.benedictine.edu/course-descriptions/biol/), and owner confirmation.

## Provisional minimum-grade scope

Owner explicitly labels all nine interpretations below **provisional**. All listed course prerequisites remain required and prior-only; minimum C applies to Chemistry only. ROSS does not collect or verify grades. The ambiguous original clause stays in internal review even though the provisional solver predicate is connected.

| Courses | Required Biology prerequisites, no inferred minimum grade | Chemistry prerequisite requiring C or better |
| --- | --- | --- |
| BIOL-3347, 3353, 3355 | BIOL-1121 AND BIOL-1122 | CHEM-1210 |
| BIOL-3354, 3380 | BIOL-3305 AND BIOL-3310 | CHEM-1210 |
| BIOL-3360, 4410, 4475, 4484 | BIOL-1121 AND BIOL-1122 | CHEM-2200 |

These have `reviewed-owner-provisional` status. They do not resolve BIOL-3313, BIOL-3346 or BIOL-4482; their differently worded clauses were asked separately and remain unanswered. BIOL-3370/4476's previously confirmed Biology-only C requirements remain distinct.

## Explicit remaining eligibility rules

- EXSC-2220/2222: Exercise Science Teaching Physical Education and Health specialization OR Coaching specialization OR instructor permission. Unrelated majors and Exercise Science minor alone do not automatically qualify.
- EXSC-3302: Exercise Science Teaching Physical Education and Health specialization OR Elementary Education major OR instructor permission.
- MUSC-3200: Music Education BME AND EDUC-3357 prior/same. Observation hours are coursework. The note directing Music Education students away from EDUC-3358 is retained as program advice, not converted into a course-credit exclusion.
- THTR-4790: junior standing AND instructor permission; satisfactory academic progress is a verification note, without an invented numeric GPA threshold. The permission branch cannot waive standing.

These connect individual course conditions only. Deferred Secondary Education curricula and student-teaching placement rules remain parked.

## Thirty-nine no-cue records manually reviewed

ACCT-2090; ARCH-1300/2300/2301; ART-1000/1010/1030/2109/2410/2600/2800/3411/3412/3413/3414/3415/3601/3602/3700/3803/4460/4600; ASTR-1300/1400; BIOL-1050/1105/1121/1122; BUSI-2230/2650/3710/3901; CHEM-3401/3501/3980/4980; CIVL-1000/2150/4440.

Their complete saved descriptions state no additional entry predicate beyond separately recorded exclusions or program obligations. This is a source review, not institutional certification that unwritten requirements do not exist. Course audiences, cameras/materials, laboratory activities and continuation titles do not independently create prerequisite courses.

Noteworthy distinctions:

- BUSI-2650 explicitly excludes credit with MATH-1220; the course-owned exclusion is now recorded as well as the previously existing policy handling. Generic duplicate-rule handling remains unchanged.
- BUSI-3901 is repeatable, with at most six SIBC credits applicable toward graduation. This aggregate graduation-credit cap is preserved in course notes and remains unimplemented in the current QA repeated-enrollment model; it is not an entry prerequisite.
- CHEM-3501's Chemistry/Biochemistry program obligation remains attached to CHEM-3500 for those majors. The lab description does not authorize an unconditional new entry rule on every lab enrollment.
- BIOL-1050 narrative says NW/SM, while authoritative structured/category memberships list SM only. Memberships were preserved and the discrepancy was added to internal review; no silent NW award.
- ART-2800/3803 personal camera requirements are course materials, not academic prerequisites.
- Bare/NULL comprehensive-exam descriptions remain no-cue evidence rather than being certified as unrestricted or assigned senior standing merely from their titles. CHEM-4457 remains within deferred Secondary Education work.

Two additional scanner misses still require owner clarification: ART-3900's junior-year wording, and ART-4457's “by arrangement for Art Education majors.” Both now remain needs-review rather than being passed as no-cue/unrestricted.

## Verification

Rust workspace tests and all 58 QA/WASM/HiGHS tests passed after the initial audit and provisional Biology changes. The subsequent owner-confirmed BIOL-1107 exclusion list passed its focused actual WASM/HiGHS test across all twelve excluded program identities, with Psychology and Biology-minor-only contexts allowed. The subsequent WASM rebuild and all six course-record Rust regressions pass. The latest suite contains 59 tests; the full suite was not repeated after that final targeted data addition. No new visual browser verification was performed.

### Owner follow-up: Art and remaining Biology grade scope

- ART-3900: junior standing is NOT mandatory; junior-year language is descriptive.
- ART-4457: Art Education major status AND permission are mandatory; permission does not waive the major restriction.
- BIOL-3313: minimum C in all three prior prerequisites, BIOL-1121, CHEM-1210 and BIOL-1122.
- BIOL-3346: minimum C only in CHEM-1210; BIOL-3310 remains required.
- BIOL-4482: minimum C only in CHEM-2200; BIOL-3305 remains required.

These five answers are confirmed, distinct from the nine previously provisional Biology interpretations. Confusing source wording remains in internal review; no student grades are collected. Five pending records resolved: undergraduate needs-review is now 34; no-cue remains 416. WASM rebuild and both focused actual WASM/HiGHS regressions pass. The suite now contains 65 tests; the full 63-test run was the preceding batch and was not repeated for this targeted follow-up.
