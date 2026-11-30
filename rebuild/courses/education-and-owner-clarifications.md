# Education course rules and owner clarifications

This batch resolves 30 pending undergraduate records in the [authoritative course catalog](../../catalog/2026-27/courses.json), reducing the queue from 81 to 51. Gened memberships remain 530. Secondary Education implementation and student-teaching rules remain deferred; this batch reviews clear elementary/general course conditions and does not implement that deferred program.

## Owner-confirmed decisions

- MENG-4830: MENG-3240 prior or same semester OR instructor permission. These are its only enrollment requirements; no major, science-field or engineering-field restriction.
- Applicable obsolete Great Books subject-prefix references were replaced with GRBK throughout project text, including saved source extraction. GRBK-3750 requires any one of prior GRBK-1750, GRBK-2750, GRBK-2850. No alias/replay script or extra enrollment path was introduced. Existing GRBK-3750 gened memberships remain PC and WC; its narrative HI label was not silently promoted into a new membership.
- BIOL-3370 and BIOL-4476: minimum C applies to BOTH prior BIOL-1121 and BIOL-1122. CHEM-2200 remains prior-or-same, with no inferred minimum grade. Confusing grade wording is retained for internal review. Other Biology grade-scope questions remain separate and unanswered.
- ART-4901: senior credit standing AND prior ART-4900.
- MUSC-4997: senior credit standing, not a final-calendar-year condition.
- NURS-1100: its published minimum age of 16 is recorded here only for planning purposes; the solver ignores age entirely, without an age input, fact, constraint or verification flag. Registered Nurse observation is coursework.

## Education course conditions

Teacher Education admission uses an explicit `admission:teacher-education-program` fact. Declaring an Education program does not establish admission. Missing evidence remains a QA coverage gap; explicit false evidence prevents affected enrollment.

| Course | Connected requirements |
| --- | --- |
| EDUC-3301 | Teacher Education admission; EDUC-3307 prior/same |
| EDUC-3303 | Teacher Education admission; EDUC-3314 prior/same |
| EDUC-3307 | Teacher Education admission; EDUC-3301 **same term** |
| EDUC-3312 | Teacher Education admission; EDUC-3313 prior/same |
| EDUC-3313 | Teacher Education admission; EDUC-3312 **same term** |
| EDUC-3314 | Teacher Education admission; MATH-1110 AND MATH-1120 prior/same; EDUC-3315 AND EDUC-3303 prior/same |
| EDUC-3317 | Teacher Education admission; EDUC-3319 **same term**; EDUC-3301 AND EDUC-3307 prior/same |
| EDUC-3319 | Teacher Education admission; EDUC-3301 AND EDUC-3318 prior/same |
| EDUC-2214 | EDUC-2214F prior/same |
| EDUC-3320 | Teacher Education admission; prior EDUC-2222; EDUC-3320F AND EDUC-2226 prior/same |
| EDUC-3324 | Prior EDUC-2222 AND EDUC-2226; EDUC-3324F prior/same |

The letter-suffixed field courses EDUC-2214F/3320F/3324F already exist as zero-credit records with reciprocal corequisites. The earlier parser did not recognize their references; no missing course or replacement was invented. Explicit prose saying “taken concurrently” uses exact same-term timing. Ordinary corequisite fields retain the owner's prior-or-same semantics.

EDUC-2201, 2226, 3315 and 3318 retain their existing course prerequisites/corequisites; observation, service-learning and practicum activities are coursework. EDUC-2800 and 3340 do not gain entry restrictions merely because their descriptions require practical or field experiences. Transportation and professor approval of an alternative field-work activity do not become blanket enrollment-permission requirements.

Evidence: saved descriptions in [course records](../../catalog/2026-27/courses.json), linked to the [Education catalog](https://coursecatalog.benedictine.edu/course-descriptions/educ/).

## Other explicit source rules

- NURS-3120: critical thinking and assessment skills describe coursework, not an additional course prerequisite. Program-wide requirements remain separate.
- NURS-3900: Nursing major, represented by `program:nursing-bsn`, with no invented permission alternative.
- POLS-1200/1250: Constitutional Fellows participation OR instructor permission. These are individual course eligibility rules; Fellows curriculum remains deferred.
- EXSC-4402: an Exercise Science major specialization, Strength and Conditioning BA, OR instructor permission. The four Exercise Science specialization labels come from saved program pages: Coaching, General Health Care, Sports Management, Teaching Physical Education and Health. An Exercise Science minor alone does not satisfy a major-only restriction.
- EXSC-4411: declared Exercise Science BA Sports Management specialization. No extra senior-standing restriction or invented prerequisite courses.

Some declaration facts refer to saved program profiles not yet available as executable QA program choices. That preserves explicit academic meaning without claiming their curricula are implemented; context facts remain available for QA.

## Validation and remaining work

Actual WASM/HiGHS regressions cover the MENG permission/course alternative, all three corrected Great Books prerequisite branches, zero-credit field-course inclusion, exact concurrent enrollment versus historical credit, Teacher Education admission, Biology minimum-grade flag scope, and senior standing plus Art's independent prior course. Verification results are recorded in the latest handoff checkpoint.

The remaining 51 pending undergraduate records include explicit deferrals, ambiguous grade scope, program/admission questions and unresolved elective pools. The 513 no-condition-cue records still need a separate substantive audit. Neither queue count establishes complete catalog correctness. See the [question register](../questions.md) and [coverage report](./coverage.md).

Final verification: all 56 QA/WASM/HiGHS tests pass after the test correction; Rust workspace tests and WASM build pass. Editor diagnostics and diff whitespace checks pass. Search found no remaining obsolete Great Books prefix references among tracked project text. No new visual browser verification was performed.
