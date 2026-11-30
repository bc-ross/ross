# Manual audit: General Studies, History and language-related records

Read the complete saved descriptions for 100 remaining no-condition-cue records across FREN/GNST/GRBK/GREK/GRDN/HIST/HONR/INST/INTB/ITAL/JOUR/LATN. A separate full History read recovered the portion abbreviated in the first tool output; no record was reviewed solely from truncated text.

Seventy-two descriptions state no additional entry predicate and are now source-reviewed. Eight records with missed clauses or insufficient context were moved into review; owner subsequently resolved, deferred or removed all eight as documented below. Twenty bare, insufficient-description or explicitly deferred records remain no-cue evidence rather than certified unrestricted courses.

## Owner clarifications

- HIST-2000: History major OR History minor OR instructor permission. Sophomore/junior timing is urged, not mandatory. A qualifying declaration does not also need a permission flag.
- LATN-4590 and LATN-4600: prior LATN-1020 AND instructor permission. Permission does not waive Latin; Latin completion does not supply permission. Accepted LATN-1020P satisfies the course prerequisite under the existing placement rule. No additional standing or inferred sequence between the directed-readings courses.
- FREN-3500: use **one credit** for ROSS despite variable-credit prose. Owner subsequently deferred this course with Florence (D11); future enrollment is locked, accepted credit remains usable.

## Remaining questions and explicit deferrals

| Record | Finding | Treatment |
| --- | --- | --- |
| FREN-3500 | One credit; owner defers with Florence | D11 future-enrollment lock; accepted credit remains supported. |
| GNST-3000 | Explicitly Florence-only | D11 future-enrollment lock. |
| GNST-3200 | Explicit Summer study-abroad offering | D3 future-enrollment lock; no Summer planning implemented. |
| GNST-4795 | Owner resolves administrative wording | Instructor permission only; zero credits. No separate office approvals. |
| JOUR-3399 | Placeholder | Owner directs deletion; removed from authoritative catalog and saved extraction. No replacement invented. |
| HONR-4950 | Honors capstone/program integration | D2 deferred; sequence not inferred. |
| ITAL-1000/1020 | Florence introductory courses | D11 future-enrollment lock, including when geneds/course rules are disabled. Accepted credit supported. |
| ITAL-3000 | Florence-related description | D11 evidence retained; no additional location gate inferred from descriptive travel content. |

The generic course-owned `future_enrollment_deferred` marker removes future term availability independently of gened and prerequisite switches. It does not invalidate accepted history or implement Florence/Summer participation. Other offering/context limitations remain; this review does not certify catalog-wide availability enforcement. Deferred topics remain in the [single register](../questions.md).

## Gened distinctions and discrepancies

- GNST-1800 expressly owns OC. GNST-1801/1802/1803 do not inherit it merely because their descriptions are otherwise identical.
- GRBK-1550 expressly permits credit together with GRBK-1750. Do not extend GRBK-1500/1750's credit exclusion to this different pair.
- GRBK-2850 narrative says PC/PI/WP, while authoritative category/structured memberships are PI/WC/WP. Preserved those authoritative memberships and recorded the discrepancy in internal review; no PC award added or WC award removed.
- HIST-4000 is described as a senior seminar; no explicit senior-standing admission condition is stated. No cutoff inferred from the descriptor alone.
- GNST-3500 and INST-4090 repeatability depends on different topics. Owner's separate-enrollment-instance rule remains; current QA repeated-code support remains incomplete.

Gened memberships remain 530. No reverse-index membership was manually changed.

## Seventy-two source-reviewed records

GNST-1010/1100/1110/1111/1200/1650/1700/1800/1801/1802/1803/3333/3500/3600/3800/3801/3802/3803; GRBK-1550/1750/2750/2850; GRDN-1100/2120/3210/4100; HIST-1100/1101/1300/1380/3100/3140/3141/3280/3300/3302/3360/3380/3381/3382/3383/3384/3385/3400/3520/3521/3522/3540/3541/3542/3543/3544/3660/3661/3680/3681/3682/3684/3685/3686/3687/3720/4000; INST-4090; JOUR-1980/2620/2980/3350/3980/4750/4980; LATN-2120.

Evidence is the full saved descriptions in [course records](../../catalog/2026-27/courses.json), each retaining its subject-page URL. Titles, course content, field activities and descriptive sequencing do not independently establish prerequisites or standing restrictions. Bare descriptions such as NULL or the literal text “a” remain insufficient evidence.

## Verification

The initial metadata-review pass passed all seven course-record Rust tests. The owner follow-up adds actual WASM/HiGHS regressions for History declaration/permission alternatives and the independent Latin prerequisite/permission requirements, including accepted placement. Final verification is recorded in the handoff checkpoint.

### Final owner follow-up and verification

FREN-3500 is one credit and deferred with Florence (D11), with future enrollment locked. GNST-3000 and introductory ITAL-1000/1020 are likewise future-locked under D11; GNST-3200 is future-locked under Summer deferral D3. Accepted credit remains usable. GNST-4795 requires instructor permission only and retains zero credits. JOUR-3399 is deleted from catalog and saved extraction at owner direction. No new approval authority, course replacement or Summer/Florence planning behavior was invented.

Current inventory: 1,658 records, including 1,563 undergraduate records (1,550 source descriptions plus 13 incoming placement awards) and 95 graduate evidence records. Saved extraction contains 1,646 courses. Undergraduate review queues: 34 needs-review, 336 no-condition-cue; gened memberships remain 530. Earlier checkpoint counts are historical.

Verification: WASM build, Rust workspace tests and all 69 QA tests pass (including actual Rust WASM/HiGHS regressions). The removed placeholder required updating both inventory assertions. No browser visual verification was performed.
