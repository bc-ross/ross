# Music, Dance, Exercise Science and Theatre course review

Catalog: 2026-27. Operative data is edited directly in [course records](../../catalog/2026-27/courses.json). This is course-rule review, not certification of complete program curricula.

## Scope and source checks

80 previously pending undergraduate records were reviewed, including four subsequent owner clarifications. Three older automatic permission-grouping interpretations were withdrawn and then resolved by the owner. The undergraduate needs-review queue is now 190; 32 graduate evidence records remain outside scope. The 23 gened-bearing descriptions across these prefixes were checked for additional category-specific completion conditions, with category memberships unchanged. Enrollment restrictions remain separate, including unresolved eligibility on EXSC-4457.

Sources: [Dance](https://coursecatalog.benedictine.edu/course-descriptions/danc/), [Exercise Science](https://coursecatalog.benedictine.edu/course-descriptions/exsc/), [Music](https://coursecatalog.benedictine.edu/course-descriptions/musc/), [Theatre](https://coursecatalog.benedictine.edu/course-descriptions/thtr/). The live Dance page and indexed official content were checked against saved descriptions. Direct Exercise Science opening encountered JavaScript verification and Music opening returned 403. No bulk source refresh or overwrite of owner edits was performed.

## Owner-confirmed rules

- All 28 audition-bearing Chamber Singers, Harmonia Florentes, Jazz Band and Opera Workshop records use permission handling: assumed for planning, flagged with audition/instructor action, excluded when the permission toggle is off. No invented audition result or gender input.
- EXSC-3366/3380: (BIOL-2242 AND BIOL-2243) OR EXSC-2240, all prior-only.
- MUSC-1011/2010 concurrent-study recommendations stay in [Music Markdown notes](../programs/music.md#concurrent-study-recommendations-documentation-only), outside solver conditions. Explicit course prerequisites and grade notes remain.
- DANC-2020: DANC-1010 AND (DANC-2055 OR instructor permission).
- CHEM-3150: CHEM-1210 AND MATH-1350 AND (PHYS-2110 OR instructor permission).
- THTR-2210: THTR-1150 AND (THTR-2800 OR instructor permission). Owner also directs the literal prerequisite-code correction throughout catalog evidence, rules, tests and notes.

For each of the last three, permission waives only the last listed course. An older parser had treated permission as waiving the whole list. Do not infer permission scope from punctuation alone; the original confusing clauses remain in internal review.

## Clear source rules and non-prerequisite text

- Ten Dance descriptions: attire, tap shoes and described skills are equipment/coursework, not academic entry restrictions. Retain each explicit DANC-1010 prerequisite. Do not invent Ballet I-before-II, Jazz I-before-II or Tap I-before-II rules from titles: the published prerequisites point to DANC-1010.
- EXSC Fitness/Wellness fulfillment statements are not enrollment prerequisites. EXSC-1115 remains Wellness; EXSC-1123 explicitly does not satisfy Fitness. Existing Core pools were preserved, not widened to all EXSC or DANC courses.
- EXSC-1128 requires intermediate swimming readiness as an explicit fact (`readiness:intermediate-swimming`), not a fabricated prerequisite swimming course. Missing readiness evidence remains a QA rule-coverage issue.
- EXSC-3303 requires at least 15 previously earned credits. EXSC-3360/3361 require junior standing. Nutritional needs across life stages are course subject matter.
- MUSC-1004: prior MUSC-1003 with C- or better AND MUSC-1011 prior/same term.
- MUSC-1011: prior MUSC-1010 AND MUSC-1020, minimum C- in both. MUSC-1021: prior MUSC-1020 minimum C-. MUSC-2010: prior MUSC-1011 minimum C-. MUSC-2011: prior MUSC-2010 minimum C-. MUSC-2020: prior MUSC-1021 minimum C-. Minimum grades remain student-verification notes.
- MUSC-1101 cultural recognition/writing describes coursework; AE/GP eligibility unchanged.
- MUSC-ATT1 through ATT6 describe program graduation and attendance obligations, not prerequisites between individual attendance records. No sequence or standing gate is invented. Keep program obligations distinct from entry conditions.
- MUSC-PIAPR retains prior MUSC-1004; proficiency testing is completion content and a Music graduation obligation, not an invented extra entry rule.
- THTR-1110/1120/2110/2120 describe the program's six-credit Production Arts obligation. This is not a six-credit prerequisite on every course or proof that only majors may enroll. Upper Production Arts lead-assignment conditions remain unresolved.
- THTR-3830: ENGL-1010 prior AND THTR-2800 prior/same term. The misspelled explicit prerequisite/corequisite label is interpreted using the owner-confirmed corequisite timing, without replacing its course code from older PDFs.

## Remaining active questions and boundaries

The previous questions in this batch are now resolved: EXSC-1111 uses an explicit varsity-participation toggle and provisional overload exemption (D15); DANC-3010 testing/observation prose is ignored; the ensemble pools and exact-same-term choral rule are confirmed; the Theatre reference is corrected literally to THTR-2800 throughout the project. No alias or fabricated course credit was introduced. See [Music notes](../programs/music.md) for the full title pools.

The QA connector now preserves independently enforceable mandatory AND clauses if another conjunct has missing evidence, and retains a coverage-gap report for the unresolved portion. OR branches are kept intact. This is a general correction, not a course-specific workaround.

EXSC degree/concentration eligibility and Teacher Education acceptance, Music Education restrictions, swimming proficiency, senior recital timing, and upper Production Arts assignments still require review. Secondary Education implementation remains explicitly deferred; this batch does not resume it.

## Validation

Actual WASM/HiGHS regressions cover audition flags/toggle, both Exercise Science anatomy alternatives with rejection of a lone Biology course, Music grade notes/corequisite timing and absent recommendation-only courses, and mandatory-versus-waivable prerequisites for the three owner clarifications. Final run status is recorded in the [handoff](../handoff-2026-11-28.md).
