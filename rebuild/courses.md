# Course research and gened cross-check

## Chemistry research follow-up

See [detailed Chemistry/Biochemistry profiles](./programs/chemistry-biochemistry.md). Verified course prose introduces stronger constraints than generic prior-completion predicates: CHEM-4811 requires its prerequisite in the immediately preceding semester, CHEM-2801 restricts standing to freshman/sophomore, and CHEM-3501 has a major-dependent lab condition. CHEM-3511's prerequisite identities were missing from the displayed catalog field; the owner confirmed CHEM-3500 AND CHEM-3501, with the published C-or-better notes retained.

## Overload-exemption mapping candidates

The broad exception list is in [degree and course load research](./degree-and-course-load.md). These source description matches help identify candidate codes; research-category scope is awaiting owner confirmation and must not be inferred from a title alone.

| Published category | Source-described candidates | Status |
| --- | --- | --- |
| Cray Entrepreneurship Lab | ENTR-1241, ENTR-2241, ENTR-3241, ENTR-4241; all 1 credit | Exact course titles match the named exception category; record source-linked mapping for review. [Entrepreneurship descriptions](https://coursecatalog.benedictine.edu/course-descriptions/entr/) |
| Psychology, Mathematics, and science research | CHEM-2801, CHEM-2811, CHEM-4801/4802/4803, CHEM-4811/4812/4813; BIOL-4486; PHYS-4910; MATH-4930; PSYC-3500; PSYC-4990 | **Owner confirmed all are overload-exempt.** See the [research inventory](./science-research.md) for titles, credits, and source links. |

[Rebuild index](../REBUILD.md) · [Confirmed decisions](./decisions.md) · [Questions and explicit deferrals](./questions.md)

This records catalog observations and cross-check results. Open discrepancies are not repaired by inference.

## Research follow-up: gened reconciliation and course-rule cases

### Category lists versus structured course attributes

Compared all 13 category pages with structured `General Education Categories` fields across all 61 indexed subject pages (1,648 description blocks). All 531 listed course/category memberships match; the reverse comparison also found no structured attribute memberships missing from category lists. The comparison treats the category-page label “Person and Community in the Contemporary World” and course-attribute label “Person & Community” as the same documented PC category.

This is a cross-check of structured fields, not verification that every narrative rule is correct. It does not cover Core substitutions, fitness approval, program-specific applicability, credit totals, or lab completion conditions. The source lists in Appendix B now have this structured cross-check; course prose and prerequisite normalization remain unfinished.

### Concrete cases the model must preserve

| Source | Verified observation | Modeling consequence / unresolved part |
| --- | --- | --- |
| [English](https://coursecatalog.benedictine.edu/course-descriptions/engl/) | ENGL-1550 has AE, HI, GP, WP, WC eligibility. ENGL-1000 explicitly prohibits earning credit for both it and ENGL-1010. | Eligibility versus actual allocation; explicit credit-exclusion relationship, distinct from a requirement choice. |
| [Accounting](https://coursecatalog.benedictine.edu/course-descriptions/acct/) | ACCT-3270 requires ACCT-2090 with C or better OR instructor permission. | Grade threshold belongs inside one alternative. If the grade branch is satisfied, no permission dependency is needed; otherwise owner-authorized permissive planning may assume permission with an outstanding-action flag. |
| [Athletic Health Care](https://coursecatalog.benedictine.edu/course-descriptions/athc/) | ATHC-3364 requires EXSC-2263 OR both BIOL-2242 and BIOL-2243. | Preserve `AnyOf(course, AllOf(course, course))`; flattening the list would change eligibility. |
| [Computer Science](https://coursecatalog.benedictine.edu/course-descriptions/csci/) | CSCI-1140 requires readiness for Pre-calculus or higher. | Readiness/proficiency predicate; do not invent a required completed MATH course. |
| [Mathematics](https://coursecatalog.benedictine.edu/course-descriptions/math/) | MATH-1300 allows C-or-better PreCalculus, an equivalent, or placement-exam evidence. | Preserve equivalency/proficiency alternatives and exact approval semantics during transcription. |
| [Biology](https://coursecatalog.benedictine.edu/course-descriptions/biol/) | BIOL-1121 is 4 credits with an integrated weekly lab. | Integrated lab fact, not a synthetic extra lab enrollment or extra credit award. |
| [Physics](https://coursecatalog.benedictine.edu/course-descriptions/phys/) | PHYS-2101 has NW and WC tags but says PHYS-2000 or PHYS-2100 must also be successfully completed for gened fulfillment. PHYS-2000 separately names PHYS-2001. | Course-level gened conditions must accompany tags. Lab identity/timing and the reduced-pathway interaction need clarification. |

107 indexed description blocks display `NULL credits`, including comprehensive exams, participation markers, and some field experiences. Several program tables explicitly give zero credits to corresponding records, but that is not authority to convert every NULL to zero. Preserve raw value, resolved value where independently sourced, and unresolved status elsewhere. Graduate entries and deferred distinction courses are included in this discovery count; no blanket rule has been inferred.

### Rechecked program ambiguities

- [Chemical Engineering](https://coursecatalog.benedictine.edu/courses-instruction/engineering/chemical-engineering-bs/#requirementstext): requirements table lists a 3-credit advanced chemistry elective; it does not show a required CENG elective quantity despite defining a CENG elective pool elsewhere. Still unresolved.
- [Civil Engineering](https://coursecatalog.benedictine.edu/courses-instruction/engineering/civil-engineering-bs/#requirementstext): the table repeats a basic-science placeholder and later option list; it prints `ENG-3000+` and `EENG-2060/3060`. Preserve the original notation pending clarification.
- [Criminology](https://coursecatalog.benedictine.edu/courses-instruction/sociology-criminology/criminology-ba/#requirementstext): the table separately shows 15 allied/skills credits and a 15-credit Option 1/2 row. Asked whether these are separate requirements or two descriptions of the same requirement; do not add or merge them yet.
