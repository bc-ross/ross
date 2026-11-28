# Sources, coverage, and completion criteria

[Rebuild index](../REBUILD.md) · [Confirmed decisions](./decisions.md) · [Questions and explicit deferrals](./questions.md)

Discovery counts include some graduate entries; graduate programs are excluded. Historical references to “appendices” now point to [program sources](./programs/sources.md), [gened eligibility](./general-education.md), and the subject inventory below. The later gened comparison is recorded in [course research](./courses.md).

## Sources and research status

Primary sources:

- [Catalog home](https://coursecatalog.benedictine.edu/)
- [Undergraduate program directory](https://coursecatalog.benedictine.edu/courses-instruction/)
- [General education, including expandable Transfer Students section](https://coursecatalog.benedictine.edu/general-education/)
- [Natural World details](https://coursecatalog.benedictine.edu/general-education/understanding-natural-world/)
- [Academic regulations and degree requirements](https://coursecatalog.benedictine.edu/academic-regulations-procedures/)
- [Course descriptions and attribute legend](https://coursecatalog.benedictine.edu/course-descriptions/)
- [Non-major directory — requirements deferred](https://coursecatalog.benedictine.edu/courses-instruction/non-majors/)

The initial directory pass retrieved 125 distinct undergraduate/non-major linked pages, including nine non-major/distinction pages before their deferral. This is a discovery count, not a count of active majors. It includes combined majors, specializations, teach-out programs, minors, and General Studies. Liberal Studies was found separately through academic regulations, demonstrating that the directory alone is insufficient.

The course-description index exposed 61 subject pages containing 1,648 course-description blocks. These are **discovery counts**, including graduate entries and many music variants, not a certified undergraduate course total. The source pages have been inspected for structural cases; each prerequisite has **not** yet been manually normalized and verified. SALE courses occur in program requirements but the index lacks a SALE entry and `/course-descriptions/sale/` returns 404. Do not manufacture missing descriptions or prerequisites.

The appendices record the discovered program links, gened eligibility lists, and subject coverage. Program-specific summaries below are research notes, not a completed executable catalog. Exact required-course lists, all elective pools, department policies, and unresolved footnotes still need a verified structured transcription before claiming complete coverage.

## Completion criteria before optimizer work

- Reconcile program directory, academic regulations, department pages, and embedded specializations; enumerate every active and teach-out major/minor without conflating credentials.
- Transcribe required courses and exact elective pools, bundles, credit/count minima, exclusions, grade/residency policies, and approval conditions for every in-scope program.
- Normalize and review every in-scope course's prerequisites/corequisites and attributes, with unresolved references tracked explicitly.
- Reconcile gened category lists against course-description attributes. Conflicts must be raised, not unioned or discarded automatically.
- Implement a source-backed audit that returns actual allocations and distinguishes unmet from unresolved conditions before introducing optimization.
- Verify full/reduced pathways, 59/60-credit boundary, transfer status, excluded credit sources, owner corrections, completed courses, and degree credit totals.
- Verify representative bundle alternatives, nested prerequisites, same-major elective exclusivity and required-course exclusion, cross-major required/elective reuse, prohibited same-subject credential combinations, gened overlap, pathway-specific lab/language rules, repeat participation, and student-selected horizons.
- Only then compare optimizer candidates against correctness, infeasibility explanations, performance, and browser/WASM constraints. No solver replacement or benchmark work is authorized by this document alone.

## Appendix C: course-description discovery coverage

Fetched all 61 subject pages exposed by the course-description index. Counts below are source description blocks, including graduate and variant entries; they are not manually verified course definitions. Total: 1,648 blocks. Missing SALE descriptions remain an open coverage issue.

| Subject page | Description blocks |
| --- | ---: |
| [ACCT](https://coursecatalog.benedictine.edu/course-descriptions/acct/) | 17 |
| [ARCH](https://coursecatalog.benedictine.edu/course-descriptions/arch/) | 21 |
| [ART](https://coursecatalog.benedictine.edu/course-descriptions/art/) | 50 |
| [ASTR](https://coursecatalog.benedictine.edu/course-descriptions/astr/) | 7 |
| [ATHC](https://coursecatalog.benedictine.edu/course-descriptions/athc/) | 14 |
| [BIOC](https://coursecatalog.benedictine.edu/course-descriptions/bioc/) | 1 |
| [BIOL](https://coursecatalog.benedictine.edu/course-descriptions/biol/) | 29 |
| [BUSI](https://coursecatalog.benedictine.edu/course-descriptions/busi/) | 27 |
| [CENG](https://coursecatalog.benedictine.edu/course-descriptions/ceng/) | 18 |
| [CHEM](https://coursecatalog.benedictine.edu/course-descriptions/chem/) | 47 |
| [CIVL](https://coursecatalog.benedictine.edu/course-descriptions/civl/) | 21 |
| [CLSC](https://coursecatalog.benedictine.edu/course-descriptions/clsc/) | 2 |
| [CLST](https://coursecatalog.benedictine.edu/course-descriptions/clst/) | 16 |
| [CRIM](https://coursecatalog.benedictine.edu/course-descriptions/crim/) | 16 |
| [CSCI](https://coursecatalog.benedictine.edu/course-descriptions/csci/) | 20 |
| [DANC](https://coursecatalog.benedictine.edu/course-descriptions/danc/) | 14 |
| [ECON](https://coursecatalog.benedictine.edu/course-descriptions/econ/) | 22 |
| [EDUC](https://coursecatalog.benedictine.edu/course-descriptions/educ/) | 112 |
| [EENG](https://coursecatalog.benedictine.edu/course-descriptions/eeng/) | 27 |
| [ENGL](https://coursecatalog.benedictine.edu/course-descriptions/engl/) | 45 |
| [ENGR](https://coursecatalog.benedictine.edu/course-descriptions/engr/) | 23 |
| [ENTR](https://coursecatalog.benedictine.edu/course-descriptions/entr/) | 10 |
| [ESLG](https://coursecatalog.benedictine.edu/course-descriptions/eslg/) | 11 |
| [EVCA](https://coursecatalog.benedictine.edu/course-descriptions/evca/) | 13 |
| [EXSC](https://coursecatalog.benedictine.edu/course-descriptions/exsc/) | 45 |
| [FIAR](https://coursecatalog.benedictine.edu/course-descriptions/fiar/) | 1 |
| [FINC](https://coursecatalog.benedictine.edu/course-descriptions/finc/) | 21 |
| [FORL](https://coursecatalog.benedictine.edu/course-descriptions/forl/) | 2 |
| [FREN](https://coursecatalog.benedictine.edu/course-descriptions/fren/) | 17 |
| [GNST](https://coursecatalog.benedictine.edu/course-descriptions/gnst/) | 24 |
| [GRBK](https://coursecatalog.benedictine.edu/course-descriptions/grbk/) | 7 |
| [GRDN](https://coursecatalog.benedictine.edu/course-descriptions/grdn/) | 20 |
| [GREK](https://coursecatalog.benedictine.edu/course-descriptions/grek/) | 12 |
| [HIST](https://coursecatalog.benedictine.edu/course-descriptions/hist/) | 40 |
| [HONR](https://coursecatalog.benedictine.edu/course-descriptions/honr/) | 18 |
| [INST](https://coursecatalog.benedictine.edu/course-descriptions/inst/) | 4 |
| [INTB](https://coursecatalog.benedictine.edu/course-descriptions/intb/) | 2 |
| [ITAL](https://coursecatalog.benedictine.edu/course-descriptions/ital/) | 3 |
| [JOUR](https://coursecatalog.benedictine.edu/course-descriptions/jour/) | 16 |
| [LATN](https://coursecatalog.benedictine.edu/course-descriptions/latn/) | 17 |
| [MATH](https://coursecatalog.benedictine.edu/course-descriptions/math/) | 26 |
| [MCOM](https://coursecatalog.benedictine.edu/course-descriptions/mcom/) | 42 |
| [MENG](https://coursecatalog.benedictine.edu/course-descriptions/meng/) | 19 |
| [MGMT](https://coursecatalog.benedictine.edu/course-descriptions/mgmt/) | 24 |
| [MILS](https://coursecatalog.benedictine.edu/course-descriptions/mils/) | 32 |
| [MKTG](https://coursecatalog.benedictine.edu/course-descriptions/mktg/) | 17 |
| [MUSC](https://coursecatalog.benedictine.edu/course-descriptions/musc/) | 346 |
| [NASC](https://coursecatalog.benedictine.edu/course-descriptions/nasc/) | 6 |
| [NURS](https://coursecatalog.benedictine.edu/course-descriptions/nurs/) | 34 |
| [PHIL](https://coursecatalog.benedictine.edu/course-descriptions/phil/) | 33 |
| [PHYS](https://coursecatalog.benedictine.edu/course-descriptions/phys/) | 33 |
| [POLS](https://coursecatalog.benedictine.edu/course-descriptions/pols/) | 32 |
| [PSYC](https://coursecatalog.benedictine.edu/course-descriptions/psyc/) | 35 |
| [SOCI](https://coursecatalog.benedictine.edu/course-descriptions/soci/) | 19 |
| [SOSC](https://coursecatalog.benedictine.edu/course-descriptions/sosc/) | 2 |
| [SPAN](https://coursecatalog.benedictine.edu/course-descriptions/span/) | 27 |
| [SPCH](https://coursecatalog.benedictine.edu/course-descriptions/spch/) | 1 |
| [SPDI](https://coursecatalog.benedictine.edu/course-descriptions/spdi/) | 5 |
| [STRC](https://coursecatalog.benedictine.edu/course-descriptions/strc/) | 8 |
| [THEO](https://coursecatalog.benedictine.edu/course-descriptions/theo/) | 42 |
| [THTR](https://coursecatalog.benedictine.edu/course-descriptions/thtr/) | 33 |
