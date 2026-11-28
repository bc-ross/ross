# Existing architecture and rebuild limitations

[Rebuild index](../REBUILD.md) · [Confirmed decisions](./decisions.md) · [Questions and explicit deferrals](./questions.md)

These are observations about the existing implementation, not proposed academic policies. The owner later authorized flagged assumptions for offerings and permission; see [decisions](./decisions.md), rather than inheriting old fallback behavior.

## What the existing code does and misses

| Source | Observation relevant to rebuild |
| --- | --- |
| [Public stub](../ross-link/ross_link.pyi) | Incomplete/stale API shape; `get_courses` is actually a semester-keyed map, and runtime functionality exceeds the stub. |
| [Server](../ross_server.py) | FastAPI wraps schedule generation and exposes majors/replacements. Request does not express a chosen horizon, grades, credit provenance, or transfer cohort. |
| [Binding](../ross-link/src/lib.rs) | Converts strings into course codes, clones first catalog, returns loosely structured reason dictionaries. Replacement lookup lists eligible alternatives; it does not prove a replacement preserves the complete plan. |
| [Python helper](../ross-link/python/ross_link/__init__.py) | Collects summers but does not pass them into the core; non-term entries merge into incoming; semester keys are sorted as strings. |
| [Domain model](../ross-link/ross-core/src/schedule.rs) | Schedule owns an entire catalog. Programs mix mandatory courses with suggested semester layouts. No separate course attempt, grade-bearing transfer record, or requirement allocation entity. |
| [Catalog loader](../ross-link/ross-core/src/load_catalogs.rs) | Single built-in catalog labeled 2025. Not a verified source for 2026–2027. |
| [Program resources](../ross-link/ross-core/resources/programs/mod.rs) | 38 program resource files were found; program electives are empty in those files, while many comments describe unimplemented elective requirements. No complete minor catalog. |
| [Gened resources](../ross-link/ross-core/resources/general_education.rs) | Encodes categories and pools but omits Natural World's lab/two-prefix structure and has stale eligibility lists. Full and reduced pathways are not separate. |
| [Gened evaluator](../ross-link/ross-core/src/geneds.rs) | Chooses candidate subsets before evaluating overlap. Its purported Foundation backtracking does not explore all eligible subsets. Explanations record eligibility matches rather than the actual allocation. |
| [Prerequisite evaluator](../ross-link/ross-core/src/prereqs.rs) | Represents AND/OR, courses, grades, standing, program, instructor. Grade checks are explicitly unimplemented; instructor permission currently returns true. Preserve neither behavior as an academic rule. |
| [Prerequisite constraints](../ross-link/ross-core/src/model/prereqs.rs) | Solver and evaluator support differ. Nested OR handling does not preserve arbitrary logical alternatives; unsupported conditions may be logged instead of enforced. |
| [Solver context](../ross-link/ross-core/src/model/context.rs) | Expands prerequisite/elective candidate closure and builds a course-by-semester variable matrix. Unknown courses default to zero credits/no prerequisites. That fallback is unsuitable for authoritative audits. |
| [Course constraints](../ross-link/ross-core/src/model/courses.rs) | Incoming/forced courses are fixed; forced future courses bypass offering restrictions with a warning. Summer is excluded; discretionary/infrequent offerings are treated as available. These are implementation choices, not verified catalog rules. |
| [Two-stage solver](../ross-link/ross-core/src/model/two_stage_schedule.rs) | CP-SAT first minimizes future credits, then uses a weighted load/order objective. This is not a minimum-course-count objective, despite the stub's wording. Stage 1 accepts feasible as well as optimal status. |

Do not migrate current test outputs as proof of catalog correctness. Use them as examples, then audit against sourced requirements and owner-confirmed semantics.
