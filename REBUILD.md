# ROSS rebuild: catalog research and data model

Working research document, started November 27, 2026. Target catalog: **2026–2027**, confirmed by the project owner. This document records requirements and design proposals; it does not implement a replacement scheduler.

This file is the entry point for the [rebuild research folder](./rebuild/). Implementation has now begun in the [root Rust workspace](./Cargo.toml); see the [project README](./README.md) for commands and current limitations. The research records below remain the policy/design reference.

| Document | Contents |
| --- | --- |
| [Browser QA workbench](./qa-web/README.md) | Incomplete browser WASM test interface; catalog expansion paused for QA/QC. Explicit limitations and reproducible test cases. |
| [Program normalization progress](./rebuild/programs/normalization-progress.md) | Current program-by-program enabled/pending/deferred matrix; source capture is separate from executable coverage |
| [Current implementation and conversation handoff](./rebuild/handoff-2026-11-28.md) | Reconciled November 28 checkpoint: confirmed rules, program coverage, open questions, tests, limitations, and next work |
| [Additional program batches](./rebuild/programs/additional-minors.md) | Twenty declarative program profiles, reviewed pools, exclusions, and remaining questions |
| [Program source records](./rebuild/programs/source-records.md) | Markdown transcriptions of all 126 saved program pages, explicitly separated from enabled rules |
| [English literature proposal](./rebuild/programs/english-literature-proposal.md) | Proposed 32-course literature pool awaiting owner approval |
| [Confirmed decisions and scope](./rebuild/decisions.md) | Owner-confirmed academic/planning rules, scope, latest corrections |
| [Questions and explicit deferrals](./rebuild/questions.md) | Single authoritative deferred-question section, active questions, resolved-question history |
| [General education](./rebuild/general-education.md) | Full/reduced pathways, overlap rules, category eligibility inventories |
| [Degree rules and course load](./rebuild/degree-and-course-load.md) | Degree requirements, overload accounting, exemption research |
| [Data model](./rebuild/data-model.md) | Proposed entities, requirement expressions, allocation/evidence model |
| [Architecture and optimizer research](./rebuild/architecture-research.md) | Concrete model/audit proposal, solver shortlist, WASM deployment, evaluation sequence |
| [Concrete build proposal](./rebuild/build-plan.md) | Recommended stack to evaluate, module boundaries, joint formulation, first working slice and gates |
| [Executable catalog coverage](./catalog/README.md) | Saved course/program evidence, implemented rule slices, remaining review work |
| [Worked schema and audit examples](./rebuild/schema-examples.md) | Declarative requirement sketch, allocation witnesses, validation, solver boundary |
| [AP and equivalency integration — deferred](./rebuild/ap-and-equivalency.md) | Preserved AP and Transferology/TES extension research; D6 |
| [Existing architecture](./rebuild/existing-architecture.md) | Current implementation and gaps |
| [Program overview](./rebuild/programs/overview.md) | Major/minor research summaries and links to detailed profiles |
| [History](./rebuild/programs/history.md) | Exact History BA pools |
| [English](./rebuild/programs/english.md) | Exact English BA requirements and pools |
| [Mathematics and Computer Science](./rebuild/programs/mathematics-computer-science.md) | Detailed Math minor, CS BS, and CS minor profiles |
| [Business](./rebuild/programs/business.md) | Detailed Marketing minor pools |
| [Music](./rebuild/programs/music.md) | Applied music numbering, verified prerequisite example, credit policies, unresolved registration details |
| [Chemistry and Biochemistry](./rebuild/programs/chemistry-biochemistry.md) | Four BA/BS curricula, advanced elective pools, lab/research conditions |
| [Program source inventory](./rebuild/programs/sources.md) | Discovered source links and coverage notes |
| [Course research](./rebuild/courses.md) | Gened cross-check, prerequisite examples, catalog conflicts |
| [Research overload exemptions](./rebuild/science-research.md) | Confirmed Psychology, Mathematics, and science research exemptions, codes, credits, and conditions |
| [Incoming credit and transfer](./rebuild/transfer.md) | Accepted-equivalency boundary, transfer-policy research, credit precision |
| [Coverage and sources](./rebuild/coverage.md) | Discovery counts, source references, subject inventory, completion criteria |
| [Conversation context](./rebuild/conversation-context.md) | Superseded discussion, authorization, confidence boundaries, remembered follow-ups |

Confirmed rules have their authoritative home in the decisions document. Research examples may restate them for context and link back. Original unresolved/status wording is preserved as history where later confirmations supersede it; it must not override the latest decisions.

Explicit deferrals are D1 residency, D2 distinction programs, D3 Summer, D4 follow-up on provisionally eligible internship/review/research electives, D5 CLEP/other non-AP exam-equivalency expansion, D6 AP-conversion/Transferology, D7 ASTR eligibility for the Physics minor, and D8 Art minor sharing interpretation. See the authoritative [deferred-question register](./rebuild/questions.md). D4 provisional eligibility and D7's owner-confirmed provisional PHYS-only scope remain usable. Graduate programs are excluded. Other unanswered questions are not automatically deferred.
