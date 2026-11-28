# ROSS rebuild: catalog research and data model

Working research index, started November 27, 2026. Target catalog: **2026–2027**, confirmed by the project owner. It records requirements, decisions and corrections; implementation status is reconciled in the [current review](./rebuild/review-2026-11-28.md).

This file is the entry point for the [rebuild research folder](./rebuild/). Implementation has now begun in the [root Rust workspace](./Cargo.toml); see the [project README](./README.md) for commands and current limitations. The research records below remain the policy/design reference.

| Document | Contents |
| --- | --- |
| [Consolidated review — November 28](./rebuild/review-2026-11-28.md) | Current implementation, catalog counts, confirmed semantics, verification, structural gaps and next work; supersedes stale implementation summaries |
| [Course rule coverage](./rebuild/courses/coverage.md) | Every normalized course, course-owned gened memberships, prerequisite evidence and unresolved review queue |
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
# Catalog editing policy and owner corrections

Edit the authoritative [catalog course records](./catalog/2026-27/courses.json) directly. Document owner corrections here; do not create scripts that replay academic-policy edits. Reports and reverse indexes may be generated from the catalog, but must not become alternative policy authorities. Preserved source wording can differ from the operative rule when the owner corrects it.

Corrections confirmed November 28, 2026:

- BIOL-3312: prior CHEM-1210, BIOL-1121 and BIOL-1122. Minimum C applies only to BIOL-1121 and BIOL-1122.
- BIOL-3345: replace the published BIOL-2212 prerequisite with BIOL-1121. Prior BIOL-1121, BIOL-1122 and CHEM-1210 are required; minimum C applies only to CHEM-1210.
- ARCH-3100 and ARCH-3101: delete entirely as retired relics. ARCH-3100 was removed from the catalog and saved extraction; ARCH-3101 was already absent. No active requirement references were found.
- Keep confusing source wording flagged for later [internal review](./rebuild/courses/internal-review.md), including owner-resolved cases. Other unresolved clauses remain in the [coverage register](./rebuild/courses/coverage.md). Neither register authorizes guessed interpretations.

The one-off owner-correction replay script has been removed. These changes already live in the catalog itself.

### Continued course review and owner clarifications

- QA wiring fix: Greek/Latin duplicate-credit exclusions were registered by both course records and the legacy gened builder when both paths were enabled. The gened fallback now checks for an existing unordered pair before adding it, preserving the academic exclusion exactly once. Regression coverage uses the full candidate universe with both paths enabled.

- Owner-defined language placement: French, Spanish, Greek, Latin and Italian each have zero-credit 1000P and 1020P records corresponding to their 1000/1020 courses. These are already-earned incoming placement only, not future courses; students explicitly report them. They satisfy prerequisites in place of the corresponding course and fulfill the matching Core language level. 1000P plus regular 1020 completes the full sequence. No earned credits or future exam successes are invented; future placement-exam automation/toggle is a later extension.
- Native-language input: collect multiple native languages at the beginning of QA input, including an other-language text option. Preserve selections through import/export. Explicit French/Spanish native-speaker enrollment prohibitions are connected; accepted history is not retroactively rejected. Native English status is available for later ESL fulfillment wiring, but no automatic ESL waiver or international-student status is invented.
- Current inventory adds 10 owner-defined placement records to the 1,551 undergraduate catalog descriptions (1,561 undergraduate records, plus 95 graduate evidence records). These synthetic incoming records are distinct from catalog course offerings and have no Foundation/Skills tags.

- Language review: published GREK/LATN 1000-versus-1010 and 1020-versus-1030 credit exclusions now live on their course records and apply to accepted history as well as planned courses through the QA course-rule path. They are not extra enrollment prerequisites. FORL-4457's field experiences describe coursework, not prior qualifications.
- Language questions pending: how approved placement eligibility should be supplied without invented credits; how native-speaker status should be supplied/enforced; whether ESL Director consent follows the standard permission assumption. Native-speaker restrictions and exam-waiver wording remain source evidence, not silently discarded or assumed satisfied. AP/CLEP conversion remains deferred.

- MENG-3180: ENGR-1520 is a prior-only prerequisite, owner confirmed; retain the existing ENGR-1500 prerequisite, ENGR-3500 corequisite and major/permission condition.
- ENGL-4140/4200: junior/senior-level wording is descriptive. Do not impose standing restrictions; explicit one-from course prerequisites remain.
- Philosophy mixed grouping: PHIL-2010 AND (PHIL-2100 OR PHIL-2310) wherever that confirmed clause appears. PHIL-3820 instead requires PHIL-2100 OR PHIL-2310; the PHIL-2310 branch recursively requires PHIL-2010. The owner corrected the incidental PHIL-3810 mention to PHIL-3820; PHIL-3810 stays unchanged.
- Prerequisite alternatives are expanded recursively and solved jointly with course choices, term placements and requirement sharing. They are not chosen greedily. A proven minimum applies only to the connected model and completed optimal solve; unresolved coverage and time-limit caveats still apply.

- Philosophy/Theology continuation: PHIL-3670 requires THEO-1100 AND (PHIL-2100 OR PHIL-2310); PHIL-3690/THEO-3680/THEO-3690 retain their explicit course sequence and corequisites. PHIL-4950/4951 are Philosophy-major-only; PHIL-4900 is junior/senior-only without restricting enrollment to professional majors. No unsupported repeat sequence is added.
- THEO-3660 requires THEO-1100. THEO-3950 retains its explicit Biology/Theology major or Biology/Theology/Environmental Studies minor restriction. THEO-4500 permits Theology majors or other students with instructor approval. THEO-4950 requires a Theology major and senior standing.
- EVCA-2500/2525's both-course condition governs national CGS certification, not an inferred enrollment prerequisite or gened fulfillment. Certification evidence remains in the source notes.

- Owner confirms the Engineering major group is Chemical, Civil, Electrical and Mechanical Engineering. ENGR-2310 = ENGR-2300 AND (ENGR-2000 OR CIVL-2000); ENGR-3600 = (ENGR-3300 OR CENG-3300) AND (ENGR-3250 OR CENG-3250). Explicit narrower course-specific major restrictions remain in effect.
- ENGR-1001 accepts prior MATH-1020 OR any MATH course numbered strictly above MATH-1120. MATH-1120 itself does not qualify through that alternative. No placement-only route is inferred. A regression check compares the authored prerequisite pool with all matching catalog records when new Math courses are added.

- Engineering/English continuation: EENG-3130 requires an Electrical/Mechanical major; EENG-4810 requires minimum C in both listed prerequisites; ENGR-1200 requires (prior MATH-1250 with minimum B OR placement into MATH-1300) AND prior/concurrent MATH-1300. ENGR-2320 permits Mechanical/Civil/Architecture majors; CIVL-2000/2310 require Civil majors. ENGR-3300 and CIVL-3310 preserve their explicit either/or alternatives.
- MENG-4870's spaced “MENG 3220” reference is normalized to MENG-3220. MENG-3180 permits non-Mechanical students through instructor approval pending room, while its unlabeled ENGR-1520 reference remains unresolved. STRC-3340 requires the Strength & Conditioning major and both named prior courses. STRC-3330 explicitly does not fulfill Fitness; that is not an enrollment restriction.
- English “one from” lists require one prior listed option, not all six. ENGL-4500 separately requires THEO-1100 and one of its four named English options. Loomings courses retain instructor permission without an invented sequence. ENGL-3250/3270 require sophomore standing. ENGL-1000/1010 are credit-exclusive; ENGL-1000's normal ACT audience is not a hard cutoff.
- ENGL-4140/4200's descriptive “junior/senior level” wording remains an open standing question. ENGL-1010's Honors substitution and ENGL-4457's Secondary Education scope remain under the existing deferrals. JOUR-4990 requires chair approval and separately a pre-approved contract; variable credits still need QA-boundary support.

- BIOL-2242/2243: retain the allied-health career-interest wording as an internal review register (IRR) note only. Owner directs no solver restriction or student-facing message for now; do not reinterpret the text as a declared-major requirement.
- FINC-4920: Finance/Accounting major status AND junior-or-higher standing are mandatory, in addition to prior FINC-3100 and FINC-4100. Finance includes its Banking specialization.

- Criminology correction: CRIM-3225/3400/4200 had suggested prerequisites incorrectly extracted as mandatory. They now require only their explicitly stated sophomore-or-higher standing; suggestions remain advisory notes. CRIM-3220's suggested CRIM-3100 is likewise advisory, and CRIM-3250 retains only mandatory sophomore standing. CRIM-3000's criminal-liability prose is subject matter, with prior CRIM-1000 still required.
- Chemistry/Engineering source review adds declared Chemical Engineering major eligibility for CENG-2010/3300, CENG-3050's minimum C- prerequisite, research instructor permissions, CHEM-4811/4812/4813's exact immediately-previous-semester CHEM-4801/4802/4803 dependencies, and Biochemistry-only CHEM-4451 corequisite for CHEM-4450. Earlier colloquium descriptions do not inherit CHEM-4903's geneds.
- Chemistry/Engineering owner confirmations: CHEM-1210 requires prior CHEM-1200 AND CHEM-1201, minimum C in both; CHEM-3510 requires CHEM-3511 prior/concurrently for Chemistry/Biochemistry majors only; CENG-4850 requires (CSCI-2300 OR ENGR-2000) AND CENG-3050 AND CENG-4210; CENG-4870 requires (CSCI-2300 OR ENGR-2000) AND CHEM-3800 AND ENGR-3250. Confusing source clauses remain marked for internal wording review.

- MGMT-3660 and MGMT-4660: owner confirms MGMT-2250 AND (BUSI-2650 OR MATH-1220).
- BUSI-4850's School of Business major group is Accounting BA, Finance BA (including Banking specialization), International Business BA, Management BA and Marketing BA. Economics is excluded from this group.
- School of Business faculty recommendations follow instructor-permission handling: assume for planning, flag the action, allow the permission toggle to remove reliance on it. Existing junior/senior standing clauses remain additional requirements.
- Additional reviewed Business/Economics rules: BUSI-1650 freshman/sophomore-only and credit exclusion with MATH-1040; ECON-3090 junior and ECON-3140 senior standing; ECON-4000/4030 Economics major/minor plus instructor permission; ECON-4130 ECON-3100 AND (BUSI-2650 OR MATH-2110) AND senior standing; ECON-4990 junior/senior with a 3.00 Economics-department average verification note; FINC-4991–4994 Finance major, junior/senior, application/instructor permission, without an invented sequence; MGMT-3550 junior standing OR faculty approval; MGMT-4890 explicit immersion evidence.
- Biology courses with ambiguous trailing grade minima now enforce their clear listed course prerequisites while retaining unresolved grade scope. Do not generalize BIOL-3312/3345 answers to them. BIOL-4457's single BIOL-1122 prerequisite has minimum C; BIOL-4486 requires CHEM-1210 and instructor consent.

- GPA requirements are verification flags like prerequisite minimum grades. Do not collect GPA or claim it was checked. ART-4780/4790 retain their 2.0 GPA note and department-chair approval condition.
- ART-3090's Art and Design Department major restriction means exactly Art BA, Art Education BA, Graphic Design BA, or Art BA with Art Therapy specialization. Prior ART-1000, junior-or-higher standing and department-chair approval also apply.
- CHEM-4903 fulfills OC/VC through course completion. Its presentation is inherent in passing; no separate evidence, task or flag. The four-semester colloquium requirement belongs to the program, not this course's enrollment condition.
- Source-reviewed additions: ARCH-1410's parenthesized prior/concurrent alternative; ARCH-3113's Physics alternative and ARCH-2300 corequisite; the ART-2200 → ART-3201 → ART-3202 → ART-4200 Sculpture sequence; Art Therapy-only eligibility for ART-4461/4462; sophomore standing for CRIM-3100/3300; Economics major/minor eligibility plus instructor permission for ECON-4010; current CPR certificate evidence for ATHC-4412/4413. No replacement certificate or permission waiver is inferred.
- Reviewed false-positive prose in ARCH-3310/3411/3412, ASTR-3000 and CENG-4600 describes coursework, building codes or subject matter rather than additional entry restrictions. Source text is retained.
- Gened-bearing Architecture/Art descriptions were checked for extra completion conditions, without changing category memberships. Enrollment restrictions remain separate. Course-specific review is still incomplete catalog-wide.

## QA solver timeout correction (2026-11-28)

The reported `Missing value: x_0_0` was reproduced with Mathematics minor,
Chemistry BA, Biochemistry BA, full geneds and course rules. HiGHS reached its
20-second solve limit with no incumbent: column definitions existed but `Primal`
values were absent and the objective was non-finite. This is unknown feasibility,
not evidence that the requested plan is impossible.

The browser worker now requires finite objective/column values before independent
Rust auditing. A timeout without an incumbent reports that no audited feasible
schedule was found. If a later balancing stage has no incumbent, the preceding
audited schedule is retained with optimality explicitly unproven. Missing values
are never filled with zero. Schedule comparison metrics are computed from audited
placements rather than unused auxiliary objective values. Regression coverage is
in `qa-web/solve.test.mjs`; the QA test command includes worker orchestration tests.
