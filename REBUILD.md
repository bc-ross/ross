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

## Psychology / Political Science / Mass Communications course batch

See [the batch record](rebuild/courses/psychology-political-science-media.md). Thirty-one undergraduate records moved out of needs-review; 271 undergraduate records remain in that queue. All 33 gened-bearing course descriptions across these subjects were checked for additional completion conditions, with memberships unchanged. PSYC-4012 and PSYC-4820 use the owner-confirmed grouping. Yearbook practicum timing is deferred D14, not silently enforced. Recommendations and course activities are distinguished from actual enrollment rules.

PSYC-3152 owner clarification: PSYC-2010 AND (PSYC-3901 OR instructor permission). Permission waives PSYC-3901 only; prior PSYC-2010 is mandatory. Authored course record updated; ambiguous source wording retained for internal review.

## Music / Dance / Exercise Science / Theatre continuation

76 previously pending undergraduate records reviewed; three older automatically interpreted permission clauses were also corrected using explicit owner answers. Undergraduate needs-review is now 194. [Music recommendations](rebuild/programs/music.md#concurrent-study-recommendations-documentation-only) are documentation only. Auditions use flagged permission handling; EXSC-3366/3380 use the confirmed paired-Biology alternative. THTR-2800 has no source record and remains a question, not an invented course. Details and remaining questions are in [the batch notes](rebuild/courses/music-dance-exercise-theatre.md).

Latest owner follow-up supersedes the missing-Theatre-code note above: literal course-code correction applied throughout the project, using THTR-2800. EXSC-1111 now has a varsity-participation toggle and provisional overload exemption (D15). DANC-3010 description is ignored for planning. Conducting pools are confirmed; MUSC-4201 requires a same-term choir. Undergraduate needs-review is now 190. The generic QA connector also preserves known mandatory conjuncts when another condition remains unresolved.

## Language / Physics / Graphic Design continuation

52 more undergraduate source records reviewed; three advanced accepted-placement records added. Undergraduate needs-review is 138. See [batch notes](rebuild/courses/language-physics-graphic.md). GRDN-3900 now uses the owner-final spring-and-not-final-term rule, superseding no-seniors wording. The QA first-semester selector supplies derived calendar facts. All 43 QA tests, Rust workspace tests, WASM build and Clippy pass.

### Accepted placement award progression (owner confirmed)

QA selecting an accepted higher P award automatically includes lower catalog-declared P awards in that language: 1020P includes 1000P, and 2010P includes both. These remain zero-credit accepted placement records, never future enrollments. Ordinary courses do not imply P awards. Lower awards supply Core fulfillment. This applies to the placement picker, candidate JSON and imported QA cases; normalization is idempotent. Implementation: [placement helper](./qa-web/placement.mjs).

### Nursing, Honors course eligibility and Military Science

[Batch findings](./rebuild/courses/nursing-honors-military.md): 52 additional undergraduate records reviewed; remaining needs-review queue 86. Exact Nursing level lists were found in saved BSN evidence and connected with prior-only timing, existing clinical corequisites and minimum-grade verification notes. Honors curriculum remains deferred; explicit individual course eligibility is connected. Gened memberships remain 530.

### GNST and Theatre owner clarification

GNST-3110 requires junior standing AND instructor permission; permission does not waive standing. THTR-3110/3120/4110/4120 lead production assignment is internal stage-play administration: no solver condition or action flag. Preserve the separate six-hour Production Arts program obligation. Five pending records resolved; undergraduate needs-review queue now 81, reviewed-owner 144. This supersedes pending-question wording in earlier checkpoints.

### Education and further owner clarifications

[Thirty additional course records resolved](./rebuild/courses/education-and-owner-clarifications.md); undergraduate pending queue now 51. Includes explicit Teacher Education admission, same-term practicum clauses, existing zero-credit letter-suffixed field corequisites, Great Books code corrections, MENG-4830, Biology minimum-grade scope, Art/Music senior standing, and Markdown-only Nursing age information. Gened memberships unchanged.

### Manual no-cue audit and remaining eligibility

[Full findings](./rebuild/courses/manual-audit-first-subjects.md): 39 no-cue records manually reviewed, three missed clauses identified, BIOL-1107 exclusion confirmed and connected, five earlier eligibility rules connected, nine Biology grade scopes provisionally resolved. Current undergraduate queues: 39 needs-review, 471 remaining no-cue. Gened memberships unchanged.

### Manual audit: Classics through Finance

[Batch notes](./rebuild/courses/manual-audit-classics-through-finance.md): 48 further full-description reviews; CLSC-4440 prior Latin prerequisite connected; six missed/ambiguous records moved into review. Current undergraduate queues: 45 needs-review, 416 no-cue. No gened membership changes.

### Confirmed eligibility, internal administration and cross-listing

EXSC-3365 accepts all sixteen matching saved Education/Coaching/Health-PE major profiles OR full instructor permission waiver. ENTR-2241/3241/4241 are normal one-credit classes; advisor credit assignment is internal, without condition/action flag. CRIM-4780 provisionally requires instructor permission only; Business wording explicitly deferred as D16. ECON-3260 and THEO-3260 both require prior THEO-1100 and cannot both be taken/credited, including accepted history. Each further cross-listed pair must be confirmed with the owner; no automatic inference from prose.

[Full findings](./rebuild/courses/confirmed-crosslisting-and-education-eligibility.md). All 63 QA tests pass; six pending records resolved.

### Owner follow-up: Art and remaining Biology grade scope

- ART-3900: junior standing is NOT mandatory; junior-year language is descriptive.
- ART-4457: Art Education major status AND permission are mandatory; permission does not waive the major restriction.
- BIOL-3313: minimum C in all three prior prerequisites, BIOL-1121, CHEM-1210 and BIOL-1122.
- BIOL-3346: minimum C only in CHEM-1210; BIOL-3310 remains required.
- BIOL-4482: minimum C only in CHEM-2200; BIOL-3305 remains required.

These five answers are confirmed, distinct from the nine previously provisional Biology interpretations. Confusing source wording remains in internal review; no student grades are collected. Five pending records resolved: undergraduate needs-review is now 34; no-cue remains 416. WASM rebuild and both focused actual WASM/HiGHS regressions pass. The suite now contains 65 tests; the full 63-test run was the preceding batch and was not repeated for this targeted follow-up.

### General Studies, History and language-related manual review

Read 100 remaining no-cue descriptions: 72 source-reviewed, eight missed/context clauses exposed, twenty bare or deferred records retained as unverified. Owner confirms HIST-2000 History major/minor OR permission; LATN-4590/4600 prior LATN-1020 AND permission; FREN-3500 one credit, subsequently locked with Florence (D11). GRBK-1550/1750 may both earn credit; GNST-1800 OC is not inherited by its subsequent codes. GRBK-2850 inline/structured gened discrepancy retained without changing memberships.

[Detailed review](./rebuild/courses/manual-audit-general-studies-history-languages.md).

### Final owner follow-up and verification

FREN-3500 is one credit and deferred with Florence (D11), with future enrollment locked. GNST-3000 and introductory ITAL-1000/1020 are likewise future-locked under D11; GNST-3200 is future-locked under Summer deferral D3. Accepted credit remains usable. GNST-4795 requires instructor permission only and retains zero credits. JOUR-3399 is deleted from catalog and saved extraction at owner direction. No new approval authority, course replacement or Summer/Florence planning behavior was invented.

Current inventory: 1,658 records, including 1,563 undergraduate records (1,550 source descriptions plus 13 incoming placement awards) and 95 graduate evidence records. Saved extraction contains 1,646 courses. Undergraduate review queues: 34 needs-review, 336 no-condition-cue; gened memberships remain 530. Earlier checkpoint counts are historical.

Verification: WASM build, Rust workspace tests and all 69 QA tests pass (including actual Rust WASM/HiGHS regressions). The removed placeholder required updating both inventory assertions. No browser visual verification was performed.

### Remaining undergraduate source pass completed

Read the remaining 336 scan-only descriptions and 34 existing review records, and separately checked all remaining category-condition evidence. Undergraduate scan-only count is now zero. Every one of 327 gened-bearing undergraduate records has a separate condition-review disposition; 530 memberships remain unchanged pending five source discrepancies. New and owner-confirmed rules cover 40 ensemble permission variants, Hebrew/Organ prerequisites, Education major/admission/concurrency boundaries, an Athletic Health Care corequisite, ESL Director alternatives and Theatre administration. Blank Music lessons are intentional, owner confirmed. Twelve normalized Marketing references corrected under the existing MKTG-2100 decision.

Current undergraduate statuses: 693 source-reviewed, 472 explicit-clause reviewed, 227 owner-reviewed, 12 provisional, 46 existing-reviewed, 113 needs-review. The 113 now explicitly include 62 insufficient/administrative-only descriptions and 51 source questions, deferrals or implementation/reference gaps; they are no longer hidden in the scan-only queue. Fourteen distinct absent prerequisite codes affect nineteen records and await owner identification. Do not invent replacements. Graduate evidence is excluded.

All 75 QA tests, Rust workspace tests and the WASM build pass. [Full source-pass ledger, exact remaining issues and gened discrepancies](./rebuild/courses/remaining-source-pass.md). Earlier counts are historical.

### Missing prerequisite codes: owner chunk 1

Owner confirms the following normalized prerequisite corrections. Original source prose remains evidence; no alias courses or global equivalencies introduced.

| Course | Old reference | Correct prerequisite | Status |
| --- | --- | --- | --- |
| ECON-4130 | MATH-2110 | MATH-1220 | Confirmed |
| ECON-4140 | ECON-2110 | ECON-2100 | Confirmed |
| FINC-3300 | ECON-2900 | ECON-2090 | PROVISIONAL; revisit |
| MGMT-2550 | BUSI-1550 | MGMT-1550 | Confirmed |
| MGMT-4730 | BUSI-4500 | MGMT-4500 | Confirmed |
| ENGL-3260 | ENGL-1030 | HONR-1030 | Confirmed |

ECON-4130 retains ECON-3100 AND (BUSI-2650 OR MATH-1220) AND senior standing. ECON-4140 retains ECON-2090 AND ECON-2100. FINC-3300 retains FINC-3100 AND provisionally ECON-2090. ENGL-3260 retains ENGL-1010 OR HONR-1030. All are prior-only. FINC-3300 is an active provisional review item, not an explicitly deferred question.

Six missing-reference records resolved: thirteen records still reference eight distinct absent codes. Undergraduate needs-review now 107; owner-reviewed 232; provisional 13. Source-reviewed 693, explicit-clause reviewed 472, existing-reviewed 46 unchanged. Earlier ledger counts are historical.

Verification for chunk 1: WASM rebuild and all eight course-record tests pass. Full QA was not repeated for these six data corrections.

### Missing prerequisite codes: owner chunk 2

- ATHC-3361 and ATHC-3362: replace prior EXSC-2210 with prior EXSC-2211 (First Aid & Basic Life Support). All other prerequisites remain.
- EENG-4210: remove obsolete EENG-3090 corequisite entirely, no replacement. Only prior EENG-3210 remains. No EENG-3090 course record exists or is created.
- ENTR-4900: replace prior ENTR-4110 with prior ENTR-4100 (Social Entrepreneurship); retain ENTR-3100, ENTR-3110 and ENTR-3120.

These are owner-confirmed, not provisional. Original source wording remains evidence. Four missing-reference records resolved: nine records still reference five distinct absent codes. Undergraduate needs-review now 103; owner-reviewed 236; provisional 13 (including FINC-3300); source-reviewed 693, explicit-clause reviewed 472 and existing-reviewed 46 unchanged. Earlier ledger counts are historical.

### Missing prerequisites: chunk 3 and MILS correction

- LATN-3190 requires prior LATN-1020, replacing absent LATN-3000; owner confirmed.
- MGMT-4450 requires prior MGMT-4440, replacing MGMT-3450; owner confirmed. MGMT-4440 itself is absent from both course records and saved extraction. Its title, credits, offering and enrollment conditions still need evidence. No fabricated record or fallback substituted.
- Owner RETRACTS the proposed MILS-3480 to MILS-3440 replacement. MILS-4040 keeps prior MILS-3480 and its existing MILS-1000 prior-or-same corequisite.
- Added MILS-3480 Leading People II from owner screenshot: 3 credits, every Spring, University of Kansas location. Prior MILS-3440 mandatory. Appropriate leadership lab mandatory in the SAME semester; lab code is not identified, remains unresolved. No extra junior/senior standing inferred from descriptive audience wording.
- Thus the recursive chain is MILS-4040 -> prior MILS-3480 -> prior MILS-3440. Missing lab identity on the new course remains a coverage gap, not a waiver or an invented lab-code pool.

Evidence: owner-supplied screenshot codex-clipboard-a61cbbf5-ea58-4974-8fdb-d77c2d9b3bf9.png; title, description, requisite text, offering and location transcribed into the course record with attachment provenance. No source URL was supplied. Saved extraction remains unchanged: this is supplemental owner evidence, not a claim that the old extraction contained the course. Inventory now 1,659 records, 1,564 undergraduate (1,550 catalog descriptions, one supplemental screenshot course, thirteen incoming placement awards), 95 graduate evidence. Gened memberships unchanged at 530.

Seven records still reference three absent codes: MGMT-4440, MUSC-1000 and MUSC-1001. MILS-3480 no longer counts as an absent course; its explicit lab requirement remains unresolved. Earlier counts are historical.

### Leadership Laboratory deferral and MGMT-4440 provenance

Owner explicitly defers Military Science Leadership Laboratory requirements: D17 in the single deferral register. Affected course records: MILS-1440, MILS-1480, MILS-2840, MILS-2880, MILS-3440, MILS-3480, MILS-4040, MILS-4080. Former normalized lab companion conditions and unresolved lab wording are retained in deferred_conditions, outside active solver requirements/action flags. MILS-1480 keeps prior MILS-1440; MILS-4040 keeps prior MILS-3480; MILS-4080 keeps prior MILS-4040. MILS-3480 keeps prior MILS-3440. The distinct Army Leadership Practicum reciprocal conditions are unchanged. Leadership Laboratory course records remain catalog evidence; no deletion or invented replacement. This supersedes the earlier unresolved-lab question and previous lab-coverage-gap test expectation.

MGMT-4440 originated in the owner's correction of MGMT-3450 for MGMT-4450. It was not found in either authoritative course records or saved catalog extraction. The owner-corrected prerequisite is retained, with the missing target record explicitly unresolved. No claim was made that a catalog page supplied MGMT-4440.

### MGMT-4450 excluded by owner

Owner directs dropping MGMT-4450 Business Plan Development from future solver enrollment, suspecting it is a relic. This is an owner exclusion, not independent confirmation of retirement and not a new institutional rule. The existing course-owned availability guard blocks it even when course-rule/gened switches are disabled. Already-earned credit remains accepted. No program slice currently references this course.

Retain its source information: 3 credits, offered at department discretion, published MGMT-3450 prerequisite, owner correction to MGMT-4440 (missing). MGMT-4440 is now archived prerequisite evidence for an excluded course, not an active request to create a course. Do not fabricate its title, credits or conditions. Course record and saved extraction retained; only future solver eligibility removed.

Only MUSC-1000 and MUSC-1001 remain absent prerequisite codes affecting potentially enrollable courses (six records). Existing broader source gaps and explicit deferrals remain.

### Woodwind Methods modern prerequisite resolved

Owner clarifies: use Aural Skills I for the alternative previously described as Fundamentals I. MUSC-2211 Woodwind Methods now requires prior MUSC-1010 (Music Theory I) OR prior MUSC-1020 (Aural Skills I). Either suffices; neither can be taken only concurrently. No extra aural/theory combination, minimum grade, historical equivalency or invented Fundamentals course added. Original MUSC-1000 source wording remains historical evidence.

This resolves Woodwind Methods only. Five Composition records still contain historical MUSC-1001 OR MUSC-1011 and await their current requirement; do not silently apply this Woodwind clarification to them. MGMT-4440 remains archived evidence for the owner-excluded MGMT-4450.

### Composition prerequisite resolved: Aural Skills I OR Music Theory II

Owner confirms MUSC-2002, MUSC-3001, MUSC-3002, MUSC-4001 and MUSC-4002 require prior MUSC-1020 (Aural Skills I) OR prior MUSC-1011 (Music Theory II). Either course independently satisfies the direct prerequisite. No new minimum grade or extra conjunct imposed. Music Theory II retains its own recursive prerequisites (prior MUSC-1010 AND MUSC-1020, C- or better); accepted completed courses remain upstream accepted evidence. MUSC-2001's separately published Music Theory II-only prerequisite is unchanged. Woodwind Methods retains its distinct prior MUSC-1010 OR MUSC-1020 rule.

Historical MUSC-1001 combined-course prose remains as source evidence, not a future course/alias or current prerequisite. All normalized undergraduate enrollment-condition course references now resolve to existing records for courses eligible for future enrollment. The sole remaining absent normalized target is MGMT-4440 on owner-excluded MGMT-4450, retained as archived evidence. This statement covers enrollment-condition references only, not complete program/offerings/graduation-policy enforcement.

### Gened discrepancies: first owner answers

- BIOL-1050 Microbial World: owner confirms NW and SM. Add NW membership; existing SM remains. Whether it supplies the full-pathway lab component is a separate question asked because the saved description does not identify a lab. Do not infer lab status from four credits alone.
- GRBK-2850 Great Books Renaissance World: owner confirms PI, WC and WP. Existing tags are correct; no PC eligibility. Mark both internal discrepancy entries resolved while retaining original conflicting prose.

These confirmations supersede earlier pending membership questions; lab status is not yet answered. Remaining gened discrepancies are GRBK-3750, GRDN-4400 and POLS-2010.

### BIOL-1050 lab confirmation and gened update completed

Owner confirms BIOL-1050 Microbial World includes a lab. It now owns NW AND SM eligibility and natural_world_lab=true. Its integrated lab can satisfy the full Natural World lab component; no separate companion course invented. The full pathway still needs its overall seven-credit/two-prefix distribution; this single four-credit course alone does not complete full-pathway Natural World. Reduced pathway remains one eligible course.

GRBK-2850 PI/WC/WP confirmation is already recorded. Both courses' internal source discrepancies are marked owner-resolved, with original conflicting wording retained. Gened memberships increase from 530 to 531, across the same 327 gened-bearing undergraduate records. Earlier 530 counts are historical.

### Remaining gened discrepancies resolved by owner

- GRBK-3750 Great Books Modern World: PC and WC. No HI membership.
- GRDN-4400 Design for Social Good: PC. Added the missing membership; existing Graphic Design-major/senior entry rules unchanged.
- POLS-2010 Comparative World Government and Politics: PC only. No GP membership.

These answers complete the five identified inline/category-list discrepancy questions, together with BIOL-1050 NW/SM with lab and GRBK-2850 PI/WC/WP. Original conflicting source prose remains evidence; internal review statuses are owner-resolved rather than pending. Memberships now total 532 across 328 gened-bearing undergraduate records; GRDN-4400 gained its first membership. Source extraction remains unchanged as evidence. Earlier counts/questions are historical.

### 2026-11-29: prerequisite pools and explicit PHIL deferral

Owner confirms CIVL-4600 uses the Civil Engineering major's technical-elective pool; this is not any two arbitrary CIVL courses. Saved program source lists CIVL-3550/4140/4160/4210/4320/4440/4510/4530, then appends (or any CIVL-3000+ course) beside the final item. Follow-up asks whether that broadens the entire pool or only the final option. Do not invent its scope. Group design reports/presentations are coursework, not added prerequisites.

PHIL-4800 final literature/fine-arts interpretation is explicitly deferred under D18. Owner provisionally authorizes AE gened courses: prior (PHIL-2100 OR PHIL-2310) AND two distinct prior AE-eligible courses. Eligibility is derived from each course's AE tag, not from whether that course happens to be allocated to AE in the final schedule. No extra AE allocation demanded. The shared generic gened_category selector is materialized before recursive prerequisite closure/binding so new AE-tagged courses enter the pool automatically. Course prerequisites and eligibility conditions still apply to future enrollment. This is an owner-authorized provisional rule, not a catalog conclusion.

### 2026-11-29: Civil technical-elective scope resolved

Owner confirms the any CIVL-3000+ wording broadens the WHOLE technical-elective pool, not only the CIVL-4530 option. CIVL-4600 requires two distinct eligible courses completed beforehand. Pool uses a generic prefix/minimum-number filter over undergraduate course records, excluding the Civil major's fixed required CIVL courses under the previously confirmed rule that electives are additional within a major. No new research/lab exclusion invented. Current eligible pool: CIVL-3550, CIVL-4140, CIVL-4160, CIVL-4210, CIVL-4320, CIVL-4440, CIVL-4510, CIVL-4530.

Excluded fixed required CIVL 3000+ courses from the saved Civil Engineering BS requirements: CIVL-3010, CIVL-3020, CIVL-3120, CIVL-3230, CIVL-3310, CIVL-3510, CIVL-4600, CIVL-4700. In particular the capstone cannot satisfy its own prerequisite. Future CIVL 3000+ courses enter the pool automatically unless recorded as excluded requirements. This connects the capstone prerequisite; Civil Engineering's full program normalization remains separate pending work. Source: saved Civil Engineering program requirements. The prior ambiguity is now resolved; do not re-ask it.

### 2026-11-29: Thesis and Junior Recital standing confirmed

Owner confirms PHIL-4920 Senior Thesis requires Philosophy major AND senior credit standing AND department permission. These are three independent mandatory conjuncts: permission cannot waive major status or standing. Junior-year application prose creates no extra term-relative scheduling gate. Department approval follows normal assumed-permission/action-flag handling.

Owner confirms MUSC-3997 Junior Recital requires junior-or-higher credit standing (including the established transfer junior threshold). Keep its zero-credit amount. No added permission, optionality-based waiver or calendar junior-year rule. Both prior source questions are resolved.


### 2026-11-30: International status and swimming proficiency

Owner confirmed adding an international-student checkbox. ESLG-2930 fulfills language Core when the student reports international status AND a nonempty native-language list excluding English. Missing status/language evidence does not grant fulfillment. This applies to full language Core and the reduced language alternative. Its OC membership and prior ESLG-2040 OR ESL Director permission enrollment condition remain unchanged. The course owns its conditional Core eligibility metadata; it is not a restriction on enrolling in ESLG-2930. QA import/export preserves the checkbox; older cases default false.

Owner confirms EXSC-SWMP is Fitness fulfillment at zero credits. Provisionally accept it only as an already-earned swimming proficiency award, never future enrollment. The QA accepted-award picker includes it with source proficiency, distinct from language placement. Incoming awards cannot be assigned positive credits or future terms; they do not create college-earned transfer credits. Revisit the incoming-only restriction later: this is provisional owner policy, not a catalog conclusion. Original source prose remains recorded. Existing lower-language-placement expansion remains limited to numeric P awards.

- [Coordinated double majors and required co-majors](./rebuild/programs/coordinated-double-majors.md): complete discovered 2026-27 inventory, Music credential ambiguity, and implementation boundaries.
