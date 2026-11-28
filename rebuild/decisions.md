# Confirmed decisions and project scope

[Rebuild index](../REBUILD.md) · [Confirmed decisions](./decisions.md) · [Questions and explicit deferrals](./questions.md)

This is the authoritative record of owner-confirmed rules. Catalog statements, design proposals, and unanswered questions in other documents do not silently override it.

## Project rules and current scope

Latest course clarifications: GPA requirements are verification flags without collecting GPA. ART-3090's department-major group is Art BA, Art Education BA, Graphic Design BA and Art BA with Art Therapy specialization. CHEM-4903 course completion fulfills OC/VC without a separate presentation flag or evidence. See the correction log in [REBUILD.md](../REBUILD.md).

BIOL-2242/2243 career-interest wording is internal review only, with no solver restriction or student-facing message for now. FINC-4920 requires Finance/Accounting major status and junior-or-higher standing alongside its two listed course prerequisites. These are owner-confirmed current implementation directions.

Business clarifications: MGMT-3660/4660 use MGMT-2250 AND (BUSI-2650 OR MATH-1220). School of Business majors are Accounting, Finance (including Banking specialization), International Business, Management and Marketing, all BA. Faculty recommendations in that school follow instructor-permission handling. These are owner-confirmed; Economics is not part of that major group.

Chemistry/Engineering clarifications: CHEM-1210 requires prior CHEM-1200 and CHEM-1201, minimum C in both; CHEM-3510's CHEM-3511 corequisite applies to Chemistry/Biochemistry majors. CENG-4850 and CENG-4870 each require CSCI-2300 or ENGR-2000, plus their other listed prerequisites in conjunction. Exact expressions are logged in [REBUILD.md](../REBUILD.md).

Engineering continuation: the Engineering major group means Chemical, Civil, Electrical and Mechanical Engineering. ENGR-2310 requires ENGR-2300 AND (ENGR-2000 OR CIVL-2000); ENGR-3600 requires (ENGR-3300 OR CENG-3300) AND (ENGR-3250 OR CENG-3250). ENGR-1001 requires prior MATH-1020 OR any MATH course strictly above MATH-1120, with no inferred placement-only route.

Latest prerequisite clarification: MENG-3180 requires prior ENGR-1520; ENGL-4140/4200's junior/senior-level wording imposes no standing restriction. The confirmed mixed Philosophy clause means PHIL-2010 AND (PHIL-2100 OR PHIL-2310). PHIL-3820 requires PHIL-2100 OR PHIL-2310, with PHIL-2010 arising recursively only on the PHIL-2310 branch. PHIL-3810 was an incidental code slip and stays unchanged.

Implementation/review workflow: collect department questions and confirmations in bundles, then implement and validate once per bundle. Do not rebuild for every individual answer; owner explicitly requested this workflow.

- **Ask whenever a rule is uncertain. Never invent a workaround, silently resolve a conflict, or treat missing information as permission.** This is the project owner's chief rule.
- First build an accurate, expressive catalog and student-data model. Optimize only after its semantics are established.
- Cover every major, minor, specialization, course, prerequisite, corequisite, and general education requirement in the target edition.
- **Undergraduate scope only. Graduate programs are excluded**, per the owner. Indexed graduate course entries do not imply graduate-program coverage. A graduate-numbered course explicitly listed as an undergraduate program option remains a source reference to review, not authorization to model its graduate program.
- Programs of distinction, Fellows, and Honors program requirements are **deferred**, pending faculty clarification. Preserve room for later extension. Great Books program-completion requirements are also pending scope clarification. Their individual courses can still appear in majors, minors, or gened eligibility lists.
- A student chooses their planning horizon: six, eight, nine, or another number of semesters. Suggested eight-semester plans are not graduation requirements or a fixed solver horizon.
- Students may arrive with any courses already fulfilled. Preserve the source and nature of fulfillment, rather than representing everything as an indistinguishable course in semester zero.
- Every applicable gened requirement must be satisfied. Conditional substitutions and exemptions must be explicitly supported by a confirmed policy or individual approval.
- Eventual target: a single browser webapp with a WASM engine. HiGHS WASM is the current tested candidate in the QA prototype; a final production optimizer commitment remains open.

## Decisions confirmed by the project owner

Language placement clarification: accepted 1000P/1020P records carry zero credits, substitute for corresponding 1000/1020 prerequisites and fulfill the corresponding Core language level. 1000P followed by ordinary 1020 suffices for the sequence. Supply them only when the student reports already receiving placement. Automatic future placement exam handling is a later extension. Collect native languages through a multiselect at the start and use them for explicit native-speaker restrictions; do not infer an ESL waiver from native-language data alone.

These decisions supersede earlier tentative discussion. They must remain distinguishable from statements found on the website.

| Topic | Confirmed rule |
| --- | --- |
| Catalog | Use 2026–2027 for the first complete dataset. |
| Physical Fitness | One approved fitness class is a separate Core requirement, additional to Wellness for Life. |
| Transfer fitness | Physical Fitness also applies to the reduced transfer gened pathway. |
| Natural World discipline | Distinguish disciplines by course prefix. The Natural World detail page independently confirms this. |
| Electives within one major | A course may satisfy only one elective requirement within that major. |
| Electives across majors | One course may satisfy an elective in each of two different majors. |
| Required courses versus electives | Within a major, electives are always additional to its required courses. A required course in one major may satisfy an elective in another major. |
| Core versus Foundations | Core courses cannot also satisfy Foundations, owner confirmed. Preserve this allocation restriction explicitly. PHIL-2100 and PHIL-2310 are not Foundation-eligible in the current category inventory; neither should acquire Philosophical Inquiry eligibility merely because its prefix is PHIL. |
| Philosophy of Nature credit exclusion | PHIL-2100 and PHIL-2310 cannot both be taken for credit, confirmed by owner and both course descriptions. This is a credit exclusion, not merely an alternative for Core fulfillment. |
| Philosophy substitution | PHIL-2310 can always replace PHIL-2100, owner confirmed, including the reduced transfer pathway. The reduced table's omission does not forbid the substitution. |
| Language progression | Accepted first-semester transfer credit carries forward; a full-pathway student then needs only the second-semester course in that language. First-semester credits in two different languages do not combine to meet second-semester competence: the student must finish one language through the required level. |
| Minor electives | Same internal rules as majors: additional to required courses, with each course filling only one elective requirement within that minor. |
| Mathematics minor alternatives | If both MATH-2500 and MATH-2550 are completed, one satisfies the required alternative and the unused option may count toward additional electives. The later general default below supersedes the earlier Math-only scope. |
| Unused required options — latest general default | Unused options may count toward additional unspecified electives by default when eligible for that pool, unless explicitly excluded. The option actually allocated to the required choice cannot also fill that program's elective. |
| MATH-1020 restriction | Order-dependent: a student may receive credit for MATH-1020 first, then take higher mathematics later. Prior completed mathematics above MATH-1120 prevents later MATH-1020 credit. Do not encode as a global mutual exclusion. |
| Statistics credit exclusion | Students can receive credit for only one of BUSI-2650 and MATH-1220, independent of order. |
| MATH-2550 approval | Instructor permission, using the confirmed default permission assumption, required-action flag, and exclusion toggle. |
| Mathematics BA programming alternative | An eligible CSCI-2300 selection is valid at its actual 3 credits; no filler credit is required to match the printed total assuming 4-credit CSCI-1140. |
| Elective credit thresholds | Stated elective credit amounts are minimums; exceeding them is allowed. Eligible courses and all distribution requirements still apply. |
| Prerequisite timing | Must be completed previously; same-semester enrollment does not satisfy a prerequisite. |
| Corequisite timing | May be completed previously or taken in the same semester. |
| Incoming equivalencies | A separate future ROSS component will determine equivalencies. At this planning stage, incoming courses are already accepted and supplied under the proper BC equivalent code, tagged with origin mechanism such as college-earned, AP, IB, or CLEP. Do not implement equivalency matching here. |
| Uncertain offerings | Include discretionary/infrequent offerings by default, flag them in the UI, and provide a toggle to remove them from planning. Inclusion is a planning assumption, not a confirmed offering. |
| Instructor/chair permission | Include courses assuming needed permission will be granted, flag the outstanding action and its reason in the UI, and provide a toggle to remove reliance on unconfirmed permission. Do not record actual permission as granted merely because planning assumes it. |
| Conditional permission | Preserve and evaluate the exact condition. If permission is unnecessary once a student has junior standing, require/flag it only when the student does not meet that alternative at the planned term. This example illustrates the owner's instruction, not a newly assigned rule for any specific course. |
| Standing alternative at planned term | For chair permission OR junior standing, a course planned when the student has senior standing needs no permission flag. Evaluate the satisfied alternative at the planned term; do not flag merely because the student is currently below junior standing. |
| Student grades | Do not collect or record student grades in the current planner. Preserve catalog minimum-grade requirements and show the required grade as a UI note/flag on the relevant prerequisite relationship. Do not claim a grade was verified or fabricate a grade. |
| Course load | 12 total credits is a full-time status threshold to flag, not an enforced planning minimum. Default maximum 18 non-exempt ("academic") credits remains enforced. Exempt credits may always be added above that maximum without enabling overload. |
| Research overload exemption | All Psychology, Mathematics, and science research courses are overload-exempt, owner confirmed. This includes all 13 identified courses in the [research inventory](./science-research.md). Exempt credits still count toward total credits and the full-time minimum. |
| Per-semester overload maximum | When overload is enabled for a semester, the student chooses its maximum academic credits. ROSS imposes no additional upper cap. Exempt credits may still be added above the chosen academic maximum. This planning choice does not establish institutional approval. |
| Summer | Explicitly deferred by the owner; see D3 in the deferred-questions section. |
| Sharing across programs | Courses may count toward different programs, excluding the program itself / its associated major and subject to explicit program-specific prohibitions. Owner confirmed this general sharing permission; do not remove published exceptions. |
| Major/minor combinations | A student cannot earn both a major and a minor in the same subject. |
| BA/BS combinations | A student cannot earn both a BA and a BS in the same subject. This does not resolve combinations of related but differently named subjects. |
| Elective and gened | A course may satisfy both an elective and an eligible gened requirement. Gened allocation limits still apply. |
| Reduced transfer geneds | Apply automatically when the student transferred to BC from another college AND has **at least 60** qualifying college-earned transfer credits. |
| Credit sources excluded from that 60 | AP, IB, CLEP, and placement credit. Keep these sources distinguishable from college-earned transfer credit. |
| Associate's degree | **Irrelevant to pathway selection.** An associate's checkbox alone must not trigger reduced geneds. This is the owner's final correction, replacing earlier messages. |
| Reduced pathway perspective | Global Perspective OR Foreign Language is the correct alternative. |
| Reduced pathway language | Foreign Language requires only first-semester proficiency, not the full pathway's second-semester proficiency. |
| Reduced pathway Natural World | A single eligible 3–4-credit course suffices. No lab or two-prefix requirement. |
| Distinction programs | Defer their requirements until the owner has spoken with faculty. |
| Graduate programs | Exclude from the rebuild's current scope. |

The catalog also describes an associate-degree eligibility route. The owner's final instruction above deliberately defines the application's route without it. Preserve this discrepancy as provenance, not an accidental omission.

## Compact plans, audit warnings, and UI flexibility

Latest owner clarification supersedes any earlier enforced 12-credit floor or degree-credit minimum in planning proposals.

- Optimize for the fewest additional credits needed to fulfill the selected programs and applicable geneds, leaving space for students to choose their own extra courses. Do not insert filler to reach 128 total credits, 12 credits each semester, or 40 upper-division credits.
- Retain those institutional thresholds in the audit and flag shortfalls. A compact plan is not automatically a graduation-complete plan.
- Rearranging planned courses is allowed. Spread courses across semesters to make loads even where possible, after minimizing needed credits; do not add credits merely to balance loads. Balance academic/non-exempt credits only; exempt credits do not affect the balancing objective. The exact mathematical measure of unevenness is not yet selected.
- Upper-division completion capacity must consider valid rearrangements, not only gaps in the displayed arrangement. A less even arrangement is allowed when it makes room for the additional upper-division electives. Prerequisites, corequisites, offerings, and chosen semester maxima still apply.
- An upper-division credit shortfall alone is a warning. Raise an error only if there is insufficient room to add the missing 3000+ elective credits within each semester's chosen academic maximum (18 by default, student-selected when overload is enabled). Owner explicitly confirmed using the chosen maximum. Preserve the separately unresolved catalog transfer exception to the upper-division threshold.
- UI colors must express optimization flexibility, separately from catalog required/elective labels. A course is credit-essential in the owner's UI sense if excluding it increases the minimum needed credits. Distinguish courses with alternative choices that preserve that minimum. Evaluate across the whole selected plan, including prerequisite chains and permitted sharing, rather than comparing isolated course credit values.
- Students may choose a higher-credit alternative even when a displayed course preserves the optimum; communicate the credit consequence rather than prohibit the choice.
- No equal-credit replacement and no feasible replacement are different outcomes. Do not present a course with no feasible replacement as merely costing extra credits. Exact UI names/colors remain design work.

## Confirmations received during the documentation split (earlier rules)

These are the latest owner decisions and supersede earlier unresolved wording in the preserved research.

| Topic | Owner-confirmed rule |
| --- | --- |
| Reduced geneds and course conditions | Course-specific prerequisite, corequisite, and gened-completion rules still apply. “No lab required” removes the reduced pathway's general lab requirement; it does not waive an individual course's lab condition. |
| Associated major / subject | “Associated major” means the same name/subject, not merely related disciplines or shared coursework. BA Physics, BS Physics, and Physics minor are mutually exclusive. Chemistry plus Biochemistry is still the separately unanswered combination question. |
| Provisional elective eligibility | Internships, comprehensive-exam-review courses, and research courses may count provisionally when they satisfy the program's elective-pool criteria. Keep a follow-up flag for this group. |
| Existing allocation restrictions still apply | Provisional course-type eligibility does not permit reusing a required course as an elective within the same major/minor, filling two elective requirements with one course within that program, or ignoring an explicit program exclusion. |

Examples discussed: CSCI-4790 (internship), CSCI-4900 (exam review), and PHYS-4910 (Physics & Astronomy Research). These examples do not imply that every program accepts every listed course. Exact subject/level, credit, approval, and program-specific rules still apply.

## Already-earned AP scope

- **Subsequently deferred as D6:** AP exam conversion and Transferology/TES integration are extensions for later. The earlier AP request was for already-earned pre-college credit, not future exams. Current planning continues to consume already-accepted BC equivalents with source tags.
- Defer CLEP and other non-AP exam-equivalency expansion as D5. Existing accepted-equivalent inputs and their origin tags remain supported.
- Transferology integration is an investigation request, not confirmation of access or a change to the accepted-equivalency boundary. See [AP and equivalency research](./ap-and-equivalency.md).

## Applied music and ensemble progression

- Progress through each instrument's sequence independently of class standing: a junior beginning flute starts at MUSC-1401.
- Non-majors always take 1 credit of applied music.
- Ensembles function like lessons, each ensemble as its own instrument/sequence; progress is tracked separately for each instrument and ensemble.
- Ignore practice hours for planning; they are outside scope. See the [music research](./programs/music.md) for catalog evidence and remaining exceptional-case uncertainties.

## Special Topics identity and planning horizon (confirmed rules)

- Every Special Topics enrollment is a separate course instance, even when enrollments share a catalog code. Distinct eligible enrollments may fill separate elective selections; retain topic/attempt identity instead of deduplicating by course code. Published repeat-enrollment conditions and explicit program restrictions remain applicable.
- A selected six/eight/nine-semester horizon is the **total number of semesters at BC**, not additional future semesters and not semesters spent at a previous institution. A current BC student supplies their existing BC coursework, including freshman-year history, as part of that total. Preserve term history so completed BC terms consume the selected horizon.

## Journalism, Chemical Engineering, and Secondary Education

- Journalism BA requires any two eligible practicums, including two one-credit Yearbook courses. No separate three-credit minimum; do not add filler to match the printed totals. The 15-credit elective requirement and maximum of one outside elective remain separate.
- Chemical Engineering BS has no additional CENG elective requirement. Retain the listed fixed courses and the three-credit advanced Chemistry elective using unused CHEM-3000+ courses.
- Secondary Education is entirely shelved by owner instruction; see D10 in [explicit deferrals](./questions.md). Preserve source evidence, but do not enable the unresolved program or assume placement rules.

## Latest catalog corrections and pool confirmations

- **NULL credits and zero credits are interchangeable**, owner confirmed. Literal NULL is zero in operative normalization. This supersedes earlier NULL-credit uncertainty. Absent, malformed, variable, or unrepresentable values remain distinct and must not silently become zero.
- **MKTG-3100 Principles of Marketing means MKTG-2100** everywhere in operative rules and input normalization. Owner authorized the correction and requested future follow-up D9. Published snapshots/transcriptions retain the typo as provenance.
- **MTKG means MKTG**, owner confirmed; normalize the prefix in operative rules and input metadata.
- **Electrical Engineering Math/Science elective:** one class for the PHYS alternative, not combined smaller classes. The explicitly listed CHEM-1210+1211 sequence remains one complete alternative alongside MATH-2550.
- **EVCA elective:** any listed EVCA course of three or more credits, or THEO-3960 American Catholic History. Selected required courses cannot be reused within the program.
- **Psychology preparation:** all eight PSYC-4901 through PSYC-4908 sessions are eligible; any four required. The prose's “seven” is superseded.

## Art studio pool

- Owner confirmed: other ART classes count as studio courses, excluding **ART-2410**, **ART-3210**, art history, seminars, art therapy, and art education courses. Preserve these exclusions explicitly rather than equating studio eligibility with the ART prefix alone.
- This is a studio-pool decision; the separately listed required art-history choice remains required and eligible for that requirement.
- Source sharing restriction awaiting owner discussion: the [Art minor catalog page](https://coursecatalog.benedictine.edu/courses-instruction/art-design/art-minor/) states: “At least 50% of the credit hours for the minor must come from courses that are not fulfilling a student’s major requirements.”

## Physics BA additional electives and English seminar repeats

- Owner confirmed Physics BA additional electives may use any **unused PHYS course numbered 3000 or above**, or the approved substitutions. Do not infer ASTR eligibility for this selection from earlier catalog prose; owner specifically said PHYS.
- Owner confirmed additional ENGL-4910 enrollments count toward English BA additional electives. Keep each enrollment as a separate instance. The enrollment assigned to the required seminar cannot also satisfy the additional-elective pool.

## Physics minor provisional scope

- The two additional upper-level departmental courses currently use **PHYS main lecture courses only**. Research and standalone labs do not count toward these two selections. This does not remove the minor's explicitly required laboratory courses or change research eligibility elsewhere.
- Whether ASTR courses qualify is explicitly deferred as D7 in the [question register](./questions.md). Do not infer permanent ASTR ineligibility from the current provisional PHYS-only scope.

## Chemistry course corrections

- CHEM-3511 (Biochemistry II Lab) requires prior completion of **CHEM-3500 (Biochemistry I) AND CHEM-3501 (Biochemistry I Lab)**. Retain the catalog's C-or-better requirement for both as a grade note/flag; student grades are not collected.
- **CHEM-4980 is allowed in Chemistry BS's advanced elective pool.** The owner identified its omission as a catalog typo. Preserve the published omission as source history, not as an operative exclusion.

## Physics lab-code correction (owner confirmed)

Owner confirms the catalog contains Physics lab typos. Correct all project text directly: PHYS-2000 pairs with PHYS-2101, and PHYS-2010 pairs with PHYS-2111. No legacy alias handling or user-facing discrepancy warning. The PHYS-2000 QA block is removed; this question is resolved.

## Honors eligibility and Florence scope

Florence is explicitly deferred (D11). Keep its implementation questions in the single deferral register; no internal Florence availability warning is needed in the UI.

Honors-restricted courses should be unlocked internally by selection of Honors Program once non-major program support is added. Do not expose internal Honors-context exclusion messages or add a separate eligibility checkbox. This does not resume the deferred Honors curriculum research (D2) or fabricate an Honors declaration now.

## Course-owned gened data

Owner directs that courses declare their gened fulfillments instead of maintaining a separate authoritative list of courses for each gened. Course records now own gened memberships; the Rust build generates reverse indexes from those records. Global category requirements and sharing limits stay separate. Source snapshots remain evidence, not a second independently edited operative membership database. Additions to the course records update the reverse index on rebuild.

## Standing and ACCT-4200

Owner confirms junior standing at 60 credits for transfer students. Published ordinary thresholds are sophomore 30, junior 62, senior 94. Standing is separate from the reduced-gened pathway trigger.

ACCT-4200 provisionally requires senior standing for all eligible Accounting majors and Finance majors/minors, plus its listed prior courses ACCT-2090 and FINC-3100. Revisit the source wording as explicitly deferred D12. Do not treat the provisional interpretation as a permanent institutional clarification.
# Owner course corrections — November 28, 2026

- BIOL-3312 requires prior CHEM-1210, BIOL-1121 and BIOL-1122. Minimum C applies only to the two Biology prerequisites.
- BIOL-3345 requires BIOL-1121 in place of the published BIOL-2212 typo. Minimum C applies only to CHEM-1210, not the Biology prerequisites (subsequent owner clarification).
- Keep every confusing catalog instance marked for later internal review, including wording whose operative interpretation the owner has resolved. The course coverage register retains unresolved clauses; the supplementary internal review register flags multi-course minimum-grade scope candidates without inventing their interpretation.
- Remove ARCH-3100 and ARCH-3101 entirely: owner identifies both as retired, unavailable relics. ARCH-3101 was already absent from the saved inventory; ARCH-3100 has been removed from both the normalized inventory and saved extraction.


## General solver improvements only (owner, 2026-11-28)

The owner explicitly requires general solver architecture and formulation improvements informed by concrete test cases. Do not add program-combination-specific solver branches, hardcoded schedules, or case-specific workarounds. Academic differences must come from the documented catalog/owner rules. Performance benefits may vary across cases; do not claim a universal speedup from one benchmark.
