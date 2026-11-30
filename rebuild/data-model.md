# Proposed data model

## Course-owned gened eligibility (owner direction)

Each [course record](../catalog/2026-27/courses.json) owns its gened memberships and course-specific fulfillment conditions. The category-to-course index is derived at Rust build time; it is not separately hand-maintained. Adding a course with its gened tags updates the solver index on rebuild. Global category minima, full/reduced pathways, allocation limits, and program requirements remain separate policy. Do not duplicate membership authority in two independently edited lists.

The initial conversion retains source evidence and explicitly distinguishes existing reviewed rules, exact explicit prerequisite grammar, prose needing review, and a scan finding no condition cue. See [course coverage](./courses/coverage.md). This is not a claim that every course prerequisite is already connected to the browser.

## Additional expression cases identified in research

Owner-confirmed identity and horizon refinements: Special Topics enrollments need distinct instance IDs under their shared course definition; a code-only set must not collapse them. The chosen horizon counts total BC semesters, so store BC term history separately from transferred coursework and place future terms in the remainder. Student grades remain out of scope.

The [Chemistry research](./programs/chemistry-biochemistry.md) demonstrates a need for an explicit immediately-preceding-semester relation, bounded/set-based class standing (freshman OR sophomore, rather than a minimum standing alone), program-conditional corequisites, and course/topic/attempt identity for repeated Special Topics. These are proposed expressive capabilities; the sourced per-course conditions and unresolved questions remain separate from any implementation.

[Rebuild index](../REBUILD.md) · [Confirmed decisions](./decisions.md) · [Questions and explicit deferrals](./questions.md)

These are design proposals, not an implemented schema or additional academic requirements. Only the linked owner decisions are confirmed policy.

## Proposed data structure — design, not academic policy

### Separate the layers

1. **Catalog facts:** course definitions, requirement definitions, program structures, policies, and source evidence.
2. **Student facts:** completed attempts, accepted transfer awards, exam results, proficiency, approvals, declared programs, and entry status.
3. **Plan:** explicit future terms and planned enrollments, including user locks and credit choices.
4. **Audit:** actual allocation of student/plan evidence to requirements, plus unmet or unresolved conditions.
5. **Optimizer:** consumes the same facts and requirement semantics; it must not invent academic policy.

### Stable identity and versioned definitions

Use typed IDs for courses, programs, requirements, policies, terms, attempts, and evidence. Human course codes and program titles are display/search fields, not identity. A course's subject, numeric level where applicable, suffix, topic, section, and catalog revision are distinct fields. Non-numeric identifiers such as COMP, SWMP, PIAPR, and attendance codes are valid.

Each catalog edition is an immutable snapshot. Keep persistent logical IDs distinct from dense in-memory indices used by a future WASM engine. Shared immutable catalog data avoids cloning the full catalog into every student schedule. JSON or another declarative serialization can remain readable in version control while typed Rust structures provide validation; format selection is still a proposal.

### Essential entities

| Entity | Information to preserve |
| --- | --- |
| CatalogEdition | Edition ID, effective period, institution, schema version, sources, review status |
| SourceEvidence | URL or owner decision, page/section, retrieval or decision date, source wording where needed, interpretation, status, superseded decision |
| CourseDefinition | ID, code, title, subject, level, credit specification, description, prerequisite/corequisite expressions, restrictions, offering information, attributes, lab relationships, repeat policy, sources |
| CreditSpecification | Fixed value, allowed range/steps, variable-by-enrollment, explicit zero, or unresolved; never convert missing/NULL into zero automatically |
| CourseInstance / Attempt | Course definition, topic/section where relevant, term, selected/earned credits, completion result, source, institution, status; no student-grade field in current scope |
| TransferAward | Originating institution/course, accepted BC equivalency or block credit, accepted credits, origin mechanism, upper-division classification, approval evidence, eligibility for each rule |
| StudentProfile | Transfer-entry status, entry term, credited history, programs/catalog edition, proficiency, exam evidence, approvals, relevant degree-policy facts |
| ProgramDefinition | Major/minor/specialization/co-major/combined structure, requirements, admission/continuance rules, restrictions, residency, teach-out status, recommendations, sources |
| RequirementDefinition | Stable ID, label, expression, eligibility pool, minimum grade, metric, allocation scope, evidence, review status |
| CoursePool | Explicit course IDs or sourced predicates, exclusions, approved additions, effective edition; not merely an unconstrained prefix match |
| AllocationPolicy | One Foundation per course, up to three Skills/Perspectives, elective exclusivity and required-course exclusion within each major/minor, explicit cross-program sharing limits |
| Approval / FulfillmentEvidence | Issuer/authority, target requirement or restriction, scope, date, supporting record; proficiency/waiver distinct from credit award |
| Term | Actual year/season, chronological order, optional summer/session, student inclusion, load limits, availability evidence |
| PlannedEnrollment | Course instance, term, chosen credits, user lock, expected completion; prediction separate from completed fact |
| AuditAllocation | Attempt/evidence, requirement, credited amount, program context, selected alternative, policy justifying reuse |
| AuditResult | Satisfied / unmet / unresolved, missing conditions, actual allocations, evidence, contradictions |
| PlanningRequest | Explicit future term sequence/horizon, student constraints, locked courses, 12-total-credit warning threshold (not a floor), default maximum 18 academic credits, per-semester overload toggle and student-selected academic maximum with no additional ROSS cap, include-uncertain-offerings and allow-assumed-permission toggles (both enabled by default), minimum-additional-credit objective; Summer deferred |

### Planning versus institutional audit

The owner's latest [compact-plan decisions](./decisions.md#compact-plans-audit-warnings-and-ui-flexibility) require separate enforcement modes. Program/gened fulfillment remains part of plan generation; 128 total credits, 12 total credits per semester, and the applicable upper-division minimum are audit thresholds, not filler-generating constraints. Preserve policy values and shortfalls even when not enforced by optimization.

Upper-division shortfalls need a separate capacity result: warning when additional 3000+ elective credits can fit, error only when they cannot fit within each semester's chosen academic maximum (18 by default, higher when selected with overload). A raw sum of unused capacity is not proof that eligible courses with their credit sizes, prerequisites, and offerings fit. Apply the confirmed exemption accounting when checking academic capacity.

Owner confirms that capacity checking may rearrange planned courses across valid terms. Do not declare an error merely because the currently displayed arrangement lacks space. Load balancing is a secondary objective after minimum additional credits; a feasible upper-division completion may use a less balanced arrangement. Keep the compact base plan and the capacity-check completion evidence distinguishable so the check does not silently insert filler into the displayed plan. Owner confirms balancing uses academic/non-exempt credits only. The precise mathematical measure of unevenness remains a design question.

Store catalog requirement roles separately from optimization flexibility. Proposed analysis compares the globally minimum additional-credit plan with a reoptimized plan excluding a displayed course, under the same student constraints. Report equal-credit alternatives, increased minimum credits, infeasible replacement, or unresolved analysis distinctly. Equal-credit alternatives can involve course bundles and changed allocations. Students may deliberately accept extra credits. This is a proposed mechanism to implement the owner's semantics, not a selected optimizer.

### Requirement expression algebra

The data must preserve logical structure rather than enumerate every possible whole-degree combination.

```text
AllOf(children)
AnyOf(children)
ChooseAtLeast(count, alternatives)
CourseCompleted(course, minimum_grade?, temporal_relation?)
CreditsAtLeast(amount, pool, allocation_scope)
CoursesAtLeast(count, pool, allocation_scope)
DistinctValuesAtLeast(count, field, selected_courses)
RequiredComponent(component_kind, selected_courses)
ProgramCompleted(program_id)
ProgramDeclared(program_id or program_group)
StandingAtLeast(credits, as_of_term)
GpaAtLeast(value, scope)
ParticipationAcrossTerms(count, pool, timing_constraints)
ApprovalRequired(authority, purpose)
ProficiencySatisfied(proficiency_id, evidence)
Conditional(condition, requirement)
UnresolvedRule(source, question)
```

Names are illustrative. Credit/count predicates must share an explicit allocation set when one is a subset constraint: e.g., 6 elective credits with 3 upper-division credits means 3 **of those 6**, not 9 credits. Bundle alternatives must keep their component courses together. Separate an explicit mutual exclusion from a mere alternative; do not forbid taking both options unless the source prohibits it.

Prerequisite logic needs full nesting. Owner-confirmed timing: prerequisites require prior completion; corequisites allow prior completion or same-semester enrollment. An explicitly stated course-specific exception must remain separately represented and reviewed. Grade thresholds, permission, program restrictions, class standing, and test/proficiency conditions must survive normalization.

For unreviewed prose, store an unresolved expression with its source and question. An authoritative audit must report unresolved status, not silently pass or fail the condition. This is a proposed representation of uncertainty, not a new academic requirement.

### Accepted inputs and explicit planning assumptions

**Incoming-credit boundary, owner confirmed:** equivalency determination belongs to a separate future ROSS component. This scheduler receives courses already accepted under the correct BC equivalent codes, with credit-source tags retained. The source tag describes the origin mechanism even if the award appears on another college's transcript. The scheduler uses those accepted inputs for the applicable gened pathway and requirement audit; it does not guess equivalents or redo acceptance decisions. Broader transfer-ingestion designs below remain future integration notes.

**Uncertain offerings:** the planner may use courses marked discretionary or infrequent by default, with a visible availability flag. A user toggle excludes such uncertain offerings. Store the uncertainty and source designation independently from any confirmed offering record; permissive planning does not turn an uncertain course into a guaranteed offering or invent a particular season.

**Instructor/chair permission:** the planner may assume required permission will be granted by default, but the UI must identify the outstanding permission, relevant authority, and why it is needed. A separate toggle removes reliance on unconfirmed permission. Do not exclude a course solely because one permission alternative is unconfirmed if another legitimate alternative is satisfied. Actual granted permission remains a separate fact from assumed future permission.

**Conditional reasoning:** evaluate permission conditions in the student's context at the course's planned term. For an expression equivalent to `AnyOf(StandingAtLeast(Junior), InstructorPermission)`, a student with the required standing satisfies the standing branch; otherwise permissive planning can use the permission branch with an outstanding-action flag. Preserve AND versus OR exactly, including course/grade conditions; permission is not a blanket waiver of unrelated requirements.

Assumed offering/permission cases are explicitly authorized planning assumptions with visible dependencies. They do not permit silently assuming other unresolved catalog rules. The UI/audit must distinguish a plan relying on outstanding actions from one with all such evidence confirmed.

**Minimum-grade conditions without student-grade records:** retain the minimum grade and its target course in catalog expressions, but do not request or store grades for students. Display the required grade as a note/flag, including when the prerequisite is an incoming completed course. Course completion/order can be evaluated; the grade component is not verified by this planner. Do not automatically convert lack of grade data into instructor-permission dependency, because the student may satisfy the grade alternative. Program GPA/grade policies remain catalog information; the current planner must not present them as checked using nonexistent grade data.

### Allocation semantics

Maintain edges between evidence and the requirements it actually fulfills. Separate eligibility from allocation. A separate elective allocation scope for each major and minor enforces the owner's one-elective rule while allowing permitted cross-program use. Within either kind of program, electives must be additional to its required courses. Elective credit thresholds are minimums, so eligible selections exceeding them are valid if all other rules hold. Foundation and Skills/Perspectives policies apply globally to the student's applicable gened audit.

Within each major, exclude its required courses from its elective allocations. Across majors, a required course in one may be allocated as an elective in another. Model credential-combination restrictions separately: no major plus minor in the same subject, and no BA plus BS in the same subject. Related-subject combinations require explicit review rather than name matching or an invented blanket prohibition.

One course's earned credits count once toward total degree credits, even when it has several permitted requirement uses. Multiple attempts, repeatable topics, equivalencies, and cross-listed courses need explicit identity/credit rules so the same learning or transfer award is not counted twice. No blanket repeatability or cross-listing policy has yet been confirmed.

### Sources, recommendations, and contradictions

Keep recommendations separately from hard requirements. Keep suggested term sequences separately from required ordering. Preserve both sides of a conflicting catalog claim and the question sent to the owner. Record owner corrections as evidence, with superseded decisions retained in history.

Every import should support coverage states such as discovered, extracted, normalized, reviewed, and blocked-on-question. A page being fetched must never imply that its rules are fully verified.


### 2026-11-30: Optional pilot/topic/internship/co-op selection policy

Owner directs: never automatically schedule pilot, special-topic, internship or cooperative/experiential courses unless explicitly required by the selected program. Recorded required-only automatic selection on 47 undergraduate records identified by reviewed titles, plus INTB-4780 Experiential Learning from the question batch. Existing prerequisites/credits/gened evidence remain unchanged. Accepted history remains usable; an elective-pool listing alone does not make a course explicitly required. QA term locks do not bypass this policy; the dedicated substitution flow is future work. This supersedes automatic use of these optional courses under earlier provisional elective eligibility; D4 eligibility remains available for accepted history and future explicit substitutions.

Future UI: student manually substitutes a concrete special-topic offering with offering year/term, actual credits, approved gened memberships and prerequisites, and solver reoptimizes all resulting requirements. Different enrollments remain distinct instances. Do not attach a particular topic's geneds permanently to every offering of its catalog code, infer eligibility, or silently manufacture a course instance. Preserve catalog-level versus offering-level source/provenance. No such UI or arbitrary gened override implemented now.
