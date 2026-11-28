# Worked schema and audit examples

[Index](../REBUILD.md) · [Domain model](./data-model.md) · [Architecture research](./architecture-research.md)

Design draft, not implementation or a complete catalog. Examples use the already-researched [Math/CS profiles](./programs/mathematics-computer-science.md), [Chemistry profiles](./programs/chemistry-biochemistry.md), and [owner decisions](./decisions.md). JSON field names are proposals. No new catalog policy is inferred.

## Authoring format versus runtime

Recommendation: start with readable, version-controlled declarative records and an explicit schema version. Keep source evidence near each rule, without repeating full course definitions inside every program. Compile these records into typed immutable structures, dense lookup indices, and precomputed candidate sets. The editable representation and runtime representation need not be identical.

Prefer a small tagged expression language over arbitrary executable callbacks or free-form strings. A compiler can then reject unsupported expressions, preserve their provenance, and translate the same semantics to audit and optimization. Opaque prose remains an unresolved record rather than executable policy.

## A Math minor requirement slice

This illustrates the owner's confirmed unused-option rule and the shared elective allocation set. It intentionally omits administrative/residency requirements and is not a full degree audit. `course:` IDs are illustrative edition-local identifiers, not a final persistent-ID scheme. `source:` references stand for evidence records whose URLs/owner decisions are recorded in the Math profile.

```json
{
  "id": "program:math-minor:2026-27",
  "credentialSubject": "subject:mathematics",
  "allocationScope": "scope:math-minor",
  "requirements": [
    {
      "id": "req:math-minor:calculus",
      "kind": "allOf",
      "children": [
        {"kind": "course", "courseId": "course:MATH-1300"},
        {"kind": "course", "courseId": "course:MATH-1350"}
      ],
      "evidence": ["source:math-minor-page"]
    },
    {
      "id": "req:math-minor:required-choice",
      "kind": "selectCourses",
      "pool": {"kind": "explicit", "courseIds": [
        "course:MATH-2500", "course:MATH-2550"
      ]},
      "minimumCourses": 1,
      "maximumAllocatedCourses": 1,
      "evidence": ["source:math-minor-page", "source:owner-unused-math-option"]
    },
    {
      "id": "req:math-minor:additional",
      "kind": "selectCourses",
      "poolId": "pool:math-minor:additional-reviewed",
      "minimumCredits": "6",
      "subsets": [
        {"predicate": {"upperDivision": true}, "minimumCredits": "3"}
      ],
      "excludeAllocationsTo": [
        "req:math-minor:calculus", "req:math-minor:required-choice"
      ],
      "evidence": ["source:math-minor-page", "source:owner-additional-electives"]
    }
  ]
}
```

`maximumAllocatedCourses: 1` limits use in that requirement, not whether the student may enroll in both alternatives. The additional pool needs its own reviewed eligibility definition; the placeholder does not invent a complete pool. It includes the unused MATH-2500/2550 alternative under the owner's explicit decision. Upper-division classification must come from validated course metadata, not parsing arbitrary nonnumeric codes.

Illustrative completed-course evidence: MATH-1300 (4), MATH-1350 (4), MATH-2500 (3), MATH-2550 (3), and an approved upper-division Math elective worth 3 credits. This is an allocation example; the anonymous elective is not a newly approved catalog course.

| Requirement | Allocated evidence | Result |
| --- | --- | --- |
| Calculus | 1300 + 1350 | Satisfied |
| Required alternative | 2500 | Satisfied |
| Additional elective minimum | 2550 + approved upper-division elective | 6 credits, satisfied |
| Upper-division subset of additional electives | Same upper-division elective | 3 of those 6, satisfied |

The additional and subset rows share one allocation set: no extra 3-credit requirement is created. Swapping the roles of 2500 and 2550 is another valid witness. Allocating 2500 to both the required choice and additional electives is invalid. A greedy allocator that always excludes both alternative codes from electives would incorrectly reject this case.

## Eligibility, allocations, and earned credits

Proposed eligibility edge: enrollment ID, requirement ID, maximum usable credits/count, and evidence. Proposed allocation edge: enrollment ID, requirement ID, selected credits/count, scope, and policy authorizing sharing.

The same enrollment can have allocations in two different programs and a gened when allowed. That changes fulfilled requirements, not earned credits. A counted-credit ledger keyed by accepted award/enrollment identity avoids summing the same credits once per allocation. Repeatable Special Topics need distinct enrollment identities even under one definition.

Separate course-count contribution from credit contribution. A zero-credit comprehensive exam can satisfy a mandatory requirement. A two-course requirement cannot be met by one high-credit course. A variable-credit enrollment uses its chosen allowed value; missing credits block authoritative numeric conclusions.

## Prerequisites and scoped timing

CHEM-3511 provides a confirmed conjunction:

```json
{
  "courseId": "course:CHEM-3511",
  "prerequisite": {
    "kind": "allOf",
    "children": [
      {"kind": "courseCompletion", "courseId": "course:CHEM-3500",
       "timing": "priorTerm", "minimumGradeNote": "C"},
      {"kind": "courseCompletion", "courseId": "course:CHEM-3501",
       "timing": "priorTerm", "minimumGradeNote": "C"}
    ]
  },
  "evidence": ["source:owner-chem3511-correction"]
}
```

This checks prior completion and displays the grade condition without student-grade verification. Other expressions need prior-or-same-term corequisites and immediately-preceding-term conditions. Timing is a property of a relationship, not a single global prerequisite flag.

For an owner-discussed OR between junior standing and chair permission, the audit should record the branch actually used. Sufficient standing satisfies it without a permission flag; otherwise assumed permission produces an outstanding-action flag. This generic example assigns no new condition to CHEM-3511 or another course.

## Solver compilation boundary

Proposed decision families:

- Enrollment presence and term assignment, keyed by instance rather than only course code.
- Allowed credit choice per variable-credit enrollment.
- Allocation selection, qualified by program/gened scope.
- Boolean truth variables for nested requirements and conditional branches.

Candidate closure must include requirement options and their prerequisites/corequisites. Pruning a course because it is not directly in a major pool can discard a necessary prerequisite or useful gened-sharing choice. Broad, unresolved pools must not be silently treated as empty or universal.

The compiler can express most choices using binary variables, integer sums, and implications. A solver adapter receives the compiled model; it never decides whether an internship is eligible or repairs a catalog typo. Preserve mappings from each generated constraint back to requirement and evidence IDs. Compilation of one unsupported node should return a located diagnostic rather than dropping that constraint.

## Separate result dimensions

Avoid one overloaded pass/fail field. Proposed result structure has independent fields for:

| Dimension | Illustrative values |
| --- | --- |
| Requirement fulfillment | satisfied / unmet / unresolved |
| Presentation severity | information / warning / error |
| Planning dependency | none / assumed permission / uncertain offering |
| Search termination | optimal / feasible / proven infeasible / unknown / invalid |
| Replacement analysis | equal-credit witness / proven extra-credit minimum / infeasible / unresolved |

These are proposed API values, not direct aliases for every solver's native status. Distinguish model infeasibility from unresolved source data and from a search timeout. A 128-credit shortfall can be unmet with warning severity while all selected program/gened requirements are satisfied.

## Schema-validation checklist for eventual implementation

Check ID uniqueness, references, expression field compatibility, credit units/options, subset linkage, pool eligibility, evidence links, and contradictory reviewed rules. Detect prerequisite cycles and report their exact expressions for review; cycles involving alternatives or permitted same-term corequisites require semantic analysis before labeling a plan impossible.

Use small exhaustive allocation cases as a correctness oracle for the compiler and auditor. Verify the Math unused-option example, two courses versus a credit minimum, gened limits, cross-program reuse, distinct topics, zero-credit requirements, conditional permission, and warning-only credit thresholds. These are proposed future tests, not a claim that they already exist or pass.

## Remaining design choices

- **Owner confirmed:** balance academic/non-exempt credits only. The mathematical measure of unevenness remains to be selected.
- What exactly can a user lock: a course, its term, its credit value, or its allocation? Existing proposals must not silently prescribe this.
- Can the upper-division capacity query change which minimum-credit alternatives are selected, in addition to rearranging their terms? Rearrangement is confirmed; this broader scope still needs clarification.
- Final serialization syntax, implementation language, worker packaging, and solver selection remain open until schema review and browser measurements.
