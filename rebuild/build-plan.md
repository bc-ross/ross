# Concrete build proposal

[Index](../REBUILD.md) · [Architecture evidence](./architecture-research.md) · [Schema examples](./schema-examples.md) · [Confirmed policy](./decisions.md)

Research recommendation, November 27, 2026. Implementation subsequently began with the [kernel and exhaustive oracle](../crates/ross-core/). The [solver lab](../solver-lab/) now uses pinned HiGHS 1.16.0 WASM under Node to compare the LP compiler against the oracle; this is not a production-scale or browser performance benchmark. Proposed module names below describe the target architecture, not existing modules unless linked.

## Recommended first stack to evaluate

Use Rust for domain types, validation, audit, and constraint compilation; compile the same core to native code for development and WASM for the browser. Use a TypeScript UI/worker adapter and initially evaluate HiGHS through highs-js as the optimization backend. Keep frontend framework selection separate: it does not decide catalog semantics or solver performance.

This is a proposed first evaluation path, not a final stack decision. The existing repository already uses Rust/serde. Local inspection found cargo, rustc, Node/npm, CMake, and the wasm32-unknown-unknown Rust target; emcc was not on PATH. Node reports v21.5.0; validate the chosen frontend tooling's supported runtime before scaffolding. No dependency versions have been selected.

The [highs-js maintainer documentation](https://github.com/lovasoa/highs-js) describes a single-threaded WASM build, sparse-model input, persistent models, and synchronous solving after asynchronous loading. A worker keeps that synchronous call away from the UI. The [wasm-bindgen worker example](https://rustwasm.github.io/docs/wasm-bindgen/examples/wasm-in-web-worker.html) supports the Rust/browser boundary. Neither source proves ROSS performance.

Retain CP-SAT as a benchmark candidate. Its Boolean modeling fits this problem, but [Google's install documentation](https://developers.google.com/optimization/install) does not supply a browser deployment recipe. Do not turn a custom CP-SAT browser port into a prerequisite for validating the catalog design. Do not infer that such a port is impossible.

## Module boundaries

| Proposed module | Owns | Must not own |
| --- | --- | --- |
| catalog-format | Versioned serialized records, typed IDs, source evidence, expression syntax | Student state or solver variables |
| catalog-compile | Reference validation, exact credits, resolved pools, dense indices, located diagnostics | Silent typo fixes or inferred rules |
| domain | Student history, accepted equivalents, course instances, terms, request, plan | UI rendering or native solver linkage |
| audit | Allocation-witness validation, condition evaluation, shortfalls, warning/error explanations | Treating eligibility as actual fulfillment |
| model-compile | Joint course/term/allocation constraints, source-to-constraint mapping | Reinterpreting academic policy |
| solver-adapter | Sparse model transfer, solve/query lifecycle, native-status translation | Defining program requirements |
| browser-worker | WASM ownership, revision checks, requests/results, cancellation boundary | Authoritative duplicate policy logic |
| UI | Student inputs, course movements, alternatives, audit presentation | Recomputing rules with ad hoc JavaScript |

Avoid a dependency on the current PyO3/FastAPI wrappers in the new domain core. Spreadsheet export and other optional outputs must not force native-only dependencies into the browser build. Share immutable catalog state within an engine instance; rebuild request-dependent state after student edits.

## Joint optimization formulation

Finite candidate instances i, future terms t, allowed credit options k, requirements r. Completed history is fixed evidence rather than a freely schedulable term. A candidate instance is not necessarily a course code: topic enrollments and repeatable study require distinct identity and reviewed bounds. Do not create unlimited interchangeable repeats from incomplete repeatability metadata.

For enumerable credit choices, use binary x[i,t,k] for an instance scheduled in term t at credit option k. Sum over t,k is its presence p[i], with p[i] at most one. Fixed credits give one option. Non-enumerable/unresolved credit specifications require reviewed handling, not guessed options. Integer scaling must preserve exact supported credits.

Use binary allocation a[i,r] only for eligible instance/requirement pairs, linked by a[i,r] <= p[i] for future instances. Fixed completed evidence has fixed presence. For variable credit contributions, introduce linked credit-choice allocation variables rather than multiplying two decision variables. Use the requirement's allowed contribution semantics; never infer fractional allocation permission from the mathematical model.

Core constraints:

- Sum academic selected credits per term <= the chosen academic maximum. Exempt instances contribute zero to this ceiling, but retain earned credits.
- Prior-only prerequisite: enrollment in term t implies an accepted prior completion or a qualifying planned completion before t. Corequisites permit <= t. Nested OR/AND nodes need truth variables and the correct implication direction; branch availability must not force optional courses into the plan.
- Required gened/program roots must be satisfied, subject to explicit confirmed substitutions. Allocation counts and credits operate on their scope's selected evidence, including subset distribution rules.
- Within-program required-course/elective exclusion and one-elective allocation limits apply independently for each program. Foundation and Skills/Perspectives limits are separate global policies.
- Offering, program restrictions, sequence progression, and conditional permission are explicit constraints/dependencies. The default assumption toggles change only the owner-authorized classes of assumptions.
- No 128-total-credit, 12-per-semester, or general 40-upper-division filler constraint in the compact-plan solve.

The above is a formulation sketch, not a complete encoding. Explain and validate every expression translation before accepting the optimizer's answer. Do not first select a minimum-credit set without terms and then assume scheduling that set is possible; joint selection, allocation, and scheduling preserve the real optimum under the horizon.

## Objective sequence

Stage 1 minimizes total additional earned credits across all future selected instances, including exempt courses. Academic-only treatment applies to balancing and load ceilings, not to the primary needed-credit objective. Completed credits are fixed and do not create optimization cost.

Stage 2 fixes the proven Stage 1 minimum and balances academic credits across the remaining future terms. Proposed first metric: minimize the highest academic term load, then minimize total absolute deviation from the mean academic load. Use linear auxiliary variables rather than a quadratic integer objective. This metric is a recommendation to review; the owner has confirmed academic-only balancing, not the precise metric. Different per-term maxima and student locks require evaluation before adopting it.

When total academic load is variable between equal-primary-credit alternatives, represent the mean algebraically rather than assume it is fixed. For T terms and academic loads L[t], deviations can use |T*L[t] - sum(L)|, avoiding division. Compare metrics on hand-readable examples before choosing one.

Zero-credit choices can leave many equally optimal plans. Require all zero-credit mandatory activities, but investigate a final preference against unnecessary optional enrollments rather than omit necessary zero-credit courses. No extra tie-break rule is adopted yet.

## Four distinct engine operations

1. **Audit a supplied plan:** validate its allocations, temporal conditions, academic limits, warning thresholds, and assumptions. Finding a valid allocation may itself require search; a validator can check a witness, but a failed greedy assignment cannot prove no valid allocation exists.
2. **Generate a compact plan:** joint optimization followed by academic-load balancing and independent witness audit.
3. **Analyze alternatives:** with proven minimum C, exclude the selected course/instance according to an explicit query scope and seek an equally cheap valid plan. Find a witness or retain unresolved status on timeout; do not call every catalog-eligible alternative equivalent.
4. **Check upper-division completion capacity:** search for a valid completion within the horizon and chosen maxima, allowing term rearrangement. Keep its hypothetical elective additions separate from the compact plan. Whether it may also change base course selections remains a flagged owner question.

Run alternatives on demand and cache by catalog revision, student/request revision, objective bound, and exclusion scope. Avoid solving one exclusion query for every catalog course on initial render. Persistent-model support may reduce setup costs, but does not guarantee reuse of the branch-and-bound search tree after edits.

## Browser flow and ownership

UI sends an immutable request snapshot to a worker. The worker loads catalog/core/solver once, validates the request, compiles sparse arrays, solves, decodes, and audits. Rust and Emscripten modules can have separate memories; do not assume a pointer from one is valid in the other. Begin with explicit owned array transfers/copies and measure before attempting shared-memory integration.

Every response includes request revision and catalog revision so stale answers cannot replace a newer edit. The worker owns and explicitly disposes persistent HiGHS models. The maintainer docs warn that JavaScript garbage collection does not free their native allocations. Repeated alternative queries need memory-lifetime verification. [highs-js model lifetime](https://github.com/lovasoa/highs-js#model-lifetime)

For first cancellation evaluation, terminate and recreate the worker when abandoning a synchronous solve; retain the last accepted plan in the UI. Consider callback deadlines for bounded solves. Ordinary worker messages do not interrupt its synchronous solver call. More refined cancellation can follow if benchmarked latency warrants it.

One local webapp may ship several static assets and two WASM modules. A literal single-file/offline deliverable has not been required or designed. No hosted optimization service is proposed for the core. AP conversion, Transferology, CLEP, Summer planning, and other explicit deferrals stay out of this first slice.

## First working slice and acceptance gates

First implementation target: a small reviewed Math minor fixture plus completed history, finite future terms, prerequisite evidence, a genuine alternate course choice, allocation output, academic-only balancing, and credit-threshold warnings. Include the confirmed unused MATH option. It is a model fixture, not a claim of whole-degree coverage.

Before expanding catalog coverage:

1. Prove allocation behavior against exhaustive enumeration on tiny cases, including cross-program reuse and gened limits. Ensure an invalid witness is rejected even when a solver reports feasible.
2. Establish native/browser parity for the same compiled model, including fractional credits, zero-credit requirements, and infeasible cases.
3. Demonstrate one valid equal-credit replacement, one replacement with a proven increase, and a timeout reported as unresolved.
4. Demonstrate upper-division capacity becoming possible after rearrangement, with warning-only base shortfall and no silently inserted filler.
5. Measure repeated edits/queries for startup, solve time, proof gap, memory growth, stale-result rejection, and cancellation. Report real measurements before selecting HiGHS permanently.

Next slices: reduced/full gened allocation; multiple programs; conditional permissions and uncertain offerings; repeated topics and music sequences. No fixture with unresolved catalog rules should be advertised as an authoritative full-program implementation.

## Decisions still needed, without blocking this proposal

- UI lock semantics and upper-division completion's freedom to change course choices.
- Final balancing formula; proposed metrics above need review against examples.
- Stable ID migration strategy across editions and exact authored pool syntax.
- Browser support/performance goals and whether offline availability is a launch requirement.

These are explicit design questions. They do not authorize invented academic rules, and none requires another round of permission before completing the research specification.
