# Architecture and optimizer research

[Index](../REBUILD.md) · [Model](./data-model.md) · [Owner decisions](./decisions.md)

Initial research, November 27, 2026. Everything below is a design proposal unless linked as an owner decision. Implementation subsequently began in the [root workspace](../Cargo.toml): see [current implementation status](../README.md). No browser solver benchmark has been performed.

## Recommended domain structure

Use a versioned, declarative catalog, compiled to a validated immutable in-memory representation. Keep course and requirement IDs independent of display codes and suggested semesters. Separate five objects: catalog, student history, planning request, generated plan, and audit evidence. A plan references the catalog rather than owning a cloned catalog.

The critical structure is an allocation graph: enrollment/evidence -> requirement -> program or gened context. Eligibility says a course could count; an allocation says it actually counts. The graph enforces the one-elective-per-course rule within a program, excludes that program's required courses from its elective use, and permits the confirmed cross-program reuse. Gened Foundation and Skills/Perspectives allocations have their own global limits. Earned credits are counted from enrollments once, not summed from allocation edges.

Author pools and logical expressions, not complete combinations. A choice between two lab-plus-lecture bundles is an AnyOf containing two AllOf nodes. A credit minimum plus an upper-division subset operates on the same allocation set. Keep course identity, repeatable topic/enrollment identity, and instrument/ensemble sequence identity distinct.

Represent credit values exactly. Proposed approach: preserve decimal input losslessly, validate allowed credit increments, and compile to integer units using a scale derived from supported values. Do not choose a hardcoded half-credit increment or round unknown values. Missing credits remain unresolved, never zero. CP-SAT requires integer coefficients; this scaling follows its documented interface rather than an academic rule. [CP-SAT documentation](https://developers.google.com/optimization/cp/cp_solver)

Every interpreted rule needs evidence and a review state. Store catalog wording and owner correction separately with an explicit superseding relationship. Unknown rules must produce unresolved audit results; permissive permission/offering defaults are specific owner decisions, not general unknown-rule bypasses.

## Worked allocation cases

| Case | Required representation / result |
| --- | --- |
| One course eligible for two electives in one major | Two candidate edges; at most one selected |
| Same course eligible in two different majors and a gened | Separate program allocations and eligible gened allocation; earned credits still counted once |
| Required course plus elective within the same major | Required allocation excludes elective use in that major |
| Two Special Topics enrollments share a course code | Distinct enrollment IDs; do not collapse them into one selected-course Boolean |
| Reduced Natural World | One eligible course; preserve any individual course lab condition |
| Junior beginning flute | First flute sequence course, independent of class standing |
| AP award produces a lecture and lab | One award with multiple equivalent-course outputs; preserve awarded credit accounting, avoid duplicating the award |

These examples are schema acceptance cases, not newly invented catalog options.

## Audit and solve contracts

Proposed audit output: requirement ID, status (satisfied/unmet/unresolved), selected allocations, shortfall, rule evidence, and outstanding actions. Keep severity separate from status: below 128 credits is unmet with a warning, while a missing mandatory gened prevents a complete core plan. Grade notes remain unverified because student grades are outside scope.

Proposed solve output: feasible plan, audit, objective value, best bound where available, termination reason, optimality status, and dependencies on permission/offering assumptions. A time limit does not prove infeasibility or optimality. Independently audit solver output against the same normalized policy definitions; compare compiler and audit results using small exhaustive examples during eventual implementation.

Minimum credits and balancing should be lexicographic: first prove the minimum additional credits C; then constrain additional credits to C and balance terms. Avoid arbitrary weighted sums that could exchange extra credits for better balance. If the first stage is only feasible, describe the result as best found and do not claim minimum-credit certainty. Owner confirms balancing uses academic/non-exempt credits only; exempt credits do not affect the balancing objective. The exact mathematical measure of unevenness remains a design choice.

For equal-credit alternatives, fix the proven minimum C, forbid the selected enrollment/course choice under investigation, and solve again. A feasible witness proves an equal-credit alternative; a proven infeasible result excludes such an alternative within the model. To quantify an unavoidable increase, reoptimize without fixing C. A timeout remains unresolved. Show changed bundles/allocations, not just an isolated replacement list. The precise scope of user locks and attempt-level versus course-level exclusion needs a UI contract.

Upper-division capacity is a separate completion query that may rearrange future courses. Respect the selected horizon, actual offerings, prerequisites, credit sizes, exemptions, and chosen academic maxima. Do not insert its hypothetical electives into the compact base plan automatically. If fixed course choices fail but alternative minimum-credit choices might permit completion, that is a distinct search question; do not declare global impossibility from one fixed selection.

## Solver shortlist

| Candidate | Evidence | Assessment for ROSS / remaining proof |
| --- | --- | --- |
| CP-SAT | Official docs support integer models and distinguish optimal, feasible, infeasible, invalid, and unknown results. Google's guidance favors it for Boolean-heavy models. | Strong modeling candidate for course/term/allocation decisions. Existing native use does not prove a maintainable browser build; establish that separately. |
| HiGHS MIP | Upstream supports mixed-integer linear optimization under MIT; highs-js documents a browser WASM build and persistent model API. | Concrete browser route worth benchmarking. Encode logical requirements with bounded Boolean/integer linear constraints; measure model size and relaxation quality. No performance winner established. |
| Custom search | No implementation investigated in this pass. | Useful later as a tiny exhaustive correctness oracle. Do not start with a new production optimizer without evidence mature solvers fail. |

Sources: [Google solver-selection guidance](https://developers.google.com/optimization/mip), [CP-SAT](https://developers.google.com/optimization/cp/cp_solver), [HiGHS upstream](https://highs.dev/), [highs-js maintainer documentation](https://github.com/lovasoa/highs-js).

Keep a solver-independent domain model and an adapter/compiler boundary. This does not require inventing a universal solver framework: implement only the operations needed by confirmed rules. Preserve mappings from generated variables/constraints back to source requirements for explanations.

## Browser architecture

Proposed deployment: one webapp with a UI, catalog assets, and local optimization in a dedicated worker. A single webapp need not imply one physical WASM binary. Rust domain/audit code via wasm-bindgen and a HiGHS Emscripten module could coexist behind worker messages, but compatibility and data-transfer overhead need measurement. A unified native/WASM build is another route to evaluate, not a foregone choice.

The wasm-bindgen project provides a [WASM-in-worker example](https://rustwasm.github.io/docs/wasm-bindgen/examples/wasm-in-web-worker.html). Emscripten pthread builds require SharedArrayBuffer availability and appropriate COOP/COEP headers; worker isolation alone does not supply pthread support. Start browser feasibility evaluation with a single solver thread, then measure whether multithreading justifies deployment requirements. [Emscripten pthread documentation](https://emscripten.org/docs/porting/pthreads.html)

Proposed worker protocol: request ID, catalog revision, student/request revision, operation, payload; responses carry matching revisions, progress or result, and termination status. Discard stale results after edits. Investigate cancellation explicitly: an ordinary worker message cannot interrupt a synchronous solve already running in that worker. Worker termination/recreation is a possible coarse mechanism; native callback or shared-memory cancellation depends on the chosen build.

## Concrete evaluation sequence

1. Review a small declarative schema slice against real Math, Chemistry, Music, and reduced-transfer cases. Include unresolved evidence rather than guessed fixes.
2. Specify audit outputs and hand-check allocations before adding optimization.
3. Compile the same small verified cases to CP-SAT and HiGHS, if browser build feasibility permits. Do not compare different requirement semantics.
4. Benchmark initial minimum-credit solve, balancing, repeated equal-credit exclusion queries, and upper-division completion. Include continuing students, multiple majors/minors, variable credits, topic repeats, and conditional permission.
5. Measure cold startup/download, peak memory, first feasible latency, proof latency/gap, cancellation, and browser compatibility. Record exact versions, settings, hardware, and fixtures. Native timing alone does not decide browser performance.

Worked deliverable: [schema examples and expected allocations](./schema-examples.md). The next research pass adds a [concrete build proposal](./build-plan.md) with module boundaries, a joint optimization formulation, browser ownership, and implementation acceptance gates. Implementation remains separate from this research pass.


## General MIP formulation improvements: 2026-11-28

The full fixed-credit candidate universe for Mathematics minor + Chemistry BA + Biochemistry BA with geneds and normalized course rules exposed repeated identical enrollment/standing conditions. The baseline LP was 33,713,666 bytes, compiled in about 24 seconds, and timed out without an incumbent. These are local measurements, not cross-machine promises.

The MIP compiler now structurally shares identical residual conditions within each compiled model. The key includes the full condition, course indices and semester windows; different contexts are not conflated. Standing upper bounds now use min(total available academic candidate credits, prior-term academic capacity) plus available exempt credits. Accepted credits are handled separately as before; exempt credits still contribute to standing above academic capacity. Both transformations apply to every model and preserve feasible schedules and objective ordering. No courses, branches or programs are removed.

After both changes the same benchmark LP was 6,996,864 bytes and compiled in about 2.8 seconds. HiGHS proved 122 additional credits optimal in the first stage and peak academic load 16 optimal in the second stage; the final deviation stage returned an audited incumbent but timed out without proving optimality. The UI conservatively labels the full result unproven. These statements concern connected prototype rules only, not a completed degree audit.

Run `node qa-web/benchmark.mjs` to reproduce this case. This script is a test harness only; production solving contains no special handling of this combination. Rust workspace tests, the new shared-condition and standing-bound tests, all 26 browser/WASM QA tests, and Clippy pass.
