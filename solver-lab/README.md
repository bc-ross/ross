# HiGHS WASM correctness lab

Run `npm ci --ignore-scripts` once, then `npm test` from the root. Requires Rust and Node. The lab builds the Rust example bridge offline and loads the exact npm-locked HiGHS 1.16.0 WASM package locally; there is no solver service.

The Rust bridge creates 37 named edge cases plus 40 deterministic synthetic cases. Three additional exclusion queries distinguish equal-credit alternatives, increased minimum credits, and infeasibility. All 80 comparisons check feasibility against exhaustive search. Feasible cases compare minimum additional credits, minimum academic peak at that credit optimum, and minimum deviation with both previous optima fixed. Each final solver witness is strictly decoded and audited in Rust. Added cases cover gened allocation limits, lab/prefix distributions, nested conditions, conditional permission, course-specific gened completion, Core substitutions, course credit exclusions, and same-language progression.

The compiled models cover the same narrow requirement model as the oracle. Synthetic fixture values are not imported catalog facts. The Math case is an isolated requirement allocation example, not a complete minor audit. The solver lab is testing infrastructure, not the production worker/API.

Every solve has a 10-second limit and requires an actual Optimal or Infeasible status as appropriate. Any other status fails the comparison; it is not silently relabeled as an optimum or infeasibility. HiGHS MIP gaps are set to zero for this small exact-integer fixture suite. LP coefficients use the core's integer credit units. Missing, nonfinite, or nonbinary returned decision values are errors; domain validity is checked separately.

Test durations include process startup, serialization, oracle calls, compilation, and three solver calls. They are not production performance benchmarks. Node execution of a WASM solver does not establish browser compatibility or UI responsiveness. Actual browser bindings and worker tests remain next steps.
