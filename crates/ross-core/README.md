# First implementation slice

[Project commands and scope](../../README.md) · [Build design](../../rebuild/build-plan.md)

The library contains typed course instances, a small requirement representation, an independent allocation/schedule witness checker, credit warnings, a joint exhaustive reference optimizer, an LP-format MIP compiler, and strict result decoding. There are no runtime dependencies. A dev-only serde_json dependency supports the test bridge.

The requirement slice allows each instance at most one allocation within a program scope. It is intentionally limited to disjoint required/elective selections like the Math fixture; it is not a complete encoding of every possible overlapping requirement within a program. Gened allocation must use its own policy implementation later, not this program-scope restriction.

The oracle accepts at most eight instances, eight requirements, and four future terms; exhaustive complexity can still be large within those limits. Use tiny fixtures only. It has no time limit or cancellation API. Successful completion proves its answer only for this restricted input model. Peak then absolute-deviation balancing is experimental; academic-only balancing is confirmed policy.

Fixed credit values are integer units supplied under a common caller-validated scale. The library does not yet import or scale decimal catalog values. A course's completed flag represents accepted evidence; detailed source tags, term history, and transfer-pathway selection belong in later domain work. No unknown catalog value is imported as zero.

## Validation performed

- Rust integration tests cover domain/oracle behavior, malformed solver witnesses, source coverage, gened policies, transfer selection, nested conditions, and reviewed program slices.
- 65 HiGHS WASM comparisons under Node match exhaustive feasibility and all three lexicographic objective values; every feasible final plan is decoded and independently audited.
- Clippy passed with warnings denied.
- The workspace compiled for `wasm32-unknown-unknown`.

These checks establish this kernel's native behavior, WASM compilability, and agreement of HiGHS WASM with the tiny oracle under Node. They do not establish browser bindings, browser execution, large-model performance, full-program correctness, or upper-division completion capacity.

Next: expand reviewed catalog/audit semantics and introduce browser bindings/worker orchestration. The compiler currently shares the restricted program-scope semantics described above. Explicitly deferred extensions remain deferred.
