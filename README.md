# ROSS

Rebuilding a browser-based course planner around reviewed academic rules and minimum-additional-credit schedules.

- [Research index](./REBUILD.md)
- [Authoritative owner decisions](./rebuild/decisions.md)
- [Architecture and build proposal](./rebuild/build-plan.md)
- [New Rust core](./crates/ross-core/)

## Development

Run from the repository root:

```sh
cargo test --workspace --offline
cargo clippy --workspace --all-targets --offline -- -D warnings
cargo build --workspace --target wasm32-unknown-unknown --offline
npm ci --ignore-scripts
npm test
```

The Rust library has no runtime dependencies; its test bridge uses serde_json. The solver lab pins HiGHS WASM through npm and compares it with the tiny exhaustive correctness oracle. Install dependencies once; subsequent Rust checks can run offline. The former app remains in its original locations as migration reference; the root Rust workspace is the rebuild's entry point.

## Current implemented slice

Fixed-credit course instances, completed history, reviewed offering terms, prior-only prerequisites, prior-or-same-term corequisites, per-term academic maxima, scoped allocation, credit/course/upper-subset minimums, a tiny joint exhaustive optimizer, an LP-format MIP compiler, strict result decoding/audit, and warning-only credit thresholds. The Node solver lab runs HiGHS WASM through minimum-credit, academic-peak, and deviation stages and compares all three objective values with the oracle. Peak/deviation is an experimental balancing metric pending review.

Not implemented yet: a full catalog importer/schema, arbitrary nested requirements, gened allocation policies, source/transfer policy evaluation, standing/permission logic, variable credits, full repeat policies, upper-division capacity query, production solver orchestration, or browser UI. The Rust core can be compiled to WASM; JavaScript bindings are a later step. HiGHS WASM currently runs in Node tests, not a tested browser integration. Do not treat this slice as an authoritative degree audit.
