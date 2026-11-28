# ROSS

Rebuilding a browser-based course planner around reviewed academic rules and minimum-additional-credit schedules.

- [Research index](./REBUILD.md)
- [Authoritative owner decisions](./rebuild/decisions.md)
- [Architecture and build proposal](./rebuild/build-plan.md)
- [New Rust core](./crates/ross-core/)
- [Incomplete browser QA workbench](./qa-web/README.md) — run `npm run qa:build`, then `npm run qa`; open http://127.0.0.1:4173. Catalog expansion is paused for QA/QC.
- [Catalog evidence and executable coverage](./catalog/README.md)

## Development

Run from the repository root:

```sh
cargo test --workspace --offline
cargo clippy --workspace --all-targets --offline -- -D warnings
cargo build --workspace --target wasm32-unknown-unknown --offline
npm ci --ignore-scripts
npm test
```

The Rust library uses serde/serde_json for the declarative catalog and test bridge. The solver lab pins HiGHS WASM through npm and compares it with the tiny exhaustive correctness oracle. Install dependencies once; subsequent Rust checks can run offline. The former app remains in its original locations as migration reference; the root Rust workspace is the rebuild's entry point.

## Current implemented slice

Fixed-credit course instances, completed history, reviewed offering terms, prior-only prerequisites, prior-or-same-term corequisites, per-term academic maxima, scoped allocation, credit/course/upper-subset minimums, a tiny joint exhaustive optimizer, an LP-format MIP compiler, strict result decoding/audit, and warning-only credit thresholds. The Node solver lab runs HiGHS WASM through minimum-credit, academic-peak, and deviation stages and compares all three objective values with the oracle. Peak/deviation is an experimental balancing metric pending review.

Added since the first slice: nested course conditions, scoped permission assumptions, explicit allocation limits/distributions, full/reduced Foundation and Skills builders, 531 source-backed gened memberships, the reduced-transfer eligibility trigger, and ten reviewed program course-selection slices. See [catalog coverage](./catalog/README.md) for exact scope.

Core now includes the five course-based components, Core/Foundation allocation exclusions, the philosophy credit exclusion, and a separate language competency builder. Accepted first-semester courses satisfy their existing prerequisites; different first-semester languages do not combine to satisfy second-semester competence. Approved proficiency evidence is retained separately and creates no credits.

Not implemented yet: a complete reviewed executable catalog, all program requirements, whole-student Core/proficiency orchestration, automated standing computation, variable credits, full repeat policies, upper-division capacity query, production solver orchestration, or browser UI. The Rust core can be compiled to WASM; JavaScript bindings are a later step. HiGHS WASM currently runs in Node tests, not a tested browser integration. Do not treat this slice as an authoritative full-degree audit.
