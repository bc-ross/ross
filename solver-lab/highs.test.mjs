import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import loadHighs from 'highs';

const root = fileURLToPath(new URL('../', import.meta.url));
const build = spawnSync('cargo', ['build', '--example', 'solver_bridge', '--offline'],
  { cwd: root, encoding: 'utf8', timeout: 120000 });
assert.equal(build.status, 0, build.stderr);
const executable = new URL(`../target/debug/examples/solver_bridge${process.platform === 'win32' ? '.exe' : ''}`, import.meta.url);
function bridge(input) {
  const result = spawnSync(fileURLToPath(executable), [], {
    cwd: root, input: JSON.stringify(input), encoding: 'utf8', timeout: 30000,
  });
  assert.equal(result.status, 0, result.stderr || result.error?.message);
  return JSON.parse(result.stdout);
}

const highs = await loadHighs();
const names = bridge({ op: 'list' });
const options = { output_flag: false, mip_rel_gap: 0, mip_abs_gap: 0, time_limit: 10 };

function compare(name, excluded = []) {
  const query = { case: name, excluded };
  const initial = bridge(query);
  let result = highs.solve(initial.lp, options);
  if (initial.expected === null) {
    assert.equal(result.Status, 'Infeasible');
    return;
  }
  assert.equal(result.Status, 'Optimal');
  const credits = result.ObjectiveValue;
  assert.ok(Math.abs(credits - initial.expected[0]) < 1e-6);
  result = highs.solve(bridge({ ...query, stage: 'peak', credits }).lp, options);
  assert.equal(result.Status, 'Optimal');
  const peak = result.ObjectiveValue;
  assert.ok(Math.abs(peak - initial.expected[1]) < 1e-6);
  result = highs.solve(bridge({ ...query, stage: 'deviation', credits, peak }).lp, options);
  assert.equal(result.Status, 'Optimal');
  assert.ok(Math.abs(result.ObjectiveValue - initial.expected[2]) < 1e-6);
  const values = Object.fromEntries(Object.entries(result.Columns).map(([key, value]) => [key, value.Primal]));
  assert.equal(bridge({ ...query, op: 'audit', values }).valid, true);
}

for (const name of names) test(`HiGHS matches exhaustive oracle: ${name}`, () => compare(name));
for (const excluded of [[0], [0, 1], [0, 1, 2]]) {
  test(`replacement exclusion ${excluded.join(',')}`, () => compare('replacement', excluded));
}
