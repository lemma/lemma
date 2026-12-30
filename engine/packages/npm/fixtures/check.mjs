import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync, unlinkSync, writeFileSync } from 'node:fs';
import { Engine, initSync } from '../dist/lemma.js';

initSync({ module: readFileSync(new URL('../dist/lemma_bg.wasm', import.meta.url)) });
const engine = new Engine();
const statements = ["import type * as API from '../dist/lemma.js';"];
function capture(type, value) {
  // Check literal discriminants and required fields against actual Wasm responses.
  statements.push('(' + JSON.stringify(value) + ') satisfies API.' + type + ';');
  return value;
}

const effective = '2026';
const now = '2026-03-15';
const spec = 'coffee_order';
engine.load({ 'orders.lemma': `spec menu_item
data drink: text
spec coffee_order 2025
uses menu_item
data menu: menu_item list
  -> key drink
rule selected: menu -> last` });
engine.load(`spec fares
data money: measure
  -> unit eur: 1.00
data fares: money list
rule high_fares: fares -> where >= 100 eur`);
const show = capture('Show', engine.show(null, spec, effective));
assert.equal(show.title, spec);
assert.deepEqual(show.properties.menu['x-lemma-type'], {
  kind: 'list', element: { kind: 'instance' }, key: { fields: ['drink'] },
});
assert.deepEqual(show.$defs.LemmaRow_menu_item.properties.drink['x-lemma-needed-by-rules'], []);
assert.deepEqual(show['x-lemma-row-field-needed-by-rules'].LemmaRow_menu_item.drink.length > 0, true);
const reply = capture('Response', engine.evaluate({
  spec, effective, explain: true, data: { now, menu: [{ drink: 'espresso' }, { drink: 'latte' }] },
}));
const selected = reply.results.selected;
assert.deepEqual(selected.row, { instance: 'menu.2', spec: 'menu_item', index: 0 });
assert.equal(reply.rows[selected.row.index].data.drink.result.text, 'latte');
assert.equal(selected.explanation.graph.steps.at(-1).op, 'last');
capture('Show', engine.show(null, 'fares', effective));
const fares = capture('Response', engine.run({
  spec: 'fares', effective, data: { now, fares: ['89 eur', '120 eur'] },
}));
assert.deepEqual(fares.results.high_fares.list.map(item => item.result), ['120 eur']);
assert.deepEqual(fares.results.high_fares.list[0].value.value[0], {
  negative: false, numerator: '120', denominator: '1',
});

const source = 'spec payroll\ndata hours: number\nrule pay: hours * 20';
engine.load([['payroll.lemma', source]]);
capture('Show', engine.show(null, 'payroll', effective));
const missing = capture('Response', engine.evaluate({ spec: 'payroll', effective, explain: true, data: { now } }));
assert.deepEqual(missing.results.pay.open, ['hours']);
assert.equal(missing.results.pay.violations[0].requirement, 'Present');
const paid = capture('Response', engine.evaluate({ spec: 'payroll', effective, data: { now, hours: '7.5' } }));
assert.equal(paid.results.pay.number, '150');
assert.ok(capture('Recommendation[]', engine.quality()).some(item => item.spec === 'payroll'));
assert.throws(() => engine.update(null, 'spec payroll\ndata hours:', 'payroll.lemma'), errors => {
  capture('Diagnostic[]', errors);
  assert.equal(errors.length, 1);
  assert.equal(errors[0].code, 'parsing');
  assert.equal(errors[0].source.file, 'payroll.lemma');
  return true;
});

assert.throws(() => engine.load('spec ' + 'a'.repeat(257) + '\nrule rate: 3'), errors => {
  capture('Diagnostic[]', errors);
  assert.equal(errors.length, 1);
  assert.equal(errors[0].code, 'resource_limit');
  assert.equal(errors[0].details.limit_name, 'max_spec_name_length');
  assert.equal(errors[0].details.limit_value, '256 characters');
  assert.equal(errors[0].details.actual_value, '257 characters');
  return true;
});

const id = '@iso/countries';
const bundle = readFileSync(new URL('../../../tests/registry_fixtures/@iso/countries.lemma', import.meta.url), 'utf8');
const fetch = globalThis.fetch;
try {
  globalThis.fetch = async request => {
    assert.equal(request.url, 'https://lemmabase.com/@iso/countries.lemma');
    return new Response(bundle);
  };
  const installed = capture('BookInstallResult', await engine.install(id));
  assert.deepEqual(installed, { id, source: bundle });
  engine.load([[installed.id, installed.source]]);
} finally {
  globalThis.fetch = fetch;
}
const catalog = capture('Book[]', engine.specs());
assert.deepEqual(catalog.find(group => group.book === id).specs, [{
  name: 'alpha2',
  source: { label: id, start: { line: 3, column: 1 }, end: { line: 7, column: 17 } },
}]);
const version = catalog.find(group => !group.book).specs.find(item => item.name === spec);
assert.equal(version.effective_from, '2025');
assert.equal(version.effective_from, show['x-lemma-effective-from']);
engine.free();

const generated = new URL('./payloads-' + process.pid + '.ts', import.meta.url);
writeFileSync(generated, statements.join('\n'), { flag: 'wx' });
try {
  execFileSync('tsc', ['--noEmit', '-p', 'tsconfig.fixtures.json'], { stdio: 'inherit' });
} finally {
  unlinkSync(generated);
}
