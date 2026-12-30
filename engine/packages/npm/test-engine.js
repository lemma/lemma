import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { Engine, initSync } from './dist/lemma.js';

initSync({ module: readFileSync(new URL('./dist/lemma_bg.wasm', import.meta.url)) });
const engine = new Engine();
assert.equal(engine.version, JSON.parse(readFileSync(new URL('./dist/package.json', import.meta.url))).version);

const clock = new Engine();
clock.load('spec invoice\nrule overdue: 2025-01-01 in past');
for (const [options, path, message] of [
  [{}, 'spec', 'Expected a spec name.'],
  [{ spec: 'invoice', explain_levels: 0 }, 'explain_levels', 'Expected a positive whole number.'],
  [{ spec: 'invoice', explain: 'yes' }, 'explain', 'Expected true or false.'],
  [{ spec: 'invoice', effective: 'missing' }, 'effective', 'Expected a selection date.'],
]) {
  assert.throws(() => clock.evaluate(options), errors => {
    assert.deepEqual(errors, [{
      code: 'invalid_argument', details: { path }, message,
      source: null, label: null, related: [], suggestions: [], help: null,
    }]);
    return true;
  });
}
for (const method of ['show', 'source']) {
  assert.throws(() => clock[method](null, 'invoice', 'missing'), ([error]) =>
    error.code === 'invalid_argument' && error.details.path === 'effective' && error.source === null);
}
const invoice = { spec: 'invoice', effective: '2026-01-01' };
for (const data of [undefined, { now: null }]) {
  assert.throws(
    () => clock.evaluate({ ...invoice, data }),
    ([error]) => error.code === 'invalid_argument' && error.details.path === 'now' && /required/.test(error.message),
  );
}
assert.deepEqual(clock.show(null, 'invoice').required, ['now']);
for (const [now, overdue] of [['2024-01-01', false], ['2025-01-02', true]]) {
  assert.equal(clock.evaluate({ ...invoice, data: { now } }).results.overdue.boolean, overdue);
}

const now = '2026-03-15';
const pricing = new Engine();
pricing.load(`spec pricing
data quantity: number
rule price: veto "Product discontinued"
rule total: quantity * price
rule unavailable: total is veto
rule recovered: total unless total is veto then 0`);
const pending = pricing.evaluate({ spec: 'pricing', data: { now } }).results;
assert.deepEqual(pending.total.open, []);
assert.deepEqual(pending.unavailable.open, ['quantity']);
assert.deepEqual(pending.unavailable.violations.map(v => [v.path, v.requirement]), [
  ['quantity', 'Present'], ['price', 'Stated'],
]);
assert.deepEqual(pending.recovered.violations, pending.unavailable.violations);
const settled = pricing.evaluate({ spec: 'pricing', data: { now, quantity: '2' } }).results;
assert.equal(settled.unavailable.boolean, true);
assert.equal(settled.recovered.number, '0');
assert.deepEqual(settled.recovered.violations, []);

const source = (label, line, column, endLine, endColumn) => ({
  label, start: { line, column }, end: { line: endLine, column: endColumn },
});
const editions = new Engine();
const label = 'eu/tax/rates.lemma';
editions.load([
  [label, 'book tax\n  spec rate 2026\nrule title: "é🚚"\n\nspec cost\nrule amount: 5'],
  ['archive/rates.lemma', 'book tax\nspec rate 2025\nrule amount: 2'],
]);
const tax = () => editions.specs().find(group => group.book === 'tax').specs;
assert.deepEqual(tax().map(v => [v.name, v.source]), [
  ['rate', source('archive/rates.lemma', 2, 1, 3, 15)],
  ['rate', source(label, 2, 3, 3, 17)],
  ['cost', source(label, 5, 1, 6, 15)],
]);
editions.update('tax', 'book tax\n\n spec rate 2026\nrule amount: 12', label);
assert.deepEqual(tax().map(v => v.source), [
  source('archive/rates.lemma', 2, 1, 3, 15), source(label, 3, 2, 4, 16),
]);
editions.free();

const named = new Engine();
named.load('spec Mortgage\ndata AnnualIncome: number\nrule MaximumLoan: annualincome * 4.5');
const mortgage = named.specs()[0].specs[0];
assert.equal(mortgage.name, 'mortgage');
assert.deepEqual(mortgage.declared, {
  name: 'Mortgage', data: { annualincome: 'AnnualIncome' }, rules: { maximumloan: 'MaximumLoan' },
});
named.free();

const zebra = { name: 'zebra', source: source('source-2.lemma', 1, 1, 2, 15) };
const alpha = { name: 'alpha', source: source('source-3.lemma', 1, 1, 2, 15) };
const ordered = new Engine();
ordered.load({ 'source-2.lemma': 'spec zebra\nrule amount: 1' });
ordered.load('spec alpha\nrule amount: 2');
ordered.update(null, 'spec zebra\nrule amount: 3', 'source-2.lemma');
assert.deepEqual(ordered.specs()[0].specs, [zebra, alpha]);
assert.equal(ordered.evaluate({ spec: 'alpha', data: { now } }).results.amount.number, '2');
assert.equal(ordered.evaluate({ spec: 'zebra', data: { now } }).results.amount.number, '3');
assert.throws(
  () => ordered.load([['rates.lemma', 'spec rate\nrule amount: 1'], ['rates.lemma', 'spec fee\nrule rate: 2']]),
  errors => errors.length === 1 && errors[0].code === 'duplicate_document'
    && errors[0].details.path === 'rates.lemma' && errors[0].source === null
    && errors[0].message === "Duplicate document label 'rates.lemma'.",
);
assert.deepEqual(ordered.specs()[0].specs, [zebra, alpha]);
ordered.load({ 'rates.lemma': 'spec rate\nrule amount: 1' });
assert.throws(
  () => ordered.load({ 'rates.lemma': 'spec fee\nrule rate: 2' }),
  errors => errors.length === 1 && errors[0].code === 'duplicate_document'
    && errors[0].message === "Duplicate document label 'rates.lemma'.",
);
assert.deepEqual(ordered.specs()[0].specs, [zebra, alpha, { name: 'rate', source: source('rates.lemma', 1, 1, 2, 15) }]);
ordered.free();

const payroll = 'spec payroll\ndata hours: number\nrule pay: hours * 20';
engine.load({ 'payroll.lemma': payroll });
const spec = 'payroll';
const effective = '2026-03-01';
const pay = hours => engine.evaluate({ spec, effective, rules: 'pay', data: { now, hours } }).results.pay;
for (const [options, code, path, suggestion] of [
  [{ rules: [] }, 'invalid_argument', 'rules'],
  [{ rules: ['pay', ' '] }, 'invalid_argument', 'rules.2'],
  [{ rule: 'pay' }, 'invalid_argument', 'rule'],
  [{ rules: 'pax' }, 'unknown_rule', 'pax', 'pay'],
  [{ data: { now, hourz: '3' } }, 'unknown_input', 'hourz', 'hours'],
  [{ data: { now, hours: '3', hourz: '3' } }, 'unknown_input', 'hourz'],
]) {
  assert.throws(() => engine.evaluate({ spec, effective, data: { now }, ...options }), ([issue]) =>
    issue.code === code && issue.details.path === path && (issue.details.suggestion ?? undefined) === suggestion);
}
assert.equal(pay('7.5').number, '150');
assert.throws(() => pay(true), ([issue]) =>
  issue.code === 'invalid_argument' && issue.details.path === 'hours'
    && issue.message.includes('number') && issue.message.includes('boolean `true`'));
assert.equal(pay(0n).number, '0');
assert.equal(pay(9007199254740993n).number, '180143985094819860');
assert.equal(pay('0.0000000000000000000000000001').number, '0.000000000000000000000000002');
assert.throws(() => pay(7.5), ([error]) => error.code === 'invalid_argument' && error.details.path === 'hours');
assert.deepEqual(engine.evaluate({ spec, effective, data: { now } }).results.pay.open, ['hours']);
const explained = engine.evaluate({ spec, effective, explain: true, data: { now, hours: '3' } });
assert.equal(explained.results.pay.number, '60');
assert.ok(explained.results.pay.explanation.graph.steps.length > 0);
assert.throws(() => engine.evaluate({ spec, effective, explain_levels: 1, data: { now } }), ([error]) => error.details.path === 'explain_levels' && /Enable explanations/.test(error.message));
assert.throws(() => engine.evaluate({ spec, effective, explain: true, explain_levels: 0, data: { now } }));
assert.deepEqual(
  engine.specs().find(group => group.book == null).specs.map(row => row.name),
  ['payroll'],
);
assert.equal(engine.source(null, spec, effective), engine.format(payroll));
assert.equal(engine.show(null, spec, effective).title, spec);

assert.throws(
  () => engine.load([['extra.lemma', 'spec extra\nrule amount: 1'], ['bad.lemma', 'spec bad\ndata hours:']]),
  errors => errors.length === 1 && errors[0].code === 'parsing' && errors[0].source.file === 'bad.lemma',
);
assert.throws(() => engine.show(null, 'extra', effective), ([error]) => error.code === 'unknown_spec');
assert.throws(() => engine.update(null, 'spec payroll\ndata hours:', 'payroll.lemma'),
  errors => errors.length === 1 && errors[0].code === 'parsing');
assert.equal(pay('7.5').number, '150');
engine.update(null, 'spec payroll\ndata hours: number\nrule pay: hours * 24', 'payroll.lemma');
assert.equal(pay('7.5').number, '180');

engine.load('spec shift\ndata hours: number\nspec week\nuses shift\ndata shifts: shift list\nrule total: shifts -> sum hours');
const week = engine.evaluate({
  spec: 'week', effective,
  data: { now, shifts: [{ hours: 2n }, { hours: '3.25' }] },
});
assert.equal(week.results.total.number, '5.25');
const diagnostics = engine.quality();
assert.ok(diagnostics.some(item => item.spec === 'payroll' && item.source.attribute === 'payroll.lemma'));
assert.throws(
  () => engine.load({ 'z.lemma': 'spec z\ndata x:', 'a.lemma': 'spec a\ndata y:' }),
  errors => {
    assert.deepEqual(errors.map(error => error.source.file), ['z.lemma', 'a.lemma']);
    return true;
  },
);
for (const value of [() => {}, Symbol('hours')]) {
  assert.throws(() => pay(value), ([error]) => error.code === 'invalid_argument' && error.details.path === 'hours');
}

const countries = readFileSync(new URL('../../tests/registry_fixtures/@iso/countries.lemma', import.meta.url), 'utf8');
const originalFetch = globalThis.fetch;
try {
  const id = '@iso/countries';
  let calls = 0;
  globalThis.fetch = async request => {
    calls++;
    assert.equal(request.url, 'https://lemmabase.com/@iso/countries.lemma');
    assert.equal(request.method, 'GET');
    assert.equal(request.signal.aborted, false);
    return new Response(countries);
  };
  await assert.rejects(engine.install('   '), errors => errors[0].code === 'registry');
  assert.equal(calls, 0);
  assert.deepEqual(await engine.install(id), { id, source: countries });
  assert.equal(calls, 1);
  assert.equal(engine.specs().some(group => group.book === id), false);
  globalThis.fetch = async () => new Response('book @iso/languages\nspec languages\ndata code: text');
  await assert.rejects(engine.install(id), errors => errors[0].details.registry_kind === 'other');
  globalThis.fetch = async () => new Response('spec partial\ndata name:');
  await assert.rejects(engine.install(id), errors => errors[0].code === 'parsing');
  for (const [status, kind] of [[404, 'not_found'], [403, 'unauthorized'], [500, 'server_error']]) {
    globalThis.fetch = async () => new Response(null, { status });
    await assert.rejects(engine.install(id), errors => errors[0].details.registry_kind === kind);
  }
  globalThis.fetch = async () => { throw new Error('connection refused'); };
  await assert.rejects(engine.install(id), errors => errors[0].details.registry_kind === 'network_error');
} finally {
  globalThis.fetch = originalFetch;
}
engine.free();

const fleet = new Engine();
fleet.load('spec van\ndata days: number\nrule cost: days * 95\nspec bicycle\ndata hours: number\nrule cost: hours * 5\nspec fleet\nuses van\nuses courier: bicycle\ndata vehicles: spec list -> options van, courier\nrule total: vehicles -> sum cost');
const quote = second => fleet.evaluate({ spec: 'fleet', data: { now, vehicles: [{ days: '5', spec: 'van' }, second] } }).results.total;
assert.deepEqual(quote({ spec: 'courier' }).open, ['vehicles.2.hours']);
assert.equal(quote({ spec: 'courier', hours: '4' }).number, '495');
fleet.free();
console.log('  ok  browser Engine loading, planning, exact inputs, rows, explanations, edits and registry');
