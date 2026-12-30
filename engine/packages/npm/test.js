#!/usr/bin/env node
/**
 * Node: initSync + Engine. Browser: init + Engine.
 */

import { deepStrictEqual, throws } from 'node:assert/strict';
import { readFileSync, existsSync } from 'fs';
import { join, dirname, resolve } from 'path';
import { fileURLToPath, pathToFileURL } from 'url';

const __dirname = dirname(fileURLToPath(import.meta.url));
const DIST_PATH = join(__dirname, 'dist');

function assert(cond, msg) {
  if (!cond) throw new Error(msg || 'assertion failed');
}

function ruleNumber(rr) {
  if (!rr || rr.number == null) return null;
  return Number(rr.number);
}

function rational(numerator, denominator = '1') {
  return { negative: false, numerator, denominator };
}

// The moment of every calculation in these tests.
const now = '2026-03-15';

function runEx(engine, spec, rules, data, effective, explain = false) {
  try {
    return engine.evaluate({
      spec,
      data: { now, ...data },
      rules: rules ?? undefined,
      effective: effective ?? undefined,
      explain,
    });
  } catch (e) {
    throw new Error(formatReject(e));
  }
}

const errorVariants = JSON.parse(readFileSync(join(__dirname, '../../schemas/api.v1.json'), 'utf8')).$defs.Error.allOf[1].oneOf;
const ERROR_CODES = new Set(errorVariants.flatMap(({ properties: { code } }) => code.enum ?? [code.const]));

function assertEngineError(e) {
  assert(e && typeof e === 'object' && !Array.isArray(e), 'EngineError must be plain object');
  assert(ERROR_CODES.has(e.code), `code must be known, got: ${e.code}`);
  assert(typeof e.message === 'string', 'message must be string');
  assert(Array.isArray(e.related) && Array.isArray(e.suggestions));
  assert(e.help === null || typeof e.help === 'string');
  assert(e.source === null || (e.source && typeof e.source === 'object'), 'source object|null');
}

function formatReject(e) {
  if (Array.isArray(e)) {
    return e.map((it) => (it && it.message) ? it.message : String(it)).join('\n');
  }
  if (e && typeof e === 'object' && typeof e.message === 'string') return e.message;
  return String(e);
}

function assertResponseShape(resp, specName) {
  assert(resp && typeof resp === 'object', 'run() must return object');
  assert(resp.spec === specName, `spec want ${specName}, got ${resp.spec}`);
  assert(typeof resp.effective === 'string', 'effective must be string');
  assert(
    resp.results && typeof resp.results === 'object' && !Array.isArray(resp.results),
    'results must be plain object'
  );
  assert(!Object.prototype.hasOwnProperty.call(resp, 'data'), 'top-level data must be absent');
  for (const [ruleName, rule] of Object.entries(resp.results)) {
    assert(rule && typeof rule === 'object' && !Array.isArray(rule), `results.${ruleName} must be object`);
    assert(
      (rule.required === null || Array.isArray(rule.required)) && Array.isArray(rule.open) && rule.open.every((k) => typeof k === 'string'),
      `results.${ruleName}.open must be string[]`
    );
  }
}

async function case_(name, fn) {
  const t0 = performance.now();
  try {
    await fn();
    console.log(`  ok  ${name} (${(performance.now() - t0).toFixed(1)}ms)`);
  } catch (e) {
    console.error(`  FAIL ${name}:`, e.message || e);
    throw e;
  }
}

function flattenListGroups(groups) {
  const out = [];
  for (const g of groups) {
    const book = g.book;
    for (const lemmaSpec of g.specs) {
      out.push({ ...lemmaSpec, book });
    }
  }
  return out;
}

function specNames(listGroups) {
  return flattenListGroups(listGroups)
    .map((e) => e && e.name)
    .filter(Boolean);
}

function failTest(err) {
  if (err?.message) {
    console.error(err.message);
  }
  console.error('\nRebuild: node engine/packages/npm/build.js');
  process.exit(1);
}

export async function test() {
  console.log('Lemma package tests\n');

  try {
  if (!existsSync(join(DIST_PATH, 'lemma.js'))) {
    throw new Error('dist/ missing. Run: node engine/packages/npm/build.js');
  }

  const importRegex = /from\s+['"](\.[^'"]+)['"]/g;
  const pkgJson = JSON.parse(readFileSync(join(DIST_PATH, 'package.json'), 'utf-8'));
  const publishedFiles = pkgJson.files || [];
  for (const entry of ['lemma.js', 'lsp.js']) {
    const src = readFileSync(join(DIST_PATH, entry), 'utf-8');
    let match;
    importRegex.lastIndex = 0;
    while ((match = importRegex.exec(src)) !== null) {
      const target = join(DIST_PATH, match[1]);
      if (!existsSync(target)) {
        throw new Error(`${entry} imports '${match[1]}' but file missing`);
      }
      const rel = match[1].replace(/^\.\//, '');
      if (!publishedFiles.some((f) => rel === f || rel.startsWith(f + '/'))) {
        throw new Error(`${entry}: '${match[1]}' not in package.json files`);
      }
    }
  }
  for (const entry of publishedFiles) {
    if (!existsSync(join(DIST_PATH, entry))) {
      throw new Error(`package.json lists "${entry}" but missing in dist/`);
    }
  }
  console.log('  ok  package graph (imports + npm files)\n');

  await import('./test-lsp.js');
  const { initSync, Engine } = await import(join(DIST_PATH, 'lemma.js'));
  initSync({ module: readFileSync(join(DIST_PATH, 'lemma_bg.wasm')) });
  console.log('  ok  initSync + Engine\n');

  const engine = new Engine();
  let passed = 0;
  let failed = 0;

  const run = async (title, fn) => {
    try {
      await case_(title, fn);
      passed++;
    } catch (error) {
      console.error(error);
      failed++;
    }
  };

    await run('Engine.version is semver of loaded WASM', () => {
      assert(typeof engine.version === 'string', 'version must be string');
      assert(/^\d+\.\d+\.\d+/.test(engine.version), `version must be semver, got ${engine.version}`);
      const other = new Engine();
      assert(other.version === engine.version, 'version stable across Engine instances');
    });

    await run('spec names admit 256 characters and reject 257 with a located limit', () => {
      const fresh = new Engine();
      const name = 'a'.repeat(256);
      const source = (spec) => `spec ${spec}\nrule rate: 3`;
      fresh.load(source(name));
      throws(() => fresh.load({ 'rate.lemma': source(name + 'b') }), (errors) => {
        assert(Array.isArray(errors) && errors.length === 1);
        const [error] = errors;
        assertEngineError(error);
        assert(error.code === 'resource_limit');
        assert(error.details.limit_name === 'max_spec_name_length');
        assert(error.details.limit_value === '256 characters');
        assert(error.details.actual_value === '257 characters');
        deepStrictEqual(error.source, { file: 'rate.lemma', start: 5, end: 262 });
        return true;
      });
      assert(fresh.evaluate({ spec: name, data: { now } }).results.rate.number === '3');
    });

    await run('text literals have no length limit', () => {
      const fresh = new Engine();
      const text = 'a'.repeat(1025);
      fresh.load(`spec label\nrule title: "${text}"`);
      assert(fresh.evaluate({ spec: 'label', data: { now } }).results.title.text === text);
    });

    await run('embedded lemma units in list and source', () => {
      const fresh = new Engine();
      const group = fresh.specs().find((g) => g.book === 'lemma');
      const [version] = group.specs;
      deepStrictEqual(group.specs, [{ name: 'units', source: version.source }]);
      assert(version.source.label === 'lemma/units.lemma');
      assert(version.source.start.column === 1);
      const units = fresh.source('lemma', 'units', null);
      assert(fresh.source('lemma', null, null) === `book lemma\n\n${units}`);
      assert(units.startsWith('spec units\n'));
      assert(/^data duration: measure\n(  -> unit \w+: [\d.]+\n)+  -> trait duration$/m.test(units));
    });

    await run('load inline volatile source', () => {
      const fresh = new Engine();
      fresh.load(`spec inline_only
data x: 3
rule y: x + 1`);
      const r = runEx(fresh, 'inline_only', null, {}, null);
      assert(ruleNumber(r.results.y) === 4, 'inline load run');
    });

    await run('list data in, list and row results out', () => {
      const fresh = new Engine();
      fresh.load(`spec line
data price: number
data qty: number
rule cost: price * qty

spec order
uses line
data lines: line list
data discounts: number list
rule total: lines -> sum cost
rule priciest: lines -> sort cost desc -> first
rule all_lines: lines
rule discount_total: discounts -> sum`);
      const r = runEx(fresh, 'order', null, {
        lines: [{ price: '2', qty: 3n }, { price: '10', qty: '1' }],
        discounts: ['1', '4'],
      }, null);
      assertResponseShape(r, 'order');
      assert(ruleNumber(r.results.total) === 16, `total: ${JSON.stringify(r.results.total)}`);
      assert(ruleNumber(r.results.discount_total) === 5, 'discount_total');
      const priciest = r.results.priciest;
      assert(priciest.row && priciest.row.instance === 'lines.2', `priciest: ${JSON.stringify(priciest)}`);
      assert(Array.isArray(r.rows) && r.rows.length === 2, `rows: ${JSON.stringify(r.rows)}`);
      const row = r.rows[priciest.row.index];
      assert(row.spec === 'line', 'row spec');
      assert(row.rules.cost.result.result === '10', `row cost: ${JSON.stringify(row)}`);
      const items = r.results.all_lines.list;
      assert(Array.isArray(items) && items.length === 2, 'all_lines list');
      assert(items.every((item) => item.row && typeof item.row.index === 'number'), 'list items are rows');

      const shown = fresh.show(null, 'order', null);
      const lines = shown.properties.lines;
      assert(lines.type === 'array', 'lines is a JSON array');
      deepStrictEqual(lines['x-lemma-type'], { kind: 'list', element: { kind: 'instance' } });
      deepStrictEqual(items.map(item => item.row.instance), ['lines.1', 'lines.2']);
      const lineRow = shown.$defs[lines.items.$ref.replace('#/$defs/', '')];
      assert(lineRow && lineRow.type === 'object', `line row schema: ${JSON.stringify(shown.$defs)}`);
      const discounts = shown.properties.discounts;
      assert(discounts.type === 'array' && discounts.items.type === 'string', 'discounts items');
      assert(discounts['x-lemma-type'].element.kind === 'number', 'discounts element');
    });

    await run('update upserts identities from code', () => {
      const fresh = new Engine();
      fresh.load({
        'pricing.lemma': `spec pricing
data quantity: 1
rule total: quantity * 10`,
      });
      fresh.update(
        null,
        `spec pricing
data quantity: 1
rule total: quantity * 20`,
        'pricing.lemma',
      );
      const r = runEx(fresh, 'pricing', null, {}, null);
      assert(ruleNumber(r.results.total) === 20, 'update must change rule result');
    });

    await run('load list of label-code pairs', () => {
      const fresh = new Engine();
      fresh.load([
        ['pair.lemma', `spec pair_test
data x: 2
rule y: x * 3`],
      ]);
      const r = runEx(fresh, 'pair_test', null, {}, null);
      assert(ruleNumber(r.results.y) === 6, 'list batch load run');
    });

    await run('load object preserves key insertion order in list', () => {
      const fresh = new Engine();
      // Non-alphabetical insertion order; HashMap would scramble this.
      fresh.load({
        'zebra.lemma': `spec zebra
data n: 1
rule r: n`,
        'alpha.lemma': `spec alpha
data n: 1
rule r: n`,
        'mike.lemma': `spec mike
data n: 1
rule r: n`,
      });
      const workspace = fresh.specs().find((g) => g.book == null);
      assert(workspace, 'workspace group must be present');
      const names = workspace.specs.map((s) => s.name);
      assert(
        JSON.stringify(names) === JSON.stringify(['zebra', 'alpha', 'mike']),
        `workspace list must follow object key order, got ${JSON.stringify(names)}`
      );
    });

    await run('load object preserves key order in parse errors', () => {
      const fresh = new Engine();
      let threw = false;
      try {
        fresh.load({
          'zebra.lemma': 'this is not lemma',
          'yankee.lemma': `spec ok
rule r: 1
`,
          'xray.lemma': 'also not lemma',
        });
      } catch (e) {
        threw = true;
        assert(Array.isArray(e), 'load throw must be array of EngineError');
        const attrs = e
          .map((err) => err.source && err.source.file)
          .filter(Boolean);
        assert(
          JSON.stringify(attrs) === JSON.stringify(['zebra.lemma', 'xray.lemma']),
          `parse errors must follow object key order, got ${JSON.stringify(attrs)}`
        );
      }
      assert(threw, 'load with invalid sources must throw');
    });

    await run('load + evaluate shape + double rule', () => {
      engine.load({ 'test.lemma': `spec test
      data x: 10
      rule double: x * 2` });
      const r = runEx(engine, 'test', null, {}, null);
      assertResponseShape(r, 'test');
      deepStrictEqual(Object.keys(r.results), ['double']);
      assert(!r.results.double.vetoed, 'double not vetoed');
      assert(ruleNumber(r.results.double) === 20, 'double=20');
    });

    await run('specs + show via Engine.show', () => {
      const groups = engine.specs();
      assert(Array.isArray(groups) && groups.length >= 1, `specs: ${JSON.stringify(groups)}`);
      const flat = flattenListGroups(groups);
      assert(flat.some((r) => r.name === 'test'), `names: ${specNames(groups)}`);
      const testRow = flat.find((r) => r.name === 'test');
      assert(!('start_line' in testRow), 'spec must not carry start_line');
      assert(!('source_type' in testRow), 'spec must not carry source_type');
      const show = engine.show(null, 'test', null);
      assert(show.title === 'test');
      assert(show['x-lemma-effective-from'] === null && show['x-lemma-effective-to'] === null);
      assert(engine.source(null, 'test', null) === 'spec test\n\ndata x: 10\n\nrule double:\n  x * 2\n');
      deepStrictEqual(Object.keys(show.properties), ['x', 'now']);
    });

    await run('show is a JSON Schema with ShowProperty + ShowRule', () => {
      const show = engine.show(null, 'test', null);
      assert(show.$schema === 'https://json-schema.org/draft/2020-12/schema', 'draft 2020-12');
      assert(show.title === 'test');
      assert(show.type === 'object' && show.additionalProperties === false, 'closed input object');
      assert(show.properties && typeof show.properties === 'object');
      assert(show['x-lemma-rules'] && typeof show['x-lemma-rules'] === 'object');
      deepStrictEqual(Object.keys(show.properties), ['x', 'now']);
      deepStrictEqual(Object.keys(show['x-lemma-rules']), ['double']);
      const x = show.properties.x;
      assert(x && typeof x === 'object' && !Array.isArray(x), 'ShowProperty is a named object');
      assert(x.type === 'string' && x.default === '10');
      assert(Array.isArray(x['x-lemma-path']) && x['x-lemma-path'].length === 0, 'local x-lemma-path is []');
      deepStrictEqual(x['x-lemma-type'], { kind: 'number' });
      const doubleRule = show['x-lemma-rules'].double;
      deepStrictEqual(doubleRule.type, { kind: 'number' });
      deepStrictEqual(doubleRule.path, []);
      deepStrictEqual(doubleRule.depends_on_rules, []);
      deepStrictEqual(doubleRule.branches, [{
        result: {
          type: 'arithmetic', first: { type: 'data', name: 'x' },
          steps: [{ op: 'multiply', operand: { type: 'literal', result: '2', number: '2' } }],
        },
      }]);
    });

    await run('show lists parent rules per row field', () => {
      engine.load({ 'row_consumers.lemma': `spec line
data qty: number
data label: text

spec order
uses line
data lines: line list
rule total: lines -> sum qty` });
      const show = engine.show(null, 'order', null);
      const rowNames = Object.keys(show.$defs);
      assert(rowNames.length === 1, `$defs: ${rowNames}`);
      deepStrictEqual(show['x-lemma-rules'].total.branches, [{
        result: {
          type: 'list_command', command: 'sum', list: { type: 'data', name: 'lines' },
          args: [{ type: 'row_field', field: 'qty' }],
        },
      }]);
      const fields = show.$defs[rowNames[0]].properties;
      deepStrictEqual(fields.qty['x-lemma-needed-by-rules'], []);
      deepStrictEqual(fields.label['x-lemma-needed-by-rules'], []);
      deepStrictEqual(show.properties.lines['x-lemma-needed-by-rules'], ['total']);
      deepStrictEqual(show['x-lemma-row-field-needed-by-rules'], { [rowNames[0]]: { qty: ['total'] } });
    });

    await run('show rule result units for measure and ratio', () => {
      engine.load({ 'units_contract.lemma': `spec units_contract
data money: measure -> unit eur: 1 -> unit usd: 0.91
data rate: ratio
  -> unit basis_points: 10000
  -> unit percent: 100
  -> suggest 500 basis_points
rule total: money
rule rate_out: rate` });
      const show = engine.show(null, 'units_contract', null);
      const rules = show['x-lemma-rules'];
      const decomposition = { 'units_contract.money': 1 };
      deepStrictEqual(rules.total.type, {
        kind: 'measure', decomposition,
        units: [{ name: 'eur', decomposition }, { name: 'usd', decomposition }],
      });
      deepStrictEqual(rules.rate_out.type, { kind: 'ratio' });
      deepStrictEqual(show.properties.rate.examples, ['500 basis_points']);
      const amount = new RegExp(show.properties.money.pattern);
      assert(amount.test('1 usd') && amount.test('0.91 eur') && !amount.test('1 yen'));
      const { results } = engine.evaluate({
        spec: 'units_contract', data: { now, money: '1 usd', rate: show.properties.rate.examples[0] },
      });
      deepStrictEqual(results.total.measure, { eur: rational('91', '100'), usd: rational('1') });
      deepStrictEqual(results.rate_out.value, { type: 'ratio', value: rational('1', '20') });
    });

    await run('evaluate rule filter', () => {
      const r = runEx(engine, 'test', ['double'], {}, null);
      assert(Object.keys(r.results).length === 1 && r.results.double, 'filtered');
    });

    await run('evaluate open data per rule; no top-level data', () => {
      engine.load({
        'missing_contract.lemma': `spec missing_contract
data n: number
rule doubled: n * 2`,
      });
      const incomplete = runEx(engine, 'missing_contract', null, {}, null);
      assertResponseShape(incomplete, 'missing_contract');
      deepStrictEqual(incomplete.results.doubled.open, ['n']);
      deepStrictEqual(incomplete.results.doubled.violations, [
        { path: 'n', positions: [], requirement: 'Present', message: null },
      ]);
      const complete = runEx(engine, 'missing_contract', null, { n: 3n }, null);
      assertResponseShape(complete, 'missing_contract');
      assert(ruleNumber(complete.results.doubled) === 6, 'doubled=6');
      deepStrictEqual(complete.results.doubled.open, []);
      deepStrictEqual(complete.results.doubled.violations, []);
    });

    await run('format()', () => {
      const out = engine.format('spec fmt\ndata a: 1\nrule r: a', null);
      assert(out === 'spec fmt\n\ndata a: 1\n\nrule r:\n  a\n');
    });

    await run('data overrides', () => {
      engine.load({ 'type_test.lemma': `spec type_test
      data number_data: 42
      data bool_data: false
      data string_data: "hello"
      data unit_data: 100
      data date_data: 2024-01-15
      rule double_number: number_data * 2` });
      const r = runEx(
        engine,
        'type_test',
        null,
        {
          number_data: 50n,
          bool_data: true,
          string_data: 'world',
          unit_data: '200',
          date_data: '2024-12-25',
        },
        null
      );
      assert(ruleNumber(r.results.double_number) === 100);
    });

    await run('evaluation data rejects JS number', () => {
      engine.load({ 'num.lemma': 'spec num\ndata n: number\nrule r: n' });
      let err = null;
      try {
        engine.evaluate({ spec: 'num', data: { now, n: 3 } });
      } catch (e) {
        [err] = e;
      }
      assert(err && typeof err === 'object', `want EngineError object, got: ${err}`);
      assert(err.code === 'invalid_argument', `want invalid argument, got: ${JSON.stringify(err)}`);
      assert(err.details.path === 'n', `want details.path n, got: ${JSON.stringify(err)}`);
      assert(
        err.message === 'Supply the number as a decimal string to preserve its exact value.',
        `want number rejection, got: ${err.message}`
      );
    });

    await run('evaluation data rejects null and undefined list items', () => {
      engine.load({
        'fares.lemma': 'spec fares\ndata money: measure\n  -> unit eur: 1.00\ndata fares: money list\nrule total:\n  fares -> sum',
      });
      for (const hole of [null, undefined]) {
        let err = null;
        try {
          engine.evaluate({ spec: 'fares', data: { now, fares: ['89 eur', hole, '120 eur'] } });
        } catch (e) {
          [err] = e;
        }
        assert(err && err.code === 'invalid_argument', `want request error for ${hole}, got: ${JSON.stringify(err)}`);
        assert(err.details.path === 'fares.2', `want details.path fares.2, got: ${JSON.stringify(err)}`);
        assert(err.message === 'Expected a list item.', `want null item rejection, got: ${err.message}`);
      }
    });

    await run('evaluation data rejects deeply nested arrays and objects as request errors', () => {
      engine.load({
        'pricing.lemma': 'spec pricing\ndata amount: number\nrule doubled: amount * 2',
      });
      let deepArray = '1';
      let deepObject = '1';
      for (let i = 0; i < 100000; i++) {
        deepArray = [deepArray];
        deepObject = { n: deepObject };
      }
      for (const amount of [deepArray, deepObject]) {
        let err = null;
        try {
          engine.evaluate({ spec: 'pricing', data: { now, amount } });
        } catch (e) {
          [err] = e;
        }
        assert(err && err.code === 'invalid_argument', 'want request error for deeply nested evaluation data');
        assert(err.details.path === 'amount', `want details.path amount, got: ${err.details.path}`);
      }
    });

    await run('evaluation data rejects nested wrong-shape list items as request errors', () => {
      engine.load({
        'nested_fares.lemma': 'spec nested_fares\ndata money: measure\n  -> unit eur: 1.00\ndata fares: money list\n',
      });
      for (const item of [true, [['1 eur']]]) {
        let err = null;
        try {
          engine.evaluate({ spec: 'nested_fares', data: { now, fares: [item] } });
        } catch (e) {
          [err] = e;
        }
        assert(err && err.code === 'invalid_argument', 'want request error for nested wrong-shape item');
        assert(err.details.path === 'fares.1', `want details.path fares.1, got: ${err.details.path}`);
      }
    });

    await run('evaluation data for a slot sealed by uses is a request error', () => {
      engine.load({
        'bound.lemma': 'spec inner\ndata slot: number\n\nspec outer\ndata base: number\nuses i: inner\n  -> with slot: base\nrule r: i.slot',
      });
      let err = null;
      try {
        engine.evaluate({ spec: 'outer', data: { now, 'i.slot': '5' } });
      } catch (e) {
        [err] = e;
      }
      assert(err && err.code === 'invalid_input_value', `want invalid input value, got: ${JSON.stringify(err)}`);
      assert(err.details.path === 'i.slot', `details.path: ${err.details.path}`);
    });

    await run('show lists source rows of an instance list with their fields', () => {
      engine.load({
        'menu.lemma': 'spec menu_item\ndata drink: text\ndata size: number\n\nspec cafe\nuses menu_item\ndata menu: menu_item list\n  -> add drink: "espresso", size: 1\n  -> add drink: "latte"\nrule drinks: menu -> count',
      });
      const menu = engine.show(null, 'cafe', null).properties.menu;
      deepStrictEqual(menu.default, [{ drink: 'espresso', size: '1' }, { drink: 'latte' }]);
      assert(!('x-lemma-value' in menu));
      assert(engine.evaluate({ spec: 'cafe', data: { now } }).results.drinks.number === '2');
    });

    await run('show preserves row references alongside literal fields', () => {
      const fresh = new Engine();
      fresh.load(`spec menu_item
data drink: text
data size: number

spec cafe
uses menu_item
data special: "espresso"
data menu: menu_item list
  -> add drink: special, size: 1
  -> add drink: "latte"
rule drinks: menu -> count`);
      const menu = fresh.show(null, 'cafe', null).properties.menu;
      assert(!('default' in menu));
      deepStrictEqual(menu['x-lemma-value'], { list: [
        { fields: { drink: { reference: 'special' }, size: { result: '1' } } },
        { fields: { drink: { result: 'latte' } } },
      ] });
    });

    await run('evaluation data rejects nested JS number and duplicate unit keys', () => {
      engine.load({
        'nested.lemma': 'spec nested\ndata price: measure\n  -> unit eur: 1\nrule r: price',
      });
      let nested = null;
      try {
        engine.evaluate({ spec: 'nested', data: { now, price: { eur: 84 } } });
      } catch (e) {
        [nested] = e;
      }
      assert(nested && nested.code === 'invalid_argument', `nested number: ${JSON.stringify(nested)}`);
      assert(nested.details.path === 'price.eur', `nested details.path: ${JSON.stringify(nested)}`);
      let dup = null;
      try {
        engine.evaluate({ spec: 'nested', data: { now, price: { EUR: '1', eur: '2' } } });
      } catch (e) {
        [dup] = e;
      }
      assertEngineError(dup);
      assert(dup.code === 'invalid_argument' && dup.details.path === 'price');
      assert(dup.details.path === 'price' && dup.message === 'Expected one unit and its value.');
      const ok = runEx(engine, 'nested', null, { price: { eur: 84n } }, null);
      deepStrictEqual(ok.results.r.measure, { eur: rational('84') });
    });

    // Decimal::MAX.normalize() — same digits as cli/documentation/learn/precision.md
    const DECIMAL_MAX = '79228162514264337593543950335';
    const largeIntSource = `spec large_int
data y: number
rule z: y`;

    await run('evaluation data y as Decimal::MAX string', () => {
      const fresh = new Engine();
      fresh.load({ 'large_int.lemma': largeIntSource });
      const r = runEx(fresh, 'large_int', null, { y: DECIMAL_MAX }, null);
      assertResponseShape(r, 'large_int');
      assert(r.results.z.vetoed === false, 'z must not veto');
      assert(
        r.results.z.number === DECIMAL_MAX,
        `z.number want ${DECIMAL_MAX}, got ${r.results.z.number}`
      );
    });

    await run('evaluation data y as Decimal::MAX bigint', () => {
      const fresh = new Engine();
      fresh.load({ 'large_int.lemma': largeIntSource });
      const r = runEx(fresh, 'large_int', null, { y: BigInt(DECIMAL_MAX) }, null);
      assertResponseShape(r, 'large_int');
      assert(r.results.z.vetoed === false, 'z must not veto');
      assert(
        r.results.z.number === DECIMAL_MAX,
        `z.number want ${DECIMAL_MAX}, got ${r.results.z.number}`
      );
    });

    await run('load parse errors as EngineError array', () => {
      let threw = false;
      try {
        engine.load({ 'bad.lemma': 'spec invalid\ndata x :' });
      } catch (e) {
        threw = true;
        assert(Array.isArray(e), 'load throw must be array of EngineError');
        assert(e.length >= 1);
        for (const err of e) assertEngineError(err);
        assert(e.some((err) => err.code === 'parsing'), 'expected at least one parsing error');
      }
      assert(threw);
    });

    await run('load null and undefined rejected', () => {
      const fresh = new Engine();
      for (const bad of [null, undefined]) {
        let threw = false;
        try {
          fresh.load(bad);
        } catch (e) {
          threw = true;
          assert(Array.isArray(e), 'load throw must be array of EngineError');
          assert(e.length >= 1);
          for (const err of e) assertEngineError(err);
          assert(
            e.some((err) => err.code === 'invalid_argument'),
            'expected request error for null/undefined load'
          );
        }
        assert(threw, `load(${bad}) must throw`);
      }
    });

    await run('install rejects empty LemmaBase id', async () => {
      let threw = false;
      try {
        await engine.install('   ');
      } catch (e) {
        threw = true;
        assert(Array.isArray(e), 'rejection must be array of EngineError');
        assert(e.length >= 1);
        for (const err of e) assertEngineError(err);
        assert(
          e.some((err) => err.code === 'registry' || err.code === 'invalid_argument'),
          'expected registry/request error for empty id'
        );
      }
      assert(threw);
    });

    await run('install via stubbed global fetch', async () => {
      const fixturesDir = join(__dirname, '..', '..', 'tests', 'registry_fixtures');
      const content = readFileSync(join(fixturesDir, '@iso', 'countries.lemma'), 'utf-8');
      const originalFetch = globalThis.fetch;
      globalThis.fetch = async (input) => {
        const url = typeof input === 'string' ? input : input.url;
        assert(
          url === 'https://lemmabase.com/@iso/countries.lemma',
          `unexpected fetch URL: ${url}`,
        );
        return new Response(content, { status: 200 });
      };
      try {
        const result = await engine.install('@iso/countries');
        assert(result.source === content, 'installed source must match the fetched bundle');
        assert(result.id === '@iso/countries', `id must be @iso/countries, got ${result.id}`);
      } finally {
        globalThis.fetch = originalFetch;
      }
    });

    await run('install missing id via stubbed fetch → not_found', async () => {
      const originalFetch = globalThis.fetch;
      globalThis.fetch = async (input) => {
        const url = typeof input === 'string' ? input : input.url;
        assert(
          url === 'https://lemmabase.com/@no/such-package.lemma',
          `unexpected fetch URL: ${url}`,
        );
        return new Response('not found', { status: 404 });
      };
      try {
        let threw = false;
        try {
          await engine.install('@no/such-package');
        } catch (e) {
          threw = true;
          assert(Array.isArray(e), 'rejection must be array of EngineError');
          assert(e.length >= 1);
          for (const err of e) assertEngineError(err);
          assert(
            e.some((err) => err.code === 'registry' && err.details.registry_kind === 'not_found'),
            `expected registry not_found, got: ${JSON.stringify(e.map((x) => ({ code: x.code, registry_kind: x.details?.registry_kind })))}`,
          );
        }
        assert(threw, 'install of missing id must throw');
      } finally {
        globalThis.fetch = originalFetch;
      }
    });

    await run('install with rejecting fetch → network_error', async () => {
      const originalFetch = globalThis.fetch;
      globalThis.fetch = async () => {
        throw new Error('connection refused');
      };
      try {
        let threw = false;
        try {
          await engine.install('@iso/countries');
        } catch (e) {
          threw = true;
          assert(Array.isArray(e), 'rejection must be array of EngineError');
          assert(e.length >= 1);
          for (const err of e) assertEngineError(err);
          assert(
            e.some((err) => err.code === 'registry' && err.details.registry_kind === 'network_error'),
            `expected registry network_error, got: ${JSON.stringify(e.map((x) => ({ code: x.code, registry_kind: x.details?.registry_kind })))}`,
          );
        }
        assert(threw, 'install with rejecting fetch must throw');
      } finally {
        globalThis.fetch = originalFetch;
      }
    });

    await run('unknown measure unit is rejected at input', () => {
      engine.load({ 'workspace.lemma': `spec bridge
data bridge_height: measure -> unit meter: 1.0
rule span: bridge_height` });
      throws(() => engine.evaluate({ spec: 'bridge', data: { now, bridge_height: '4 mete' } }), ([error]) => {
        assertEngineError(error);
        assert(error.code === 'invalid_input_value');
        deepStrictEqual(error.details, {path: 'bridge_height'});
        assert(error.message === 'Invalid input at bridge_height: unknown or ambiguous unit.');
        return true;
      });
    });

    await run('evaluate missing spec', () => {
      let threw = false;
      try {
        runEx(engine, '__nope__', null, {}, null);
      } catch {
        threw = true;
      }
      assert(threw);
    });

    await run('data not object', () => {
      let threw = false;
      try {
        engine.evaluate({ spec: 'test', data: 'not-an-object' });
      } catch {
        threw = true;
      }
      assert(threw);
    });

    await run('property diagnostics identify the exact UTF-8 bytes to replace', () => {
      const fresh = new Engine();
      const source = 'spec pricing\ndata currency: "€"\ndata quantity: number\nrule total: quanity * 20';
      fresh.load({ 'pricing.lemma': source });
      throws(() => fresh.evaluate({ spec: 'pricing' }), ([error]) => {
        assertEngineError(error);
        assert(error.code === 'unknown_property');
        deepStrictEqual(error.details, { spec: 'pricing', property: 'quanity' });
        assert(error.suggestions.length === 1);
        const [edit] = error.suggestions;
        deepStrictEqual(edit.source, error.source);
        const { start, end } = edit.source;
        assert(Buffer.from(source).subarray(start, end).toString() === 'quanity');
        assert(edit.replacement === 'quantity');
        return true;
      });
    });

    await run('constant sqrt(-1) is rejected by planning', () => {
      engine.load({ 'veto.lemma': `spec veto_test
      data x: 10
      rule bad_sqrt: sqrt(-1)` });
      throws(() => engine.evaluate({ spec: 'veto_test' }), ([error]) => {
        assertEngineError(error);
        assert(error.code === 'constant_domain');
        deepStrictEqual(error.source, { file: 'veto.lemma', start: 53, end: 61 });
        assert(error.message === "constant operand is outside the operation's domain");
        return true;
      });
    });

    await run('negative square root input produces an InsideDomain violation', () => {
      const fresh = new Engine();
      fresh.load('spec roots\ndata x: number\nrule root: sqrt(x)');
      const root = fresh.evaluate({ spec: 'roots', data: { now, x: '-1' } }).results.root;
      assert(root.vetoed === true && root.result === null);
      deepStrictEqual(root.violations, [{ path: 'root', positions: [], requirement: 'InsideDomain', message: null }]);
      deepStrictEqual(root.open, []);
    });

    await run('invalid effective must error not default to now', () => {
      engine.load({ 'temporal.lemma': `spec temporal
data x: 1
rule r: x` });
      let threw = false;
      try {
        runEx(engine, 'temporal', null, {}, 'not-a-datetime');
      } catch {
        threw = true;
      }
      assert(threw, 'invalid effective string must throw before planning, not fall back to now');
    });

    await run('missing data identifies the unsupplied operand', () => {
      engine.load({ 'miss.lemma': `spec missing_test
      data x: number
      data y: number
      rule total: x + y` });
      const r = runEx(engine, 'missing_test', null, { x: 10n }, null);
      assert(r.results.total.vetoed === true);
      assert(r.results.total.result === null);
      deepStrictEqual(r.results.total.open, ['y']);
      deepStrictEqual(r.results.total.violations, [{ path: 'y', positions: [], requirement: 'Present', message: null }]);
    });

    await run('measure unit conversion', () => {
      // unit usd 0.84: 1 USD = 0.84 EUR (canonical). 100 usd as eur => 100 * 0.84 = 84.
      engine.load({ 'sc.lemma': `spec measure_conv
      data money: measure
        -> unit eur: 1
        -> unit usd: 0.84
      rule price_eur: 100 usd as eur` });
      const r = runEx(engine, 'measure_conv', null, {}, null);
      const price = r.results.price_eur;
      assert(price.result === '84 eur');
      deepStrictEqual(price.measure, { eur: rational('84'), usd: rational('100') });
    });

    await run('cost_price measure suggestions and response JSON', () => {
      engine.load({ 'cost_price.lemma': `spec cost_price
uses lemma units
data money: measure
  -> unit eur: 1.00
  -> unit inr: 0.0092
data labor_cost: measure
  -> unit eur_per_hour: eur/hour
  -> unit inr_per_hour: inr/hour
  -> suggest 25 eur_per_hour
data product_cost: measure
  -> unit eur_per_kg: eur/kilogram
  -> unit inr_per_kg: inr/kilogram
  -> suggest 4 eur_per_kg
data throughput: measure
  -> unit kg_per_hour: kilogram/hour
  -> suggest 12 kg_per_hour
rule labor: labor_cost
rule cost_price: product_cost + labor_cost / throughput` });
      const show = engine.show(null, 'cost_price', null);
      deepStrictEqual(show.properties.labor_cost.examples, ['25 eur_per_hour']);
      deepStrictEqual(show.properties.product_cost.examples, ['4 eur_per_kg']);
      deepStrictEqual(show.properties.throughput.examples, ['12 kg_per_hour']);
      const r = runEx(
        engine,
        'cost_price',
        null,
        {
          product_cost: { eur_per_kg: '4' },
          labor_cost: { eur_per_hour: '25' },
          throughput: { kg_per_hour: '12' },
        },
        null
      );
      assertResponseShape(r, 'cost_price');
      const { labor, cost_price } = JSON.parse(JSON.stringify(r)).results;
      deepStrictEqual(labor.measure, { eur_per_hour: rational('25'), inr_per_hour: rational('62500', '23') });
      deepStrictEqual(cost_price.measure, { eur_per_kg: rational('73', '12'), inr_per_kg: rational('45625', '69') });
    });

    await run('ratio suggestion and exact percent result', () => {
      engine.load({ 'policy.lemma': `spec policy
data margin: ratio -> suggest 15%
rule m: margin` });
      const show = engine.show(null, 'policy', null);
      deepStrictEqual(show.properties.margin.examples, ['15%']);
      assert(!('default' in show.properties.margin));
      deepStrictEqual(engine.evaluate({ spec: 'policy', data: { now } }).results.m.open, ['margin']);
      const r = runEx(engine, 'policy', null, { margin: '15%' }, null);
      assertResponseShape(r, 'policy');
      const { m } = JSON.parse(JSON.stringify(r)).results;
      assert(m.result === '15%');
      deepStrictEqual(m.value, { type: 'ratio', value: rational('3', '20') });
    });

    await run('ratio basis_points show and response JSON wire', () => {
      engine.load({ 'policy_bps.lemma': `spec policy_bps
data bps: ratio
  -> unit basis_points: 10000
  -> suggest 500 basis_points
rule m: bps` });
      const show = engine.show(null, 'policy_bps', null);
      deepStrictEqual(show.properties.bps.examples, ['500 basis_points']);
      assert(!('default' in show.properties.bps));
      const r = runEx(
        engine,
        'policy_bps',
        null,
        { bps: { basis_points: '500' } },
        null
      );
      assertResponseShape(r, 'policy_bps');
      const { m } = JSON.parse(JSON.stringify(r)).results;
      assert(m.result === '500 basis_points');
      deepStrictEqual(m.value, { type: 'ratio', value: rational('1', '20') });
    });

    await run('multiple specs', () => {
      engine.load({
        's1.lemma': 'spec spec1\ndata x: 1',
        's2.lemma': 'spec spec2\ndata y: 2',
      });
      assert(specNames(engine.specs()).length >= 2);
    });

    await run('quality empty for clean spec', () => {
      const fresh = new Engine();
      fresh.load({
        'pricing.lemma': `spec pricing 2026-01-01
"""
Bulk pricing.
"""

data qty: number
  -> minimum 0
  -> maximum 1000000
  -> help "Order quantity."

rule total: qty
`,
      });
      const recs = fresh.quality();
      assert(Array.isArray(recs), 'quality() must return array');
      assert(recs.length === 0, `clean spec must have no recommendations, got: ${JSON.stringify(recs)}`);
    });

    const missingHelp = '`qty` has no `-> help`. Consider adding a message to help users understand this data.';
    await run('quality reports missing help with effective_from', () => {
      const fresh = new Engine();
      fresh.load({
        'pricing.lemma': `spec pricing 2026-01-01
"""
Bulk pricing.
"""

data qty: number
rule total: qty
`,
      });
      const recs = fresh.quality();
      assert(Array.isArray(recs) && recs.length > 0, 'must return recommendations');
      const hit = recs.find((r) => r.message === missingHelp);
      assert(hit, `expected missing-help recommendation, got: ${JSON.stringify(recs)}`);
      assert(hit.spec === 'pricing', `spec must be pricing, got ${hit.spec}`);
      assert(
        hit.effective_from === '2026-01-01',
        `effective_from must be 2026-01-01, got ${hit.effective_from}`
      );
      deepStrictEqual(hit.source, { attribute: 'pricing.lemma', line: 6, column: 1, length: 16 });
    });

    await run('quality distinguishes temporal slices by effective_from', () => {
      const fresh = new Engine();
      fresh.load({
        'pricing.lemma': `spec pricing 1933-01-01
"""
Old.
"""

data qty: number
rule total: qty

spec pricing 2026-01-01
"""
New.
"""

data qty: number
rule total: qty
`,
      });
      const helps = fresh.quality().filter((r) => r.message === missingHelp);
      assert(helps.length === 2, `expected 2 missing-help recs, got: ${JSON.stringify(helps)}`);
      assert(
        helps.some((r) => r.spec === 'pricing' && r.effective_from === '1933-01-01'),
        `missing 1933 slice: ${JSON.stringify(helps)}`
      );
      assert(
        helps.some((r) => r.spec === 'pricing' && r.effective_from === '2026-01-01'),
        `missing 2026 slice: ${JSON.stringify(helps)}`
      );
    });

    if (failed) throw new Error(`${failed} cases failed, ${passed} passed.`);
    console.log(`\nAll ${passed} cases passed.`);
  } catch (err) {
    failTest(err);
  }
}

const isMain =
  process.argv[1] &&
  import.meta.url === pathToFileURL(resolve(process.argv[1])).href;
if (isMain) {
  await test().catch(failTest);
}
