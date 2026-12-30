---
nav_title: JavaScript / TypeScript
nav_order: 30
---

# JavaScript / TypeScript

Install the WebAssembly engine and its TypeScript declarations.

```sh
npm install @lemmabase/lemma-engine
```

## Load and evaluate in a browser

Serve the JavaScript modules and `lemma_bg.wasm` over HTTP or HTTPS. The main entry locates the Wasm asset relative to the module.

```javascript
import { Lemma } from '@lemmabase/lemma-engine';

const engine = await Lemma();
try {
  engine.load({
    'pricing.lemma': `spec pricing
data quantity: number
data price: 10
rule total: quantity * price`,
  });
  const response = engine.evaluate({
    spec: 'pricing',
    data: { now: '2026-03-15T12:00:00Z', quantity: 25n },
    rules: ['total'],
    explain: true,
  });
  console.log(response.results.total.number); // "250"
  console.log(response.results.total.explanation.graph.steps);
} finally {
  engine.free();
}
```

Each call takes independent inputs. Use `book` for a named book and `effective` to select a version at a particular instant. An omitted instant uses the current UTC time. `now` in `data` is required: the moment of the calculation. Use `new Date().toISOString()` for the current moment. Omit `rules` to evaluate all rules. An empty list or a blank rule name gives an `invalid_argument` diagnostic. For `unknown_rule` and `unknown_input`, check `details.path` and the optional `details.suggestion`.

## Node and bundled deployments

For startup without a separate Wasm fetch, import the entry with embedded bytes.

```javascript
import { Lemma } from '@lemmabase/lemma-engine/iife';

const engine = await Lemma();
```

To load the asset synchronously in Node, use the main entry.

```javascript
import { readFileSync } from 'node:fs';
import { Engine, initSync } from '@lemmabase/lemma-engine';

const entry = import.meta.resolve('@lemmabase/lemma-engine');
initSync({ module: readFileSync(new URL('./lemma_bg.wasm', entry)) });
const engine = new Engine();
```

The `lemmaEngineEsbuildPlugin()` plugin from `@lemmabase/lemma-engine/esbuild` redirects main imports to the embedded entry.

## Inputs and results

Use strings, booleans, `bigint`, single-unit objects such as `{ eur: "84" }`, or arrays. Use decimal strings for fractions. JavaScript numbers are rejected, including inside arrays. A top-level field set to `null` or `undefined` is omitted. An attempt to supply a field sealed by `with` produces a request error.

A result has display text in `result`, the tagged value in `value` when available, and an array of `violations`. `required` lists the data without which the rule never has a value (`null` when no data gives it one). `open` lists the data without a value that can still give it one. Numbers and ratios preserve a sign flag and exact numerator and denominator strings. `measure` and `ratio` hold an amount or a ratio in each of its units, and `preferred_unit` names the unit the spec asks for. `result` has another unit when that one has no size. If `vetoed` is true, inspect the requirements in `violations`. With `explain: true`, each step's `reads` lists indices into earlier steps of the explanation graph. Add `explain_levels: 1` to stop after one level of rules. A step with `more: true` has steps that are left out: evaluate again with the same data and `now`, and its `path` in `rules`, to explain it.

For a value list, supply an array such as `{ fares: ['89 eur', '120 eur'] }`. For a list of specs, use row objects such as `{ staff: [{ name: 'Ada', salary: '9000 eur' }] }`. A returned list exposes its items in `list`. A row reference's `row.index` points into `response.rows`, where each reached row appears once. Its `row.instance` uses one-based positions such as `staff.2`.

## Documents and metadata

- `engine.load(sources)` accepts inline text, an object mapping labels to source text, or an array of label and text pairs. A batch with a duplicate label or invalid source leaves the catalog unchanged. A repeated label gives `duplicate_document` with the label in `details.path`.
- `engine.update(book, code, label)` replaces a labeled document. Pass `null` for the workspace. A new workspace label adds a document.
- `engine.specs()` groups spec versions by book. Families retain document order and versions are chronological within a family.
- `engine.show(book, spec, effective)` returns a JSON Schema. Inputs appear in `properties`, row schemas in `$defs`, rule expressions in `x-lemma-rules`, and the selected version window in `x-lemma-effective-from` and `x-lemma-effective-to`.
- `engine.source(book, spec, effective)` returns formatted source. Omit the spec for the whole book. `engine.format(code, label)` formats source without loading it.
- `engine.quality()` reports recommendations with source locations.

Engine methods throw a flat array of diagnostics, even for one problem. The `install` promise rejects with the same array. A planning error can surface on `show` or `evaluate`. Check the diagnostic's `code`, `message`, `source` and any code-specific `details`. A spec admitted on a 64-bit platform may exceed the 32-bit Wasm allocation bounds.

## Install from LemmaBase

`engine.install` uses the host's `fetch`. Browser requests require LemmaBase to allow the origin. Pass the returned ID as the document label.

```javascript
const { id, source } = await engine.install('@iso/countries');
engine.load([[id, source]]);
```

## In-process LSP and Monaco

Call `await init()` from the main entry before using `ServerConfig` and `serve` from `@lemmabase/lemma-engine/lsp`. The package also exports `LspClient` from `/lsp-client` and Monaco registration helpers from `/monaco`.
