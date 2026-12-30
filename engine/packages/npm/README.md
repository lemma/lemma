# @lemmabase/lemma-engine

Compile and evaluate Lemma specifications in JavaScript and TypeScript with WebAssembly.

```sh
npm install @lemmabase/lemma-engine
```

## Browser

Serve the JavaScript modules and `lemma_bg.wasm` over HTTP or HTTPS. The browser entry loads the Wasm asset relative to the module.

```js
import { Lemma } from '@lemmabase/lemma-engine';

const engine = await Lemma();
try {
  engine.load({
    'payroll.lemma': `spec payroll
data hours: number
rule pay: hours * 20`,
  });
  const response = engine.evaluate({
    spec: 'payroll',
    effective: '2026-03-01',
    rules: 'pay',
    data: { now: '2026-03-15T12:00:00Z', hours: '7.5' },
    explain: true,
  });
  console.log(response.results.pay.number); // "150"
  console.log(response.results.pay.explanation.graph.steps);
} finally {
  engine.free();
}
```

## Node and bundled deployments

The `/iife` entry embeds the Wasm bytes. It works without fetching a separate file.

```js
import { Lemma } from '@lemmabase/lemma-engine/iife';

const engine = await Lemma();
```

For synchronous Node startup from the separate asset, use the package's main entry.

```js
import { readFileSync } from 'node:fs';
import { Engine, initSync } from '@lemmabase/lemma-engine';

const entry = import.meta.resolve('@lemmabase/lemma-engine');
initSync({ module: readFileSync(new URL('./lemma_bg.wasm', entry)) });
const engine = new Engine();
```

The `lemmaEngineEsbuildPlugin()` plugin from `@lemmabase/lemma-engine/esbuild` redirects main package imports to the embedded entry. Other subpaths are left intact.

## Evaluation

Use `engine.evaluate(options)` or its alias `engine.run(options)`. Each call takes independent input data.

- `spec` selects a specification by name. Supply `book` for a named book.
- `effective` selects the version in force at that instant. An omitted instant uses the current UTC time. Supply an explicit instant for reproducible selection.
- `rules` selects a single rule or an array of names. Omit it to evaluate all rules. An empty list or a blank rule name gives an `invalid_argument` diagnostic. For `unknown_rule` and `unknown_input`, check `details.path` and the optional `details.suggestion`.
- `data.now` is the moment of the calculation, which `now` reads in a spec. It is required. Use `new Date().toISOString()` for the current moment, and repeat the same moment to explain more of the same results.
- `data` accepts strings, booleans, integers as `bigint`, lists and row objects. Use decimal strings for fractions. JavaScript numbers are rejected, including inside arrays. A top-level field set to `null` or `undefined` is omitted.
- Set `explain: true` to include each rule's explanation graph. A step's `reads` are indexes into earlier steps.
- Add `explain_levels` to stop after that number of levels of rules. A step with `more: true` has steps that are left out: request its `path`, such as `staff.2.salary`, in `rules` to explain it.

Read `response.results[rule]` for the formatted `result`, typed `value`, `violations`, and the `required` and `open` data paths. `required` is the data without which the rule never has a value (`null` when no data gives it one). `open` is the data without a value that can still give it one. A number's exact rational value has a sign flag and decimal strings for its numerator and denominator. A violated rule has `vetoed: true` and reports the requirements that prevented a value. A row result's `row.index` points into `response.rows`. Its `row.instance` uses one-based paths such as `menu.2`.

## Documents and metadata

- `engine.load(sources)` accepts source text, an object mapping labels to source text, or an array of label and text pairs. A duplicate label or invalid document rejects the entire batch. A repeated label gives `duplicate_document` with the label in `details.path`.
- `engine.update(book, code, label)` replaces a labeled document. Pass `null` for the workspace. A new workspace label adds a document.
- `engine.specs()` lists spec families in document order within each book and versions chronologically within each family. Each version has a `source` with the original document `label` and `start` and `end` positions. Both `line` and `column` start at 1. Columns count Unicode scalar values. The end is exclusive. A version’s optional `declared` field preserves capitalization. For instance, `version.declared?.name ?? version.name` gives the spec as written. Look up data and rules by lowercase key in `declared.data` and `declared.rules`, and units by measure and symbol in `declared.units`. Missing entries use the key itself. `engine.show(book, spec, effective)` returns a JSON Schema with input types under `x-lemma-type` and rule descriptions under `x-lemma-rules`.
- `engine.source(book, spec, effective)` returns formatted source. Omit the spec for the whole book. `engine.format(code, label)` formats source without loading it.
- `engine.quality()` returns recommendations with source locations.

Fetch a book from LemmaBase and load it explicitly.

```js
const { id, source } = await engine.install('@iso/countries');
engine.load([[id, source]]);
```

## Diagnostics

Engine methods throw a flat array of diagnostics, even for one problem. The `install` promise rejects with the same array. Check `code`, `message`, `source` and any code-specific `details` when reporting them. Planning happens when selecting a plan, so a document can load successfully and fail on `show` or `evaluate`. Wasm uses 32-bit vector bounds. A program that fits on a 64-bit target can fail admission in Wasm.

## Editor integration

Call `await init()` from the main entry before using `ServerConfig` and `serve` from `@lemmabase/lemma-engine/lsp`. The package also exports `LspClient` from `/lsp-client` and Monaco registration helpers from `/monaco`.

## License

Apache-2.0

## Editor diagnostics

`LspClient.onDiagnostics` calls your handler with the document URI, diagnostics and document version. Pass the same version to `didOpen` and `didChange` that your editor assigns to each revision. Use `relatedInformation` to navigate to other declarations.

Call `client.codeActions(uri, diagnostic.range, [diagnostic])` for quick fixes. The edits in `edit.documentChanges` use zero-based lines and UTF-16 columns. Apply each edit only to the indicated document version. With Monaco, `registerLspProviders` registers the quick fixes and `setMonacoMarkers` displays codes and related locations.
