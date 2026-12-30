---
nav_title: Migrating to 0.12
nav_order: 90
---

# Migrating to 0.12

Change the specs first, then the calls that evaluate them. `lemma specs` loads a workspace and reports what does not parse; `lemma show <spec>` reports the planning errors of one spec. The [changelog](../../../CHANGELOG.md) lists every change.

## Engine diagnostics

Read `code` in place of `kind`. For example, a missing spec now has `code: "unknown_spec"` and the requested name in `details.spec`. A misspelt input gives `unknown_input` and a misspelt rule gives `unknown_rule`. Both have `details.path` and an optional `details.suggestion`.

Planning errors have specific codes. For a misspelled property in a rule, read `details.spec` and `details.property` on `unknown_property`. An edit in `suggestions` replaces its own source range with `replacement`. Apply it only to the same document revision. A hint in `help` may have no corresponding edit.

In Rust, match `Error::Source(diagnostic)` for a source error and `Error::UnknownInput { path, suggestion }` for an unknown input path. `Answer::rule` returns a `Result` with `Error::UnknownRule { path, suggestion }` for a failed lookup.

The primary `source` and each `related` location use `file` and a UTF-8 byte range from `start` (inclusive) to `end` (exclusive). A request without an authored location has `source: null`. Display `message` once and use `help` for advice. Rust serialises an `Error` as a flat array of diagnostics, even for one problem. JavaScript throws that array and Elixir returns `{:error, diagnostics}`. Iterate over the list in every case.

## Reading diagnostics in clients

| Client | Change |
| --- | --- |
| CLI | With `--json`, read `diagnostics` on standard output. Argument errors use `invalid_argument` and operational failures use `command_error`. For failed test assertions, read `tests`. |
| HTTP | Read `diagnostics` for all errors. For `http_error`, check `details.path` for the affected part of the request. A timeout has no input path. |
| MCP | Read `result.structuredContent.diagnostics`. The text in `result.content` is for display. |
| Elixir MCP | Match `{:error, :diagnostics, diagnostics}` directly. The list is already decoded. |
| LSP | Read `relatedInformation` for other locations of the same error. Request quick fixes with `textDocument/codeAction`. |

## Specs

| 0.11 | 0.12 |
| --- | --- |
| `repo finance` | `book finance` |
| `data days: number -> with 30` | `data days: number -> default 30` |
| `data fares: number list -> with 12, 15` | `data fares: number list -> add 12, 15` |
| `-> decimals 2` | `-> precision 0.01` |
| `-> decimals 0` | `-> precision 1` |
| `std.now` | `now` |
| `global.rates.eur_per_usd` | `rates.eur_per_usd` for `uses global rates` |

### Decimals

`-> decimals 2` rejected a value with more decimals. `-> precision 0.01` rounds it to the nearest whole multiple of the step. The other limits check the rounded value.

### Shared inputs

Use the same global alias in each spec that shares an input in a book.

```lemma
spec rates

data eur_per_usd: number


spec line

uses global rates

data price_usd: number

rule price_eur:
  price_usd * rates.eur_per_usd


spec order

uses line

data lines: line list

rule total:
  lines -> sum price_eur
```

Evaluation data names the alias without a prefix: `rates.eur_per_usd` in place of `global.rates.eur_per_usd`. A `-> with` on such an import now affects that import only.

### A missing input is not a veto

`income unless income is veto then 0` gave 0 when `income` was missing. It now has no value until `income` is supplied. Give the data a value when a missing input means zero.

```lemma
spec allowance

data income: 0

rule taxable:
  income
```

### Lists and defaults

Keep `-> with` on `uses` to bind a value on that import. Use `-> default` for a typed input that the caller can override. Use `-> add` to write rows or append to a list.

For a list of one Spec, use its local import name, as in `data vehicles: van list`. To accept different Specs in one list, declare both imports and write `data vehicles: spec list -> options van, bicycle`. Each supplied row names its import in the `spec` field. A rule can combine named instances with `rule vehicles: spec list -> add van, bicycle`.

### Bindings on rows

- A list takes the bindings of the `uses` it names, and a written row leaves those fields out. Remove a field from the row when the parent already binds it.
- After `-> with items.2.price: 7`, a second value for that field is an error.
- Write the type of data through the `uses` and not through a list: `data fee: line.price` in place of `data fee: lines.price`, when each row sizes one of its units.

### Units

- `price as usd` no longer needs the size of `usd`. The amount is the same without it and is shown in a unit that has a size. `price as usd as number` still needs it.
- An `unless` branch brings its own unit: `10 eur unless late then 10 usd` shows `10 usd` when `late` holds.

### Prefix operators and clock times

`sqrt amount + 2` now means `(sqrt amount) + 2`. Write `sqrt (amount + 2)` for the earlier reading, and `lower (a...b + 1)` for a range that ends at `b + 1`.

For the time since an hour of the day, take the time first: `(started as time - 01:00:00) as minute`.

### Names in row expressions

A name with two readings is an error. Inside `parts.parts -> sum parts.share`, write `parts.parts.share` for the inner row.

## Evaluation

The CLI uses the current UTC time if you omit `now`. Supply it explicitly to repeat a calculation. HTTP and SDK calls require the calculation time even when no rule reads it.

| Where | 0.12 |
| --- | --- |
| CLI | `lemma evaluate invoice now=2026-03-15` |
| HTTP | `now` in the query or the body |
| JavaScript | `data: { now: '2026-03-15T12:00:00Z', … }` |
| Elixir | `data: %{now: "2026-03-15T12:00:00Z", …}` |
| Rust | the `evaluation_at` argument |

`--effective` and `effective` still select the versions. They no longer set the date that rules read.

## Finding a Spec in the source

Use `Lemma.specs(engine)` in Elixir or `engine.specs()` in JavaScript. Each version has a `source` with the original document label and the start and end of the entire declaration. In Rust, call `spec.provenance()` on each declaration from `engine.specs()`. Lines and columns start at 1. Columns count Unicode scalar values. The end is exclusive.

## Results in JSON

| 0.11 | 0.12 |
| --- | --- |
| `missing_data` | `open`, and `required` for the data without which there is never a value |
| `missing_data_options` | `open_options` |
| `unit` | `preferred_unit` |
| `veto_reason` | `violations`, each with `path`, `requirement` and `message` |
| `measure: { "eur": "950" }` | `measure: { "eur": { "negative": false, "numerator": "950", "denominator": "1" } }` |
| `rule_type`: the name of the type | `rule_type`: the kind, such as `measure` |
| `spec` with the data and rules of a written row | `row`, a reference into `rows` |
| `spec` with the data and rules of a `uses` instance | `spec` with its name and path; request a property such as `employee.bonus` as a rule |

`result` holds the text, as before. Read `result` with `preferred_unit` when you only show the value.

`lemma show --json` puts limits in `x-lemma-bounds`, help in `description`, a value in `default` and a suggestion in `examples`. `x-lemma-suggestion`, `x-lemma-types`, `x-lemma-repository`, `x-lemma-meta`, `x-lemma-source-type` and `x-lemma-start-line` are gone.

## Packages

- **Rust**: install the CLI with `cargo install lemma`. Add the engine with `cargo add lemma-engine --rename lemma`. The default features include the compiler. To run saved artifacts without it, disable default features and enable `runtime`. For the dependency-free verified layer, enable only `core`.
- **Rust evaluation**: prepare a spec with `engine.plan(spec)?` and call `plan.evaluate(effective_at, evaluation_at, data! { … })?`. See the [Rust guide](../tools/rust.md).
- **JavaScript**: `update` needs the label of the document as its third argument. `Engine.withLimits`, `limits` and `remove` are gone. See the [JavaScript guide](../tools/javascript.md).
- **Elixir**: `Lemma.remove(engine, label)` and `Lemma.update(engine, label, code)` take the label of a document. `Lemma.new/0` has no limits, and `Lemma.limits/1` and `Lemma.run/3` are gone. See the [Elixir guide](../tools/elixir.md).
