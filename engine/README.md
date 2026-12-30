# Lemma Engine

Use one Cargo dependency for the layers you need. Each layer includes the layers below it.

| Cargo feature | Rust interface | Use |
| --- | --- | --- |
| `compiler` (default) | `lemma_engine::Engine` | Load source, select a specification and evaluate it |
| `runtime` | `lemma_engine::runtime` | Admit compiled artifacts and reuse plans across requests |
| `core` | `lemma_engine::core` | Build and evaluate IR directly, without external dependencies |

```toml
[dependencies]
lemma-engine = "0.12.0"
```

For the shorter import `use lemma::Engine;`, install with `cargo add lemma-engine --rename lemma`.

## Load and select a specification

Load one or more documents with `Engine::load`. Use `Engine::validate` to check each root declaration and its reachable dependencies, or `Engine::plan` to prepare a particular root. Pass a name or a `(book, name)` pair. Unpinned imports inherit the effective date supplied to each call. A literal pin selects the imported subtree at its own date. Each evaluation supplies its own calculation clock.

Save this document as `return.lemma` beside `main.rs`.

```lemma
spec tax

data income: number

rule net:
  income * 80%


spec annual_return

uses local_tax: tax

uses federal_tax: tax
  -> with income: local_tax.net

rule intermediate:
  local_tax.net

rule result:
  federal_tax.net
```

Select `annual_return`. Supplying `local_tax.income` as 100 gives `intermediate` of 80 and `result` of 64. The second use binds its own income. Supplying `federal_tax.income` fails intake. With no income, the missing source of `result` is `local_tax.income`.

## Evaluate with lemma-engine

Pass the source above to `load`. Prepare the whole family once. For every evaluation, `effective_at` selects the root and unpinned imports. `evaluation_at` supplies the clock for `now`, including relative and calendar expressions. Calls can alternate dates in any order.

```rust
use lemma_engine::{data, Engine};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut engine = Engine::new();
    engine.load(("return.lemma", include_str!("return.lemma")))?;
    let plan = engine.plan("annual_return")?;
    let effective_at = "2026-01-01";
    let evaluation_at = "2026-03-15T12:00:00Z";

    let answer = plan.evaluate(effective_at, evaluation_at, data! { "local_tax.income": 100 })?;
    assert_eq!(answer["result"], 64);
    assert_eq!(answer["result"].format(), Some("64"));
    assert!(!answer["result"].explain().steps().is_empty());

    let incomplete = plan.evaluate(effective_at, evaluation_at, data! {})?;
    assert!(incomplete["result"].open().contains("local_tax.income"));
    Ok(())
}
```

Use `outcome.value()` for the typed value. For a scalar or range, `outcome.format()` produces text on first use and caches it. Finite decimals retain every digit. Repeating fractions round to 28 decimal places for display. Amounts use the requested unit where available. When arithmetic produces a new dimension, the formatter uses the first declared unit of a uniquely identified measure, preferring local declarations. Formatting returns `None` for violations, structured collections, instances and amounts without a usable display unit. Formatting leaves the value and its dependencies unchanged.

Use `outcome.amount()` to read a measurement in its display unit as a unit name and exact rational parts. For instance, 90 minutes expressed in hours returns `hour` with numerator 3 and denominator 2. A missing exchange rate can leave the underlying value available while `amount()` and `format()` return `None`. Use `outcome.amount_in("minute")` to read the exact magnitude in another unit of the same measure and instance. It returns `None` if that unit or its size is unavailable. Use `as` in the rule to select the display unit.

Inspect a plan before supplying data. `plan.primitive(effective_at, "band")` reports a scalar or range kind. `plan.measure_name(effective_at, "fee")` reports the unambiguous measure name for a result with an amount unit. `plan.bounds(effective_at, "band")` lists the static input limits in their declared units. For a range, inherited scalar limits become `lower` and `upper` endpoint checks. The range’s own `minimum` and `maximum` limit its width. An empty slice means there are no static limits. Unknown names, rules and limits that depend on a version selected by input return `None`.

For a single request, use `engine.evaluate("annual_return", effective_at, evaluation_at, data! { "local_tax.income": 100 })?`. A named book uses a pair such as `("regional", "annual_return")`. Use `engine.specs()` to list loaded declarations and `plan.show(effective_at)?` to inspect the selected declaration. Use `engine.specs_in("regional")` for all versions in one book or `engine.specs_in("lemma")` for the embedded standard library.

For each version returned by `engine.specs()`, `spec.provenance()` gives the original document label and the declaration’s `start` and `end`. Lines and columns start at 1. Columns count Unicode scalar values. The range starts at `test` for a test spec or `spec` otherwise and ends just after the last token. The engine records it during parsing, so listing versions needs no file access.

Use `spec.declared_names()` to display the spelling chosen by the author. For `data AnnualIncome: number`, the entry `data["annualincome"]` is `"AnnualIncome"`. The optional `name` gives the spec spelling. The `data` and `rules` maps use lowercase lookup keys. Units are grouped by measure, so `units["energy"]["kwh"]` can give `"kWh"`. When an entry is absent, use the lookup key itself. References never change these spellings.

Use `engine.load(("tax.lemma", source))?` to identify a document in diagnostics. Both timestamps accept a Lemma date literal, a `jiff::Timestamp` or a `jiff::ZonedDateTime` with whole microseconds. A zoned value supplies its fixed offset at that instant. Lemma does not apply the zone’s future transitions. `plan.show(effective_at)?` identifies the declaration in force at the requested instant.

Use `answer.iter()` to visit root outcomes in declaration order. Use `answer.get(path)` for a dynamic name, an imported property such as `local_tax.net`, or a one-based row path such as `staff.2.net`. An unknown name or row returns `None`. A known property has an outcome. Its `value()` returns the typed value when present and `violations()` returns ordered sources. Both `needed()` and `explain()` compute their results on first use.

The engine sizes plans automatically. Core checks the program’s execution bound and storage requirements. For lists and rows, the engine counts the elements delivered to Core and reuses the most recent plan for that size. The original plan keeps its catalog snapshot even when documents change. A hosting service can enforce its own request and source quotas before calling the engine.

For typed inputs, supply a fraction as `InputValue::Fraction(1, 3)`, a percentage as `InputValue::Percent(10.into())`, or a date as `InputValue::Date("2026-03-16".into())`. A string alone supplies text. Use `data! { "payments": [100, 50] }` for scalar lists and `data! { "staff": [{"salary": 100}, {}] }` for rows. The second row can ask for its own salary. An empty `[]` supplies zero rows. Use `InputValue::List(Vec::new())` for an empty scalar list.

## Structured diagnostics

Call `error.diagnostics()` on an engine `Error` or `error.diagnostic()` on a standalone `ParseError`. For all independent validation failures, use `Engine::validate` and collect the diagnostics in reporting order.

```rust
use lemma_engine::{Diagnostic, Engine, Error};

fn validate(engine: &Engine) -> Result<(), Vec<Diagnostic>> {
    engine.validate().map_err(|errors| {
        errors.iter().flat_map(Error::diagnostics).collect()
    })
}
```

`Answer::rule` returns `Result<Outcome, Error>`. An unknown rule gives `DiagnosticKind::UnknownRule` with the requested path and an optional correction. For a list row, the correction keeps the row number.

For a rejected input, use `details.path` to locate the value. In `staff.2.salary.eur`, the number selects the second row and `eur` selects the amount in the unit map. Supply amounts as decimal strings. A duplicate document label gives `duplicate_document` with the label in `details.path` and no source location.

Match on `DiagnosticKind` in Rust. Serializing a diagnostic gives a snake_case `code` and, for variants with associated data, a `details` object. Consumers can display the message for any code they do not recognize.

| Code | Information available to clients |
| --- | --- |
| `unknown_input` | Input path and optional suggested path |
| `unknown_property` | Spec and property names, with a replacement for an unambiguous typo in a bare reference |
| `duplicate_property` | Spec and property names and both declaration sites |
| `incompatible_operands` | Operator and descriptions of both operands |

Serializing an `Error` always yields a flat array, even for one problem. Each `Diagnostic` serializes as one object.

The primary `source` is optional. For a duplicate spec it points to the second declaration and `related` identifies the first. Each span names a document and a zero-based UTF-8 byte range with an exclusive end. Convert these offsets against the same source revision when rendering lines or editor positions. Use `label` for the primary highlight and `help` for advice. Each entry in `suggestions` is an alternative edit with its own `source`, `replacement` and `message`. Advice alone does not authorize a text replacement.

## Run test specs

Create the engine with `Engine::with_tests()` before loading source. The default `Engine::new()` skips test bodies when loading documents. Test imports and assertions take no part in production planning. Both modes exclude tests from installed dependencies.

Use `engine.test_specs()` to list local suites and `engine.run_tests(None)?` to run them. Pass `Some("shipping_tests")` to select a suite by name across books. Each version runs at its effective start with fresh input. The [test command](../cli/documentation/reference/cli.md#lemma-test) uses the same API.

A planning error returns `Err`. The result vector contains one entry per assertion in book, suite, version and declaration order. Check `result.failure` for violations and an explanation. An empty vector means no matching tests. Production selection and `engine.specs()` exclude test suites.

## Describe inputs and results

Use `plan.analysis(effective_at)?` to inspect the compiled program and its source locations without evaluating a request. Start at `root_member` and use `member` for references within a definition. Keep the instance path and caller arguments when following an application. Two instances can share an expression while receiving different inputs.

For a writable scalar, `plan.static_options(effective_at, path)` returns literal options when the caller path and choices are fixed. An empty slice means unrestricted choices. A missing result means the path needs further inspection. For choices that depend on data, use `Outcome::options` on an evaluated answer.

Call `plan.input_schema(effective_at)?` to generate a Draft 2020-12 JSON Schema for the selected declaration. The document includes authored branches and direct rule dependencies in `x-lemma-rules`. Its `x-lemma-effective-from` identifies the declaration's start, which can be earlier than the selection instant.

For the annual return above, the input object is `{"local_tax.income":"100"}`. The bound field `federal_tax.income` is absent. Write decimals as strings, amounts as strings such as `"4.50 eur"`, booleans as JSON booleans and lists as arrays. Row fields use paths relative to their row. Recursive lists refer to reusable row definitions in `$defs`. Suggestions appear in `examples` and literal fallbacks in `default`.

The schema describes a form for the selected plan. An evaluated outcome tells which data matters to it:

- `outcome.required()` lists the data without which it never has a value, whatever else is supplied. It is the same for every request. `None` means that no data gives it a value.
- `outcome.open()` holds the data without a value that can still matter to it. No other data without a value can give it one. It can hold data that turns out not to help, such as `x` in `x / i` when `i` is 0. If it is empty and there is no value, there never is one.
- `outcome.known()` holds the data with a value, supplied or by default, that it can use. Changing data that is neither open nor known doesn't change the outcome.

`open` and `known` list concrete paths with `paths()` and check one with `contains("staff.2.salary")`, including a possible future row without a concrete position yet. A partial request can be evaluated even when it omits a field marked required in the form. Unit resolution, constraints and admission still run in the engine. A host that limits array sizes can use `plan.input_schema_with_max_items(effective_at, 7)` to apply that limit to every list in its document.

Use `engine.load_in(book, document)` to load a dependency bundle. Planning reports `Error::MissingBook` when a named book is absent. A caller that fetches bundles can report a failed fetch with `Error::Registry`, its `RegistryErrorKind` and the import location. The engine does no network I/O.

The [JSON Schema](schemas/api.v1.json) and [TypeScript declarations](schemas/api.v1.d.ts) describe the serialized documents. Regenerate both with `nix develop -c cargo run -p xtask -- schema` and verify them with `nix develop -c cargo run -p xtask -- schema --check`.

## Explain an outcome

Call `explain()` on the outcome you want to inspect. The answer builds the graph on first use and retains it. Printing the graph gives a tree with references to shared results.

```rust
let graph = answer["result"].explain();
println!("{graph}");

let root = graph.root().expect("result is a rule");
assert_eq!(root.format(), Some("64"));
for &index in &root.reads {
    let step = &graph[index];
    println!("{} {:?}", step.expression(), step.format());
}
```

Each step records a result and the reads that produced it. An index in `reads` points to an earlier step. Two uses of the same result can point to the same index. A branch that the evaluator skipped has no read. The text view groups related steps, while `graph.steps()` retains every recorded read, including a failed operand whose value turned out to be unnecessary.

Use `body()` for the selected formula, `value()` for the typed result and `violations()` for ordered causes. A supplied list element can already be a value, in which case there are no steps and `root()` returns `None`. Read the element's value directly from its outcome.

An explanation of a deep chain of rules can be long. Use `explain_to(levels)` to stop after a number of levels of rules. A step with `more` is a rule whose own steps are left out. Continue from its path when you need them:

```rust
use std::num::NonZeroUsize;

let graph = answer["result"].explain_to(NonZeroUsize::MIN);
for step in graph.iter().filter(|step| step.more) {
    let rule = answer.rule(&step.path()).expect("the path of a rule");
    println!("{}", rule.explain_to(NonZeroUsize::MIN));
}
```

Steps identify the book, spec, effective date, instance, enclosing positions and source spans. For list formulas, `pipeline` records the written commands in order. `row_keys` maps each keyed row path to the steps that read its key fields.

Serialize the graph with Serde to keep the same indices and step order. Rational values carry a sign flag and decimal strings for the numerator and denominator. For instance, negative one third is represented by `{"negative":true,"numerator":"1","denominator":"3"}`. The separate `formatted` field carries the display text.

## Deploy a compiled calculation

Compile the source during development or CI. Deploy the artifact with a runtime-only application.
The receiving application sets the largest artifact that it accepts. It can supply named inputs, inspect
exact values and violations, and request explanations or dependencies without a parser.

```toml
[dependencies]
lemma-engine = { version = "0.12", default-features = false, features = ["runtime"] }
```

The low-level `compile` function accepts one source document and a `Selection` whose instant is measured in UTC microseconds from 0001-01-01.

Keep compilation and deployment in separate builds. Cargo combines features requested
by dependencies in one build. The runtime excludes source lowering when no dependency
enables `compiler`.

For direct access to planning and evaluation without external dependencies, enable only `core`.

```toml
[dependencies]
lemma-engine = { version = "0.12", default-features = false, features = ["core"] }
```

## Runtime API

Use `compile_plan` to prepare a plan in the same process. For deployment, use `compile` and `Artifact::into_bytes`. The receiving host must admit the artifact again.

Use `ExecutionPlan::from_bytes(bytes, max_bytes)` to load a saved artifact. `max_bytes` is the largest artifact that the host accepts. For an in-memory artifact use `Artifact::load()`.

Loading supports 32-bit and 64-bit targets. The same rules determine whether a program is valid on either target. Preparing it also requires enough room for the program and its annotations. If the target lacks that room, loading returns `LoadError::Room`. A 32-bit target such as WebAssembly can reach this limit earlier. See [Core verification](verification/VERIFIED.md) for the guarantees and assumptions.

The reader checks the format and Core versions, numeric representations, table references, expression and evidence order, occurrence counts and caller mappings. Core checks the resulting program and annotations. A rejection includes the Core report and the relevant source location. The reader builds derived indexes only for the local plan. A saved program includes no request, memo, heap or admission decision.

Admission establishes properties of the IR. It cannot certify who supplied the artifact, whether a source map is authentic or whether the compiler preserved the author's intent. Use a trusted distribution channel for programs.

Create a fresh `Input` for each call. Use `input.set(&plan, "first.income", value)` for named inputs and `plan.evaluate` to run the request. For a different date, check `plan.covers(instant)`, bind named inputs with `input.set_at(&plan, instant, "first.income", value)` and call `plan.evaluate_at(instant, input)`. The start of the covered interval is inclusive and the end is exclusive. Older artifacts without a selection window accept only the stored instant.

Read a named outcome with `answer.get("first.net")`. Use `plan.label("net")` for a root rule’s label and `answer.explain` for its reads. For ordered violation sources use `answer.violations(label)?` or `answer.violations_at(&path)?`. An unknown label or path gives `None`. A value gives an empty list. Allocation failure returns `RequestError::AllocationRefused`.

`answer.query` returns the graphs of the open and the known keys. `answer.required` returns the required keys. A caller path can map to multiple internal keys across selectable versions. Check `answer.keys` against the graph.

### Input values

Use `Input::supply_instant` for dates, measured in UTC microseconds since 0001-01-01. For a date inside a list or range, build each value with `input.instant` and append it to `input.values`. The calculation checks the calendar bounds of both range endpoints and every list item when read. Read a date with `answer.date`. Calendar arithmetic runs in the admitted program. The selection instant is separate from all request data.

Use `input.time` and `answer.time` for signed UTC microseconds from midnight. Values lie strictly between minus 24 hours and plus 48 hours. A negative value denotes a time on the preceding UTC day.

For a scalar list, append its items to `input.values` and supply `ReqVal::List` with their indices. For a range, append the endpoints first and supply `ReqVal::Range` with those two indices. Amount factors refer to paths in `input.paths`. Each index belongs to the current input. A malformed index fails request validation. A valid value that breaks a declared constraint produces a violation when read.

For the exact input representation and validation rules see [input.rs](src/runtime/input.rs). The [runtime tests](src/runtime/tests.rs) exercise malformed programs, fresh admission after transfer, row replacement, and plan reuse.

## Inputs and selection

A definition is identified by its book, name and effective start. A use creates its own instance. A nested spec asks for its own open inputs. Each written row and each supplied row has its own descendants. A binding such as `-> with employer_rate: rate` deliberately shares the caller’s rate across copies. Supplying a different salary for the template leaves every row’s salary independent.

An unpinned use follows the selection instant. A dated use pins its whole subtree. A use with `-> effective filed` selects from the date read at `filed`. The chosen version and its unpinned descendants apply at that exact instant. A data-driven pin before the first version gives a `NO_VERSION_IN_FORCE` requirement. Missing coverage for a literal pin or an inherited use fails planning. Each property read through an inherited use needs a common data type for the consumer declaration’s lifetime. For a selectable instance the same public path can correspond to several internal keys. Supply it once with `ExecutionPlan::key`. Use `Answer::keys` to find which keys a dependency graph spells.

Write `now` directly when a rule needs the calculation clock. Every import and row reads the same `evaluation_at`. The Rust compiler API rejects `now` and `std.now` in business data. In the lower-level runtime, use `Input::supply_instant` for UTC microseconds since 0001-01-01. Dates written without an offset use UTC. `Answer::date` returns a `jiff::Timestamp` in UTC and preserves microseconds. The supported interval runs from `0001-01-01T00:00:00Z` through `9999-12-30T22:00:00.999999Z`, inclusive. An invalid date returns a violation. Reading a duration as a date returns `ExpectedDate`.

A datum with minimum, maximum, decimal, text length or option constraints keeps its own request key. Rules and responses read the checked value. A closed numeric expression such as `1 / (2 - 2)` fails compilation. So does `data age: number -> minimum 18 -> default 17`. Supplying 17 to an open age input produces a violation when read. The first failing check supplies the stated requirement and its arguments. The labels are available in `lemma_engine::runtime::goal`. Options can come from literals or a rule in the declaring instance. A suggestion does not provide missing data. A rule can use `veto` or `veto "Amount exceeds the authorised limit"` in a branch. A rule that is always a veto takes the type of the place that reads it. Only the chosen branch is evaluated. Read the authored text from `ViolationSource::message`.

## Histories

Use `compile_history` to calculate the history of one numeric rule over a finite interval. The selection instant is the inclusive start and `end` is exclusive. Declare shared input names explicitly in `History::shared`. An unshared input belongs to a particular period. Its application segment is the selected name followed by `@` and the period start in UTC microseconds. A July payment keeps the same key if March becomes relevant.

The compiled root exposes `periods` and `total`. Each row contains `start` and `end` in microseconds, the date range `period`, the selected instance `version` and the number, ratio or measured contribution `amount`. Use `answer.get("periods.1.amount")` for the first contribution. The total is the sum of the contributions. A rules-only consumer selected with `History::consumer` can apply its own calculation, for instance `periods -> sum (amount * ((upper(period) - lower(period)) / 1 day))`.

Use `compile_histories` with additional `HistoryOutput` declarations to read several rules of the same calculation in one plan. Give each list and total a unique name. A consumer can combine the totals while each list keeps its own boundaries. For instance, an annual fee can have one period while tax has three. Inside a period calculation, `version.annual_rate` reads the selected rate when the list requests `annual_rate`. Request a separate history for a rule with different dependencies.

A change contributes a boundary only while the requested calculation reads the changing spec. Two consecutive values can be equal and still have a boundary. A missing eligibility decision can leave the history unresolved. The compiled calculation discovers periods during evaluation. It follows the active version’s bindings and Boolean conditions. A change inside a list body contributes a boundary only for rows that the calculation visits. Filtering can skip a row. Any and all can stop at the deciding row. Replacing written rows also replaces their individual bindings.

The [Core proof](https://github.com/lemma/lemma/blob/main/engine/verification/VERIFIED.md) applies to admitted IR. The source translation and artifact codec are tested separately.
