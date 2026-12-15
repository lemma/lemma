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

## Deploy a compiled calculation

Compile the source during development or CI using [compile_tax](examples/compile_tax.rs).
Deploy the artifact and a runtime-only application such as [run_tax](examples/run_tax.rs).
The receiving application sets its own admission limits. It can supply named inputs, inspect
exact values and violations, and request explanations or dependencies without a parser.

```toml
[dependencies]
lemma-engine = { version = "0.12", default-features = false, features = ["runtime"] }
```

To run the paired examples from the engine directory, create the artifact first.

```bash
cargo run --example compile_tax -- tax.artifact
cargo run --no-default-features --features runtime --example run_tax -- tax.artifact
```

The low-level `compile` function accepts one source document and a `Selection` whose instant is measured in UTC microseconds from 0001-01-01. The [runtime guide](documentation/runtime.md) describes admission and execution.

Keep compilation and deployment in separate builds. Cargo combines features requested
by dependencies in one build. The runtime excludes source lowering when no dependency
enables `compiler`.

For direct access to planning and evaluation, see [core_tax](examples/core_tax.rs).

```toml
[dependencies]
lemma-engine = { version = "0.12", default-features = false, features = ["core"] }
```

## Load and select a specification

Load one or more documents with `Engine::load`. Use `Engine::validate` to check every root at every selection boundary, or `Engine::plan` to prepare a particular root. Pass a name or a `(repository, name)` pair and a selection date. Unpinned imports inherit that date. A literal pin selects the imported subtree at its own date. A calculation that uses `std.now` receives it as data.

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

Pass the source above to `load`. Select the spec at an explicit date. A prepared plan keeps that selection for every request.

```rust
use lemma_engine::{data, Engine};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut engine = Engine::new();
    engine.load(("return.lemma", include_str!("return.lemma")))?;
    let plan = engine.plan("annual_return", "2026-01-01")?;

    let answer = plan.evaluate(data! { "local_tax.income": 100 })?;
    assert_eq!(answer["result"], 64);
    assert_eq!(answer["result"].format(), Some("64"));
    assert!(!answer["result"].explain().steps().is_empty());

    let incomplete = plan.evaluate(data! {})?;
    assert!(incomplete["result"].needed().contains("local_tax.income"));
    Ok(())
}
```

Use `outcome.value()` for the typed value. For a scalar or range, `outcome.format()` produces text on first use and caches it. Finite decimals retain every digit. Repeating fractions round to 28 decimal places for display. Amounts use the requested unit where available. When arithmetic produces a new dimension, the formatter uses the first declared unit of a uniquely identified measure, preferring local declarations. Formatting returns `None` for violations, structured collections, instances and amounts without a usable display unit. Formatting leaves the value and its dependencies unchanged.

Use `outcome.amount()` to read a measurement in its display unit as a unit name and exact rational parts. For instance, 90 minutes expressed in hours returns `hour` with numerator 3 and denominator 2. A missing exchange rate can leave the underlying value available while `amount()` and `format()` return `None`. Use `outcome.amount_in("minute")` to read the exact magnitude in another unit of the same measure and instance. It returns `None` if that unit or its size is unavailable. Use `as` in the rule to select the display unit.

Inspect a plan before supplying data. `plan.primitive("band")` reports a scalar or range kind. `plan.measure_name("fee")` reports the unambiguous measure name for a result with an amount unit. `plan.bounds("band")` lists the static input limits in their declared units. For a range, inherited scalar limits become `lower` and `upper` endpoint checks. The range’s own `minimum` and `maximum` limit its width. An empty slice means there are no static limits. Unknown names, rules and limits that depend on a version selected by input return `None`.

For a single request, use `engine.evaluate("annual_return", "2026-01-01", data! { "local_tax.income": 100 })?`. A named repository uses a pair such as `("regional", "annual_return")`. Use `engine.specs()` to list loaded declarations and `plan.show()` to inspect the selected declaration. Use `engine.specs_in("regional")` for all versions in one repository or `engine.specs_in("lemma")` for the embedded standard library.

Use `engine.load(("tax.lemma", source))?` to identify a document in diagnostics. Selection accepts a Lemma date literal or a Chrono date and time with microsecond precision. `plan.effective()` returns the selection instant in UTC. `plan.show()` identifies the declaration in force at that instant.

Use `answer.iter()` to visit root outcomes in declaration order. Use `answer.get(path)` for a dynamic name, an imported member such as `local_tax.net`, or a one-based row path such as `staff.2.net`. An unknown name or row returns `None`. A known member has an outcome. Its `value()` returns the typed value when present and `violations()` returns ordered sources. Both `needed()` and `explain()` compute their results on first use.

The engine sizes plans automatically. Core checks the program’s execution bound and storage requirements. For lists and rows, the engine counts the elements delivered to Core and reuses the most recent plan for that size. The original plan keeps its catalog snapshot even when documents change. A hosting service can enforce its own request and source quotas before calling the engine.

For typed inputs, supply a fraction as `InputValue::Fraction(1, 3)`, a percentage as `InputValue::Percent(10.into())`, or a date as `InputValue::Date("2026-03-16".into())`. A string alone supplies text. Use `data! { "payments": [100, 50] }` for scalar lists and `data! { "staff": [{"salary": 100}, {}] }` for rows. The second row can ask for its own salary. An empty `[]` supplies zero rows. Use `InputValue::List(Vec::new())` for an empty scalar list.

## Describe inputs and results

Call `plan.input_schema()` to generate a Draft 2020-12 JSON Schema for the selected declaration. The document includes authored branches and direct rule dependencies in `x-lemma-rules`. Its `x-lemma-effective-from` identifies the declaration's start, which can be earlier than the selection instant.

For the annual return above, the input object is `{"local_tax.income":"100"}`. The bound field `federal_tax.income` is absent. Write decimals as strings, amounts as strings such as `"4.50 eur"`, booleans as JSON booleans and lists as arrays. Row fields use paths relative to their row. Recursive lists refer to reusable row definitions in `$defs`. Suggestions appear in `examples` and literal fallbacks in `default`.

The schema describes a form for the selected plan. Use `outcome.needed()` for the actual inputs an individual answer still needs. A partial request can be evaluated even when it omits a field marked required in the form. Unit resolution, constraints and admission still run in the engine. A host that limits array sizes can use `plan.input_schema_with_max_items(7)` to apply that limit to every list in its document.

Use `engine.load_in(repository, document)` to load a dependency bundle. Planning reports `Error::MissingRepository` when a named repository is absent. A caller that fetches bundles can report a failed fetch with `Error::Registry`, its `RegistryErrorKind` and the import location. The engine does no network I/O.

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
    println!("{} {:?}", step.expression, step.format());
}
```

Each step records a result and the reads that produced it. An index in `reads` points to an earlier step. Two uses of the same result can point to the same index. A branch that the evaluator skipped has no read. The text view groups related steps, while `graph.steps()` retains every recorded read, including a failed operand whose value turned out to be unnecessary.

Use `body()` for the selected formula, `value()` for the typed result and `violations()` for ordered causes. A supplied list element can already be a value, in which case there are no steps and `root()` returns `None`. Read the element's value directly from its outcome.

Steps identify the repository, spec, effective date, instance, enclosing positions and source spans. For list formulas, `pipeline` records the written commands in order. `row_keys` maps each keyed row path to the steps that read its key fields.

Serialize the graph with Serde to keep the same indices and step order. Rational values carry a sign flag and decimal strings for the numerator and denominator. For instance, negative one third is represented by `{"negative":true,"numerator":"1","denominator":"3"}`. The separate `formatted` field carries the display text.

## Calling the libraries

For execution in the same process, call `lemma_engine::compile_plan` with the source, selection and limits described below. It returns an `ExecutionPlan` after one admission and the constant checks. Continue at step 3. Use steps 1 and 2 when you need an editable or portable artifact.

1. Call `lemma_engine::compile` with a file label, source text, selection, Core limits and `lemma_engine::ResourceLimits` for parsing and lowering. Compilation checks Core admission before evaluating constant expressions. Errors include parser diagnostics, offending source ranges, dependency cycles and Core reports. An exported artifact must pass admission again on the receiving host.
2. Call `Artifact::load` with the host's limits. To transfer the calculation, use `Artifact::into_bytes` and load with `ExecutionPlan::from_bytes` in the receiving process. The JSON reader requires format 1, an exact workspace version match and an explicit byte ceiling. Both routes run Core admission. A rejected plan retains each Core report and its source range.
3. Reuse the resulting plan. Build a fresh `Input` for each request. Use `ExecutionPlan::key` with typed segments for applications, members and one-based row positions. Call `Input::supply` and then `ExecutionPlan::evaluate`. If the caller provides a selection instant with the request, use `evaluate_at` to check that it matches the artifact.
4. Read the root member's `outcome`, `explain`, `trace`, `query` or `must` on the answer. Use `Answer::violations` for the ordered caller paths, list positions and requirements. Keep IDs with their answer's heap. Use `Answer::keys` to test the physical keys of a caller path against a graph and `ExecutionPlan::caller_path` to translate a path back to the caller. A supplied row count replaces written rows, including when the count is zero.

The [conformance tests](src/compiler/tests.rs) include fresh-process loading, exact request keys, scoped version pins, dependency cycles and configured employee rows. Run them with `nix develop -c cargo nextest run -p lemma-engine`.

## Inputs and selection

A definition is identified by its repository, name and effective start. A use creates its own instance. A nested spec asks for its own open inputs. Each written row and each supplied row has its own descendants. A binding such as `-> with employer_rate: rate` deliberately shares the caller’s rate across copies. Supplying a different salary for the template leaves every row’s salary independent.

An unpinned use follows the selection instant. A dated use pins its whole subtree. A use with `-> effective filed` selects from the date read at `filed`. The chosen version and its unpinned descendants apply at that exact instant. A date preceding every version gives a `NO_VERSION_IN_FORCE` requirement. For a selectable instance the same public path can correspond to several internal keys. Supply it once with `ExecutionPlan::key`. Use `Answer::keys` to find which keys a dependency graph spells.

Declare `data now: date` when a rule needs the time. Each unbound copy asks separately. Use `Input::supply_instant` for UTC microseconds since 0001-01-01. Dates written without an offset use UTC. `Answer::date` returns the instant at a fixed offset of +00:00 and preserves microseconds. An invalid date returns a violation. Reading a duration as a date returns `ExpectedDate`.

A datum with minimum, maximum, decimal, text length or option constraints keeps its own request key. Rules and responses read the checked value. A closed numeric expression such as `1 / (2 - 2)` fails compilation. So does `data age: number -> minimum 18 -> with 17`. Supplying 17 to an open age input produces a violation when read. The first failing check supplies the stated requirement and its arguments. The labels are available in `lemma_engine::runtime::goal`. Options can come from literals or a rule in the declaring instance. A suggestion does not provide missing data. A rule can use `veto` or `veto "Amount exceeds the authorised limit"` in a branch. It needs a value branch to establish the result type. Only the chosen branch is evaluated. Read the authored text from `ViolationSource::message`.

## Histories

Use `compile_history` to calculate the history of one numeric rule over a finite interval. The selection instant is the inclusive start and `end` is exclusive. Declare shared input names explicitly in `History::shared`. An unshared input belongs to a particular period. Its application segment is the selected name followed by `@` and the period start in UTC microseconds. A July payment keeps the same key if March becomes relevant.

The compiled root exposes `periods` and `total`. Each row contains `start` and `end` in microseconds, the date range `period`, the selected instance `version` and the number, ratio or measured contribution `amount`. Use `answer.get("periods.1.amount")` for the first contribution. The total is the sum of the contributions. A rules-only consumer selected with `History::consumer` can apply its own calculation, for instance `periods -> sum (amount * ((upper(period) - lower(period)) / 1 day))`.

Use `compile_histories` with additional `HistoryOutput` declarations to read several rules of the same calculation in one plan. Give each list and total a unique name. A consumer can combine the totals while each list keeps its own boundaries. For instance, an annual fee can have one period while tax has three. Inside a period calculation, `version.annual_rate` reads the selected rate when the list requests `annual_rate`. Request a separate history for a rule with different dependencies.

A change contributes a boundary only while the requested calculation reads the changing spec. Two consecutive values can be equal and still have a boundary. A missing eligibility decision can leave the history unresolved. The compiled calculation discovers periods during evaluation. It follows the active version’s bindings and Boolean conditions. A change inside a list body contributes a boundary only for rows that the calculation visits. Filtering can skip a row. Any and all can stop at the deciding row. Replacing written rows also replaces their individual bindings.

## Lowering contracts

1. [Parsing and selection](src/compiler/resolve.rs) take an explicit document and root selection. Each declaration has a unique repository, name and effective start. Duplicate identities, absent fixed versions and recursive imports are located errors.
2. [Composition](src/compiler/lower.rs) builds a distinct scope per use. It resolves every reference in its owning scope and keeps binding expressions in the caller. Generated input checks retain the declared subject. Unsupported shapes and conflicting bindings are located errors.
3. [History](src/compiler/lower/history.rs) takes a nonempty interval. It uses only later candidate starts for continuations. Each requested rule has its own demand conditions. Unresolved conditions propagate their requirements through the calculation.
4. [Evidence generation](src/compiler/lower/evidence.rs) orders dependencies before consumers and emits source locations per occurrence. Cycles, incompatible operands and excessive expansion fail compilation. Core admission validates the completed IR before evaluation.

See the [runtime guide](documentation/runtime.md) for the execution and trust boundaries.

## Lists and keys

A scalar list accepts literal defaults or supplied values. A spec list accepts written rows or a replacement row count. The following calculation returns 52 from its written rows.

```lemma
spec tariff

data code:  number
data price: number


spec annual_return

uses tariff

data rates: tariff list
  -> key code
  -> with code: 10, price: 37
  -> with code: 20, price: 52

rule result:
  (rates -> find 20).price
```

On a numbered list, `rates -> find 2` selects the second row. An absent position produces `NO_ROW` with the requested number. A fractional position requires a whole number. A rule can give a numbered list a keyed view with `rule tariffs: rates -> key code`. Other rules still see the numbered `rates`.

A list declared as a rule is a catalog. Each written row has to bind every input, including those of nested uses. The same applies to a row appended by a rule. The compiler points to the row and missing field when a binding is incomplete.

A binding such as `uses report: ledger -> with lines: payments` passes the existing list. The open fields still belong to `payments`. In `uses report: ledger -> with lines: local, overseas`, each named use creates a new row with its explicit bindings. The first row asks for its own amount under `report.lines.1.amount`. Supplying the amount on `local` does not supply that row.

A spec can contain a list of its own type. For example, `data parts: component list` in `spec component` gives each component its own children. The default is an empty list. A recursive rule needs enough information to infer the result type. A circular sequence of bindings that requires infinitely many copies is a compile error.

Lookups share an index for each keyed list. A range key can match a point. Literal key checks compare fixed-offset times at the same instant and order range endpoints before checking half-open intervals. Duplicate keys, empty or overlapping key ranges and keys outside a literal option set are compilation errors. A duplicate introduced by request data produces a violation. Row positions in request paths are one-based, independent of the key fields. List calculations support filtering, sorting, top, first, last, count, sum, product, any and all. Scalar lists also support minimum, maximum and average.

A nested aggregate can read the row enclosing it. In `staff -> sum (payments -> sum (amount * staff.rate))`, each payment uses the rate of its own employee. Qualify names when more than one scope supplies the field. For a lookup, parenthesize the projection as in `staff -> sum ((payments -> find selected).amount)`.

## Repository inputs

Declare `global spec` to let all uses in one consuming repository read the same external input. The public key uses the declaration name even when a use has an alias. Each instance evaluates its own rules and defaults. Rows keep their own ordinary data. A new evaluation starts with a new input set.

```lemma
repo tax

spec threshold

uses lemma std

rule current:
  std.now >= 2025-01-01


repo payroll

spec salary

uses lemma std

uses local: tax threshold
  -> with std.now: std.now

uses independent: tax threshold

uses historical: tax threshold 2021
  -> with std.now: 2021-06-01

rule eligible:
  local.current

rule foreign:
  independent.current

rule previous:
  historical.current
```

Supply `std.now` for `eligible` and `tax.std.now` for `foreign`. The binding on `local` supplies the payroll date throughout that branch in `tax`. A nearer binding takes precedence. Entering another repository requires its own binding to carry the date further. The historical branch selects the version in force in 2021 and supplies June 1 for its calculation.

## Measures and dates

Import [`lemma std`](src/compiler/std.lemma) for standard units and the date input `std.now`. A calculation asks for that date only when it reads it. Selecting a spec version supplies no date to the calculation. A duration measures elapsed seconds. A calendar period counts months.

```lemma
spec trip

uses lemma std

data distance: std.length
data elapsed:  std.duration

rule speed:
  (distance / elapsed) as kilometer_per_hour as number
```

For a supplied distance, `std.length.kilometer` names the full unit. Use `std.kilometer` or `kilometer` when unambiguous. Core receives the original magnitude and a reference to the unit in its defining instance.

A unit size can read data in its own instance. For example, two invoices can each define a pound using a different exchange rate. To convert their combined amount, name the rate to use explicitly, as in `(first_bill.amount + second_bill.amount) as first_bill.money.gbp as number`. An ambiguous abbreviation is a compilation error.

[Unit resolution](src/compiler/lower/units.rs) checks compound factors and their defining instances before emitting the size expression. Constant abbreviations such as `kilonewton: 1000 newton` share the factors of the referenced unit. A cycle points to the participating declarations. For different factor lists within a measure, the compiler expands local constant units and checks the written and expanded products with Core’s exact arithmetic. For instance, a joule can be written as a newton times a meter or as a kilogram times a square meter divided by a square second. An alias can read a rate from its defining instance. Products can read different rates from several instances of one measure. The compiler reads the sizes before applying powers and multiplication in source order. When a table needs an exact size-one unit to express a product, the compiler can generate a private one. The runtime excludes private units from the caller interface and rejects attempts to supply them.

A field can inherit constraints from a selected spec. The active declaration supplies the bounds, option rules and unit table. A child can add units to a fixed imported measure. The compiler links renamed measures through direct typed projections, bindings and inherited types. It does not infer general equivalence between renamed compound factors. Extending a dynamically selected unit table, changing a ratio factor between selectable versions and resolving an inherited type through two independent dynamic selectors are outside the supported scope.

Dates without an offset use UTC. A fixed offset applies to the whole literal, including a year such as `2027+02:00`. Times retain their displacement from midnight. For instance, `23:00-02:00` stands 25 hours after UTC midnight. A time can cross a day boundary without wrapping.

Date arithmetic uses UTC. Adding a month or year keeps the time of day and clamps the day to the last day of the target month. Calendar shifts require whole months. A day is 24 elapsed hours. Calendar shifts inside a row use that row’s arguments. Calendar weeks begin on Monday. Relative periods read the local `now` datum.

## Supported scope

The compiler handles scalar numbers, ratios, text, booleans, dates, times, measures, numeric, ratio, time and date ranges, arithmetic, explicit rounding, mathematical functions, comparisons, conditions, local and qualified imports, nested bindings and projections. Inherited input checks run before local checks. Range checks can constrain the endpoints and the span separately.

A configured row can bind a nested member and still request its siblings independently. A row can select a nested spec from a local date. A selectable spec can declare a request list. A configured child can compute its binding from a shared parent value and an open row value. Lists using the same selectable template can have different keys. Key fields must stay open. A selectable row can add or drop inputs and nested imports. Each version applies its own defaults and constraints. A referenced member must resolve in every reachable version. Common nested imports must agree on which paths are bound. Nested imports inside the selectable input tree must have fixed or inherited selection. Nested lists can use scalar defaults, keyed child rows, and configured children that read their own parent’s fields. Written child rows must agree on positions and bindings across versions. A request can replace one parent’s children independently. Recursive configured row layouts and dynamic pins on child templates inside a selectable row are unsupported.

History accepts explicitly shared scalar inputs. Each requested contribution must be summable. Row conditions are evaluated in the selected row. If missing data prevents the calculation from determining which version it consulted, period discovery can remain unresolved. When the request replaces a scalar or list default, changes read only by the default do not split the period, even if the supplied and default values agree. A list prefix depends only on the items that the calculation actually reads. A history starting before the first version returns `VERSIONS_DO_NOT_COVER` with the requested start. Written spec rows can bind changing values independently. History is available through the compiler functions above.

The [compiler contracts](documentation/FRONTEND.md) describe selection, data paths and outcomes. The [Core proof](https://github.com/lemma/lemma/blob/main/engine/verification/VERIFIED.md) applies to admitted IR. The source translation and artifact codec are tested separately.

## Measuring performance

Run `cargo bench -p lemma-engine --bench evaluate --bench memory --bench scaling` inside the Nix shell. The evaluation cases reuse a plan and include building and checking each request. The memory cases count allocations and bytes allocated per call.

- `plan` measures compiling and loading an editable artifact. `direct_plan` measures compiling directly to an execution plan.
- `evaluate` reads a root outcome. `evaluate_explain` also requests an explanation for that outcome.
- The scaling cases vary the number of independent rules, chained rules, doubled references to a shared result and consecutive false guards. Compare successive doublings within each case.
