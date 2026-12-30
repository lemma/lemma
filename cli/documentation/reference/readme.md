---
nav_title: Reference
nav_order: 40
---

# Lemma Language Reference

Lemma syntax is meant to be hard to misuse. It favours readable keywords over punctuation, ignores insignificant whitespace (indentation is for people; newlines are optional), and treats identifiers as case-insensitive.

## Building blocks

Lemma can be written in `.lemma` files however you like. The CLI ignores file names and reads only what those files contain. A file may hold one `spec` or many, optionally organized under a `book`. Inside a spec, after an optional commentary, `data`, `uses` (optional `  -> with` bindings), `rule`, and `meta` may appear in any order.

A **property** is a name declared by `data`, `rule` or `uses`. For example, `uses customer` makes `customer` a property of the current spec. In `customer.age`, `age` is a property of the used spec.

### `book`

A `book <name>` declaration groups the specs that follow, until the next `book` line. You can leave out a `book` statement and the specs in your file join the default book with everything else that has no name. The name `lemma` is reserved for the embedded units stdlib (`uses lemma units`). See [Composing specs: Books](../learn/composing_specs.md#books).

### `spec`

`spec <name>` starts a namespace for data and rules. An optional effective datetime on the same line (`spec pricing 2026-01-01`) places that body on a temporal timeline. A name is one opaque token of `[A-Za-z0-9_/-]` characters (`spec employee/contract`, `spec nl/tax/brackets`); registry qualifiers add a leading `@` (`@iso/countries`). A spec or book name has no `.`: `.` separates path segments (`alias.Type`, `rates.usd_per_eur`). Versioning is temporal only: there is no version tag in the name. A file may contain several specs.

### `test spec` and `test`

A test spec checks a calculation with data supplied in the source. Use ordinary `uses` declarations to set up independent instances and `rule` for intermediate values. Each `test` names a Boolean assertion.

```lemma
spec shipping

data weight: number

rule cost:
  5
  unless weight > 10 then 12


test spec shipping_tests

uses light: shipping
  -> with weight: 2

uses heavy: shipping
  -> with weight: 15

rule base_price:
  5

test light_shipping:
  light.cost is base_price

test heavy_shipping:
  heavy.cost is 12
```

Only `true` passes. A false result, missing data or a veto fails the assertion. To check for an expected veto, write a Boolean assertion such as `test rejected: order.total is veto`. Missing data alone cannot satisfy that assertion.

A test spec must contain at least one test. A production spec cannot declare tests, and no spec can import a test suite. Production loading skips test bodies, so a failed assertion, missing test dependency or invalid test expression cannot block evaluation. Keep strings and commentary closed so that the next declaration can be located. The editor and test command validate local suites. Run them with [`lemma test`](cli.md#lemma-test).

### Commentary

The only documentation allowed inside source is a triple-quoted commentary block immediately after the `spec` line (after an optional effective datetime). There is no inline comment syntax like `#`, `//`, or `--`, to keep specs readable and avoid comments that may contradict the implementation. The goal is a single source of truth, after all.

```lemma
spec exams 2026-01-01
"""
This spec determines graduation.
"""

data score: number

rule graduates:
  score > 5
```

Commentary after `data`, `rule`, or any other keyword is a parse error.

### `meta`

`meta` attaches documentation metadata to a spec: citations, gazette references, case law, and similar links that explain where a rule comes from. Values are not used in evaluation. They appear on `show.meta`.

```lemma
spec overtime_pay 2004-08-02
"""
Maximum average weekly working time.
"""
meta title: "Working time: weekly average"
meta directive: "Directive 2003/88/EC, Article 6"

data hours_per_week: number

rule within_limit:
  hours_per_week <= 48
```

The right-hand side is a literal. Duplicate meta keys fail planning.

### `data`

`data` declares an input, a value or a definition that other data can extend. In `data age: number`, `age` names the data and `number` is its **data type**. If the caller supplies `42`, that is its **value**. Constraints and units chain with `->`. Details are under [Data](#data) and [Extending data](#extending-data).

### `rule`

A `rule` is a named computed value. Rules may reference data and other rules by name; the engine resolves dependencies. Conditional overrides use `unless` (next section).

## Unless clauses

A rule starts with a default expression and can optionally be overridden by any `unless <condition> then <result>` clauses. As the natural language implies, the last matching clause wins. Put general cases first and specific overrides later. This mimics how law, policies and contracts are often written down: in principle X applies, unless in specific case Y, then Z.

```lemma
spec order_discount

data quantity: number
data is_vip:   false

rule discount:
  0%
  unless quantity >= 10 then 10%
  unless quantity >= 50 then 20%
  unless is_vip         then 25%
```

Overrides stay flat: later rules can change outcomes by conditioning on earlier rules. There is no nesting and no encapsulation. Compose booleans with `and`, `or`, and `not`. More patterns: [Conditional logic](../learn/conditional_logic.md).

The example’s layout makes the `unless` chain read as a flat decision table. Last-match-wins removes the need for explicit negations, which keeps the table short and clear.

## Operators



### Arithmetic


| Operator | Description                                   | Example            |
| -------- | --------------------------------------------- | ------------------ |
| `+`      | Addition                                      | `price + tax`      |
| `-`      | Subtraction                                   | `total - discount` |
| `*`      | Multiplication                                | `price * quantity` |
| `/`      | Division (exact rational)                     | `total / count`    |
| `mod`    | Remainder, floored (sign follows the divisor) | `value mod 10`     |
| `^`      | Exponentiation                                | `base ^ exponent`  |


**Modulo**: `a mod b` takes two numbers. It is floored: `a == floor(a / b) * b + (a mod b)`. Negative operands: `-7 mod 3` = `2`, `7 mod -3` = `-2`. A ratio or a measure on either side, including a `data` or `rule` reference, is a planning error. `%` is the percent suffix only (`50%`), so a number before `%` is a percent literal and `7 % 3` is a parse error.

**Rounding**: `x -> round`, `x -> floor` and `x -> ceil` round a number to an integer. An exact half goes away from zero: `5 / 2 -> round` is `3`, `-5 / 2 -> round` is `-3`. With a step, `x -> round <step>`, `x -> floor <step>` and `x -> ceil <step>` round to a whole multiple of the step: `price -> round 0.05 eur` rounds to the nearest 5 cent, `duration -> ceil 15 minute` rounds up to the next quarter hour, `rate -> floor 0.1 percent` rounds down to a tenth of a percent, and `x -> round 0.01` rounds a number to two decimals. The step is a positive literal of the same kind as `x`: a number for a number, a ratio for a ratio, and a measure of the same family (or the same dimensions) for a measure. The result has the step's unit, so `weight -> round 1 kilogram` is in kilogram even when `weight` was in gram. Without a step, a measure or ratio is a planning error that suggests one with a unit (`price -> round 1 eur`), because the integer to round to depends on the unit. A step that is not a literal, is zero or negative, or does not fit `x` is a planning error. A step followed by a comparison takes the call form: `price -> round(0.05 eur) > 10 eur`. Prefix `round(x)`, `floor(x)` and `ceil(x)` are parse errors that suggest `x -> round`.

### Comparison


| Operator      | Description          | Example                       |
| ------------- | -------------------- | ----------------------------- |
| `>`           | Greater than         | `age > 18`                    |
| `<`           | Less than            | `price < 100`                 |
| `>=`          | Greater or equal     | `score >= 70`                 |
| `<=`          | Less or equal        | `weight <= 50`                |
| `is`          | Equal                | `status is "approved"`        |
| `is not`      | Not equal            | `status is not "cancelled"`   |


Equality is `is` **/** `is not` **only**. There is no `=`, `==`, or `!=`.

See [Veto](../learn/types_and_units.md#veto) to learn more about `veto` with forms and examples.

### Logical


| Operator | Description | Example                       |
| -------- | ----------- | ----------------------------- |
| `or`     | Logical OR  | `is_adult or has_guardian`    |
| `and`    | Logical AND | `is_valid and not is_blocked` |
| `not`    | Logical NOT | `not is_suspended`, `not(score >= 70)` |


`or` binds looser than `and`: `a or b and c` is `a or (b and c)`. `not` binds tighter than both: `not a or b` is `(not a) or b`, and `not a and b` is `(not a) and b`. `not(a or b)` negates the whole disjunction.

`and` and `or` are order-independent for their absorbing operand. A `false` operand decides `and`, and a `true` operand decides `or`, whatever the other operands are, so a missing or vetoed sibling does not matter. Without an absorbing operand, the result includes every distinct cause from the missing or vetoed operands, in first-read order. A repeated cause appears only once.

### Mathematical

Mathematical prefix operators take one signed operand. They bind more tightly than `as`, powers, arithmetic, commands and comparisons. For example, `sqrt amount + 2` adds 2 to the square root, while `sqrt (amount + 2)` takes the square root of the sum. Both `sqrt(amount)` and `sqrt amount` are valid. The formatter uses the bare form when possible.

Prefixes compose from right to left. In `sqrt abs -amount + 2`, negation happens first, then absolute value, then square root, then addition. A sign also binds before exponentiation, so `-2 ^ 2` gives 4. Write `-(2 ^ 2)` for negative 4.

A bare range operand takes one factor on each side of `...`. For example, `lower 5...10 + 2` gives 7. To calculate an endpoint inside the range, write `lower (5...10 + 2)` or `lower 5...(10 + 2)`. Parentheses also distinguish `abs weight as gram` from `abs (weight as gram)`.

Logical `not` keeps its own argument rules. Use `not(a) and b` or `not (a and b)` to specify the grouping. The forms `not a and b`, `not x > 3` and `not x -> any` are rejected.

`sqrt`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `log` and `exp` require a **number**. `abs` also accepts a **measure** or a **ratio**, and the unit is preserved. Rounding is postfix only (see **Rounding**). `lower` and `upper` require a **range** (see [Range endpoints](#range-endpoints)).


| Operator | Description                     | Example                         |
| -------- | ------------------------------- | ------------------------------- |
| `sqrt`   | Square root                     | `sqrt(value)` or `sqrt value`   |
| `sin`    | Sine                            | `sin(angle)` or `sin angle`     |
| `cos`    | Cosine                          | `cos(angle)` or `cos angle`     |
| `tan`    | Tangent                         | `tan(angle)` or `tan angle`     |
| `asin`   | Inverse sine                    | `asin(value)` or `asin value`   |
| `acos`   | Inverse cosine                  | `acos(value)` or `acos value`   |
| `atan`   | Inverse tangent                 | `atan(value)` or `atan value`   |
| `log`    | Natural logarithm               | `log(value)` or `log value`     |
| `exp`    | Exponential                     | `exp(value)` or `exp value`     |
| `abs`    | Absolute value (measures and ratios too, no unit needed) | `abs(value)` or `abs value` |
| `lower`  | Smaller endpoint of a range     | `lower(5...10)` or `lower period` |
| `upper`  | Larger endpoint of a range (excluded) | `upper(5...10)` or `upper period` |




### Type cast (`as`)

Chained casts nest from left to right: `expr as unit as unit … as number`.


| Form        | Description                                                                         | Example                                      |
| ----------- | ----------------------------------------------------------------------------------- | -------------------------------------------- |
| `as <unit>` | Convert or construct a measure/ratio in that unit                                   | `mass as gram`, `5 as eur`, `rate as hour`  |
| `as number` | Strip to raw magnitude (requires explicit unit on prior step for quantities/ranges) | `10 eur as number`, `span as day as number` |
| `as time`   | Time-of-day from a `date` (or identity on `time`); date-only yields midnight        | `now as time`, `2024-06-01 as time`          |

`<unit>` may be bare (`eur`) or qualified (`money.eur`, `units.mass.kilogram`). Optionally qualify; must qualify when the bare name is ambiguous in scope: see [Qualifying units](#qualifying-units).

Same-family conversion applies factors (`2 kilogram as gram` → `2000 gram`). A conversion across dimensions (`5 eur as kilogram`) is a planning Error: there is no relabel. Write the step out instead: `(amount as eur as number) * 1 kilogram`.

`as` binds tighter than `*`, `/`, and `mod`. In `balance / rate as month`, the `as month` applies to `rate`, not to the quotient. To convert the result of an arithmetic expression, use parentheses: `(balance / rate) as month`.

Literal quantities and ratios carry an explicit unit, so `10 eur as number` and `25% as number` plan without an extra unit step. Named data references need the full chain: `amount as eur as number`, not `amount as number`.

Date, measure, and **time** ranges cannot use bare `as number` (unit is ambiguous). Project span width with `as <unit> as number`, e.g. `start...end as day as number`, `(09:00...17:00) as hour as number`, `(30 kilogram...35 kilogram) as stone as number`. Calendar span units are singular `year` and `month`. Duration span units (`day`, `hour`, `second`, …) require `uses lemma units` when not declared locally.

Number ranges allow bare `as number` (span width with no unit).

### Precedence

Lower binds looser. Use parentheses when an operand would otherwise bind too tightly.


| Level | Constructs |
| ----- | ---------- |
| Lowest | `or` |
| | `and` |
| | `not` (see [Mathematical](#mathematical) for its argument) |
| | Comparisons (`>`, `<`, `>=`, `<=`, `is`, `is not`), `in`, date predicates |
| | `->` commands (see [Lists](#lists) and **Rounding**) |
| | `+`, `-` |
| | `*`, `/`, `mod` |
| | `^` |
| | `as` |
| | Mathematical prefixes (`sqrt`, `abs`, `lower`, `upper`, …) and unary signs (`+`, `-`) |
| | `...` (range literal, with the endpoint rules below) |
| Highest | Atoms, `veto`, `now`, `past`/`future` windows |


A range can include addition and subtraction in either endpoint. For example, `5 + 3...10` is `8...10`, and `5 + 3...10 + 3` is `8...13`.

So `balance / rate as month` parses as `balance / (rate as month)`, and `rate * a...b` parses as `rate * (a...b)` because `...` binds tighter than `*`. Write `(rate * a)...b` when the product should be a range endpoint.

`...` also binds tighter than a prefix operator, so `lower 5...10` is the lower end of `5...10`, not a range from `lower 5`. `past` / `future` are not prefix operators: `past 7 day + 1 day` still includes the sum.

## Using other Specs

Specs are composed with `uses` and `  -> with` bindings under each import. There is no inheritance. For unpinned versus pinned imports, version selection, coverage, and interface checks, see [Composing specs](../learn/composing_specs.md).

Write `uses spec_name` to import with an alias equal to the full target name, or `uses alias: spec_name` for an explicit alias. Add an effective datetime after the target to pin that edge (`uses spec_name 2025-01-01`, or a bare year `YYYY` for that year's Jan 1 00:00). Versioning is temporal only: multiple rows of the same name with different `effective_from` datetimes.

### Temporal versions

The same spec **name** may appear several times with different effective datetimes. Each row is immutable; you add a new row on the timeline instead of editing history in place.

```lemma
spec points

data base_points: 100
```

```lemma
spec points 2025-01-01

data base_points: 120
```

```lemma
spec order

uses p: points

rule total:
  p.base_points
```

Evaluating `order` before 2025-01-01 uses `base_points: 100`; from 2025-01-01 onward, `120`. See [Composing specs](../learn/composing_specs.md) for unpinned vs pinned imports.

### Pinning and evaluation instant


| Mechanism         | Syntax                                                                        | Effect                                                            |
| ----------------- | ----------------------------------------------------------------------------- | ----------------------------------------------------------------- |
| **Spec row**      | `spec points 2025-01-01`                                                      | Declares a body effective from that datetime                      |
| **Pinned import** | `uses f: finance 2025-06-01` or `uses f: finance 2025`                        | Locks the dependency (and its transitive imports) to that instant |
| **Evaluation instant**   | `lemma evaluate points now=2026-03-15 --effective 2025-03-01` (CLI) or **Accept-Datetime** (HTTP) | Picks which temporal row of the **root spec** is active           |


Bare year on a pin (`2025`) means that year's Jan 1 00:00, same as datetime literals. The evaluation instant (`--effective` / Accept-Datetime) always resolves to a precise datetime: date-only forms become UTC midnight at the start of that period (`2025` → `2025-01-01T00:00:00Z`, `2025-03-01` → `2025-03-01T00:00:00Z`). HTTP details for Accept-Datetime, `Vary`, and `Memento-Datetime`: [CLI: API Defaults](cli.md#api-defaults).

### Self-reference restriction

A spec may depend on an **earlier temporal body with the same base name** when the
reference resolves to a **different** `effective_from` row (planning compares spec
bodies by identity, not by bare name):

```lemma
spec finance 2026-01-01

data rate: 1
```

```lemma
spec finance 2027-01-01

uses finance 2026-01-01

rule ok:
  finance.rate
```

Both `uses finance 2026-01-01` (implicit alias) and `uses prev: finance 2026-01-01`
(explicit alias) are valid. Qualified access uses the import alias (`finance.rate` or
`prev.rate`).

Planning **rejects** a reference that resolves to the **same** spec body, for example
`spec finance` with `uses finance`, or `spec finance 2026-01-01` with
`uses finance 2026-01-01`. Dependency cycles across temporal rows (for example 2026
depending on 2027 while 2027 depends on 2026) are rejected as spec dependency cycles.

### LemmaBase references

LemmaBase books use the `@` prefix:

```lemma
spec ledger_spec

uses iso: @iso/countries alpha2

data country: iso.code
```

### Cross-book references

Local multi-book workspaces qualify the target with a book name (no `@`):

```lemma
book accounting

spec invoice

data amount: number
```

```lemma
book billing

spec statement

uses inv: accounting invoice

rule total:
  inv.amount
```

`uses inv: accounting invoice` imports `invoice` from the `accounting` book. LemmaBase imports keep the `@` form (`uses iso: @iso/countries alpha2`). See [Composing specs: Books](../learn/composing_specs.md#books).

### Unpinned vs pinned imports

An **unpinned** import (`uses p: policy`) follows the dependency's timeline: it selects the version in force at the consumer's effective instant, and resolved values can change when the dependency gains a new row. A **pinned** import (`uses f: finance 2025-06-01`) freezes that edge (and its transitive imports) to the body active at that instant. A **dynamic** pin (`uses iso: alpha2` with `-> effective birth_date`) chooses the body at evaluation from a local date or datetime data or rule; dependency version dates do not split the consumer. Every version an import can select must provide what the consumer uses (the names it reads and binds, their types, and the units it names); help text, constraints and units the consumer does not name may differ across versions, and measures from different versions meet at their shared units, of which one must have a fixed value. Coverage gaps, and the interface compatibility of every version an import can select, are checked at planning: details in [Composing specs](../learn/composing_specs.md#unpinned-vs-pinned-uses).

### Reusing a plan across dates

In Rust, `Engine::plan` prepares the requested spec family. The date passed to it is the default for `Plan::evaluate` and plan metadata. Use `Plan::evaluate_at` to run the same plan at another covered date. Each request uses the inputs and outputs of the root version in force on that date. A request before the first version fails with a selection error.

A saved plan has the same behavior. When working directly with `ExecutionPlan`, use `key_at` and `label_at` for the date passed to `evaluate_at`. An older artifact without a selection window supports only its original instant.

### `uses` and imported types

Bring another spec into scope with `uses <alias>: <target>` (optional effective datetime on the target). Extend data declared there through the alias, as in `data x: alias.name`. A bare name that an import declares is a planning error naming the qualified form(s). Temporal pins belong on the `uses` line.

```lemma
spec base_types

data currency: text
  -> option "EUR"
  -> option "USD"
```

```lemma
spec pricing

data rate: ratio
  -> maximum 100%
```

```lemma
spec product_pricing

uses base: base_types

uses rates: pricing

data currency: base.currency
data discount_rate: rates.rate
  -> maximum 50%
```

Pin which temporal version of a dependency applies for that edge:

```lemma
spec finance 2026-01-01

data money: measure
  -> unit eur: 1.00
```

```lemma
spec accounts

uses fin: finance 2026-01-15

data wallet: fin.money
```

An import without a per-edge pin selects among the dependency's temporal versions by the consumer's effective instant; a pinned edge such as `fin: finance 2026-01-15` uses one version.

### Setting data on an imported spec (`uses` block)

Under a `uses` line, `  -> with path: value` binds a data slot or nested import of the imported spec. The path is relative to that import (no alias prefix). Several pairs on one line are comma-separated (`-> with name: "Ada", monthly_salary: 7_500`). Standalone `with alias.field: …` is a parse error; nest under `uses`. Use `data` for local slots.

A nested import accepts an instance of the same book, spec and effective version. In `uses shipping`, the binding `-> with rates: contract` supplies the open inputs of `shipping.rates` from `contract`. The receiving import must have no existing bindings. Even if the two instances bind different fields, planning rejects the whole-instance assignment. See [Passing an instance to another import](../learn/composing_specs.md#passing-an-instance-to-another-import).

An instance list accepts local import names, one instance-valued reference, or one list-valued reference. A nested import such as `-> with items: template.inner` or a rule such as `-> with items: template.chosen` supplies a sealed one-row list. The instance keeps its inputs at the source.

For local import names, `-> with components: spoke` adds one row and `-> with components: rim, hub, spoke` adds three rows in that comma order. Each alias row is a copy of the named instance: it lives under the list's own path (`components.1`) and its bindings are a copy of that instance's `-> with` bindings. An open field inherits the source input. For a row copied from `spoke`, supplying `components.1.weight` overrides `spoke.weight` for that row alone. A list reference (`-> with items: holder.items`, `-> with rows: catalog.rows`) seals the slot to that list value; evaluation data cannot replace it. The `uses` declarations may appear before or after an alias binding. Repeating a name is valid on a numbered list. On a list with `-> key`, the copied literal keys must be unique; conflicts are planning errors.

Every bound slot is sealed: evaluation data for it is a request error. Only data a `uses` leaves unbound can be supplied at evaluate.

Constraint chains (`-> ...`) on binding values are not allowed; they belong on `data`.

```lemma
spec base_employee

data name:           text
data monthly_salary: number
```

```lemma
spec specific_employee

uses employee: base_employee
  -> with name: "Alice Smith"
  -> with monthly_salary: 7_500

rule employee_summary:
  employee.name
```

### Book inputs (`uses global`)

Write `uses global rates` to share the input `rates.usd_per_eur` across consumers in the same book, including list rows. With `uses global purchase: rates`, the shared key is `purchase.usd_per_eur`. Each global alias must resolve to one target book and spec in a plan. Different effective versions have separate keys.

Two global aliases such as `purchase` and `sale` can import the same spec with independent inputs. An ordinary `uses rates` stays local. Rules and ordinary descendants remain local to each instance.

A different book has its own inputs. Use `-> with` to supply a field to a branch. A nearer explicit binding takes precedence over an inherited binding, which takes precedence over the book input. If the chosen expression has missing data or a violation, that is the result.

### A rule can return a spec instance

A rule body may be a `uses` alias. The result is that instance. Dot on the rule reads the chosen instance's data or rules, the same way dot reads a `uses` alias. A name read through the rule (`top_bracket.rate`) must exist in every spec version the branches can select, with compatible data types there (see [Interface compatibility](../learn/composing_specs.md#interface-compatibility-contract-changes)), else planning fails. A spec instance is not a number or text: arithmetic, comparison, and `with` reject it.

```lemma
spec tax_bracket

data rate: ratio


spec income_tax

uses basic: tax_bracket
  -> with rate: 36%

uses higher: tax_bracket
  -> with rate: 37%

data high_income: boolean

rule top_bracket:
  basic
  unless high_income then higher

rule marginal_rate:
  top_bracket.rate
```

The API result is the whole instance: spec name, resolved effective date, every data value as evaluation-data text, and every rule result. Evaluating the spec again with those data values at the same effective instant reproduces the rule results. Returning a bare alias uses none of the imported spec's data or rules: only the names read through the rule are used, so other data and rules may change between versions.

Read imported data or rules in expressions without `with` when you do not need to override values:

```lemma
spec inner

data x: 1
```

```lemma
spec outer

uses inner

rule r:
  inner.x
```



### Scenario parameters (same import, different values)

```lemma
spec pricing

data price:    100
data discount: 0%

rule final_price:
  price * (100% - discount)
```

```lemma
spec scenarios

uses retail: pricing
  -> with discount: 5%

uses wholesale: pricing
  -> with discount: 15%
  -> with price: 80

rule retail_final:
  retail.final_price

rule wholesale_final:
  wholesale.final_price
```



### Binding with a local source

When the RHS is a name in the enclosing spec (not a dotted import path), the LHS must still be an import path:

```lemma
spec inner

data slot: number
  -> minimum 0
  -> maximum 100
```

```lemma
spec outer

uses i: inner
  -> with slot: src

data src: number
  -> suggest 42

rule r:
  i.slot
```

By contrast, `data x: someident` declares `x` with `someident` as its parent type: it points at another `data` declaration rather than copying that declaration's value.

## Primitive types

Lemma provides these primitive types:

- `boolean` - true/false values
- `number` - dimensionless numeric values (no units)
- `number range` - half-open numeric intervals
- `measure` - numeric values with units (mass, money, time periods via `units.duration`, etc.)
- `measure range` - half-open intervals with measure endpoints in one unit family
- `text` - string values
- `date` - ISO 8601 dates
- `date range` - half-open date/datetime intervals
- `time` - time values
- `time range` - half-open time-of-day intervals (`09:00...17:00`)
- `ratio` - proportional values (percent, permille)
- `ratio range` - half-open ratio intervals

Numbers are stored and computed as **exact rationals** (ℚ); API output is a **decimal string**. See [Numeric precision](../learn/precision.md).

### Number literals

- Integers and decimals: `42`, `3.14`, `75_000` (underscores are digit separators)
- Scientific notation: `1.23e10`, `5e-3`

## Ranges

Ranges express **half-open** intervals: **lower inclusive, upper exclusive**. Containment uses `in`:

```lemma
spec membership_bands

uses lemma units

data age:   25 year
data score: 50
data event: 2024-03-15

rule adult:
  age in 18 year...67 year

rule in_band:
  score in 0...100

rule in_period:
  event in 2024-01-01...2024-06-15
```

At the upper bound, `in` is false (`67 year` is not inside `18 year...67 year`).

### Range kinds


| Type            | Endpoints                                                   | Typical use                               |
| --------------- | ----------------------------------------------------------- | ----------------------------------------- |
| `date range`    | Dates or datetimes (`2024-01-01...2024-06-15`)              | Employment periods, billing windows       |
| `time range`    | Times (`09:00...17:00`)                                     | Business hour, shift windows             |
| `number range`  | Dimensionless numbers (`0...100`)                           | Scores, tiers                             |
| `measure range` | Quantities in one unit family (`30 kilogram...35 kilogram`) | Weight bands, duration bands, money bands |
| `ratio range`   | Ratios (`0%...50%`)                                         | Allowed discount bands                    |


Any **rangeable named measure type** can also be declared with a `range` suffix, e.g. `data estimated: money range` or `data band: units.calendar range -> suggest 18 year...67 year`.

**Calendar intervals** use month/year units from `uses lemma units` (`units.calendar`). Inline literals (`18 year...67 year`) and `in` work like other ranges. Endpoints must be calendar units (`year`, `month`). Do not mix calendar and duration units in one literal (`12 year...7 day` is a planning error). Do not mix dates and calendar endpoints (`2024-01-01...18 year` is rejected).

**Time ranges** are half-open like all ranges. Endpoints must share the same timezone (including both absent). Literal order does not imply midnight wraparound: `22:00...02:00` is ordered `[02:00, 22:00)` with an 20-hour span, not an overnight window. A `date` may be tested with `in` a time range: the date's clock is projected the same way as `date as time` (so `now in shift` equals `now as time in shift`).

Declare range slots on `data`:

```lemma
spec range_slots

uses lemma units

data band: units.calendar range
  -> suggest 18 year...67 year

data window: time range
  -> suggest 09:00:00...17:00:00

data period: date range
  -> suggest 2024-01-01...2024-12-31

data tier: number range
  -> suggest 0...100
```

**Data commands** on range types: `help`, `suggest`. Ranges take no `unit` rows: units belong to a `measure` or `ratio` type, and a range over it is written `<type> range`.

### Span: `(lo...hi) as <unit>`

Use `as` to get the **width** of an interval in the target unit. Parentheses around a range literal are optional.

```lemma
spec range_spans

uses lemma units

rule days_between:
  2024-06-01...2024-06-15 as day

rule width_kg:
  30 kilogram...35 kilogram as kilogram

rule span_years:
  1990-05-20...2024-06-15 as year
```


| Range type                                                         | `as` targets (examples)                                        | Notes                                                                 |
| ------------------------------------------------------------------ | -------------------------------------------------------------- | --------------------------------------------------------------------- |
| **date range**                                                     | `day`, `month`, `year`, duration units, calendar units      | Calendar-aware where applicable                                       |
| **time range**                                                     | Duration units only (`hour`, `minute`, `second`, …)         | No calendar units; bare `as number` rejected                          |
| **number range**                                                   | `number`, duration units                                       |                                                                       |
| **measure range**                                                  | Same-family measure units (mass, money, duration, calendar, …) | Cross-family span (e.g. mass range `as day`) is rejected at planning |
| **ratio range**                                                    | Units of the element ratio type (`percent`, …)                 |                                                                       |
| **calendar interval** (inline literal or `units.calendar` suggestion) | Same-family calendar units                                     | Span uses month/year arithmetic                                       |




### Range arithmetic and comparison

Ranges support comparison and arithmetic consistent with their kind.

`+` and `-` on the **right endpoint** are part of the range literal (endpoint extension):

```lemma
spec range_arithmetic

uses lemma units

data start:  date
data length: units.calendar

rule long_enough:
  2024-06-01...2024-06-15 >= 7 day

rule shifted:
  18 year...(67 year + 2 year)

rule extended:
  2024-01-01...(2024-06-15 + 1 month)

rule membership:
  now in start...(start + length)

rule span_days:
  2024-02-15...2024-03-15 as day + 3 day
```

The `span_days` rule converts the 29-day span to days and adds three days, giving `32 day`. To add directly to a numeric range’s width, group the range first. For example, `(5 + 3...10) + 3` gives `5` because the range has width two.

### Range endpoints

`lower` and `upper` are prefix operators. `lower` returns the smaller endpoint (included). `upper` returns the larger endpoint, which is still excluded: `upper(18 year...67 year)` is `67 year`, and that value is not `in` the range.

Written order is not the stored order. `lower(10...5)` is `5` and `upper(10...5)` is `10`, the same order `in` uses.

The result has the endpoint's type. A `date range` gives a `date`, a `time range` a `time`, a `number range` a `number`. A `money range` gives `money`, and the endpoint keeps the unit it was written in (`lower(10 eur...40 eur)` is `10 eur`).

```lemma
spec employment

data period: date range

rule starts:
  lower period

rule ends:
  upper period
```

`lower` and `upper` are reserved names. They remain valid as the constraint commands `-> lower` and `-> upper`, which limit which endpoints a range slot may hold. Those commands are not the operators.

Date endpoints can be built from separate `date` values: `hire_date...today`.

For duration quantities, import SI types with `uses lemma units` so literals like `8 hour` and `7 day` resolve. Declare duration slots with `data elapsed: duration` (or qualified `units.duration`). Calendar periods (`25 year`, `18 year...67 year`) use `calendar` (or `units.calendar`).

## Lists

A list is an ordered sequence of rows. Its rows are values of one data type, or spec instances, which may have different Specs. See [Lists](../learn/lists.md) in the learn guide for a walkthrough.

### Declarations

| Form | Rows | Overridable |
|------|------|-------------|
| `data x: V list` | values of data type `V` (`money list`, `date range list`) | yes (whole list and/or dotted rows) |
| `data vehicles: van list` | instances of the imported `van` | yes (whole list or individual unbound fields, including fields set by `-> add`) |
| `data vehicles: spec list -> options van, bicycle` | caller selects one declared import per row | yes |
| `rule x: V list -> add ...` | fixed values | no |
| `rule x: spec list -> add ada, order` | the named instances, of any Spec | no |
| `rule x: <list expression>` | computed / sealed catalog | no |

- An instance list names the local import in both data and rules. With `uses mybook van`, write `data vehicles: van list`. With `uses vehicle: mybook van`, write `vehicle list`. A recursive list can name its enclosing Spec directly.
- A row supplied to an imported list must match the selected book, Spec and effective start. An unpinned import follows its parent. Each row has its own inputs and bindings.
- Pin and `@book` stay on `uses`: `uses tax_bracket 2024` then `data brackets: tax_bracket list`; `uses @carrier/tariffs rate 2025-06-01` then `data rates: rate list`.
- A list without rows is empty. A list is never missing data.
- In a type position, a **`uses` Spec alias** or a **`data` instance list** names row fields: `data ordered: menu_item.drink` and `data ordered: menu.drink`. A list-valued rule is not a type path. A type with a unit that row data sizes is named through the `uses` alias in `data` (see [Qualifying units](#qualifying-units)). In an expression, a dot on a list alias is allowed only inside a command argument, where it names the current row.

### Rows: `-> add`

Use `-> add` to append rows to a list. Only a `uses` declaration accepts `-> with`. A typed scalar accepts `-> default` for a value the caller can override. Both `add` and `default` remain available as names outside command position.

```lemma
spec rows

data money: measure
  -> unit eur: 1.00

data fares: money list
  -> add 89 eur, 120 eur
  -> add 64 eur
```

- On any data list, `-> minimum 1` requires at least one row and `-> maximum 12` permits at most twelve. Both bounds are inclusive. Each takes a nonnegative whole number up to 4294967295. A named list inherits its parent’s limits. A minimum greater than the maximum is a planning error.
- The engine checks the list used in the evaluation, including written rows when the caller omits the list. An out-of-bounds count produces a violation on the list. The request schema exposes the limits as `minItems` and `maxItems`.
- On a value list, `-> add` takes comma-separated values: literals, or names of data and rules.
- On an instance list, `-> add field: value, field: value` adds one inline row. Fields are paths relative to the row Spec (`product.price`). On a data list these values are defaults. For example, `items.1.product.price` replaces only the price in the first row. A row may also continue over several lines after each comma.
- `-> add ada, grace` adds named instances, declared with `uses`, as rows. Open fields inherit inputs from the named instance. A row override such as `staff.1.salary` takes precedence over `ada.salary`. Bindings on the list template apply to every row. Writing the same field on both the template and the source is a planning error. One `-> add` cannot mix field pairs and references.
- In a Rule, `spec list` can combine named instances of different Specs, and `unless` branches may return lists of different Specs. Each row keeps its own Spec. A property that is read (`vehicles -> sum cost`) must exist in every Spec that the rows can have, with compatible data types; otherwise planning fails and names the property and the Spec. Properties are matched by name. A name that only some of the Specs have is not a row property when the enclosing Spec defines that name: it then means the enclosing value.
- In Data, `spec list` requires one or more local import names. Write `-> options van, bicycle` or repeat `-> option van` and `-> option bicycle`. Each supplied row names its import in `spec`, as in `{"spec":"van","payload":900}`. The import keeps its version selection and bindings. Only the selected import receives that row's inputs.
- In a Rule, `spec list` holds the named instances of its `-> add` lines and is an error without them. A typed constructor such as `van list -> add payload: 900` accepts field pairs and instances of that selected Spec only.
- `-> add` only appends; it never replaces a row. In a Rule, `fares -> add 64 eur` appends to the current value of `fares`.
- A binding such as `uses order: cart -> with items.2.price: 7` sets the price on the second row written in the cart Spec, replacing any price given by `-> add`. Requests may still supply open fields such as `order.items.1.price`. Replacing the list or overwriting the bound price is an error.
- A Rule that constructs a row can omit fields its consumers never read. If a reader needs a field without a binding or default, planning fails.
- A Spec may declare a list of its own rows (`data components: part list` inside `spec part`). Such a self-list has no source rows. Single-instance self-reference stays an error.

### Keys

- `-> key field, field` (instance lists of one Spec only; at most once, before the first `-> add`) identifies rows by those fields of the row Spec. Dotted key fields are an error.
- Without `-> key`, rows are numbered `1` to `n` in row order. Value lists are always numbered.
- In source rows, a duplicate key, or overlapping ranges on a range key, is a planning error. When a key field has options, each row key must be one of those options; options need not all have a row.
- In evaluation-data rows, a duplicate key, an invalid option or overlapping ranges vetoes the whole list.
- `find` with no matching row vetoes. A range key matches by containment, with unit conversion as `in` does.

### Commands

List commands are postfix `->` expressions in Rules and `unless` results. On a `data` declaration they are a planning error. A command takes its argument bare when the argument is one operand (`staff -> sum bonus`). Otherwise it uses the call form (`lines -> sum(qty * price)`), with several arguments comma-separated inside the parentheses. `->` binds looser than `+`, `-`, `*`, `/`, `mod`, `^` and `as`, and tighter than comparisons, `in`, `not`, `and` and `or`: `a + b -> sum x` is `(a + b) -> sum x`, and `items -> count > 0` is `(items -> count) > 0`. An arithmetic operator after a command is a parse error that asks for parentheses around the command: write `(fares -> sum) - 5 eur`. A bare argument followed by a comparison is a parse error too: write `staff -> sum(bonus) > 500 eur`.

| Command | Value list | Instance list | Result |
|---------|-----------|---------------|--------|
| `sum`, `avg` | no argument | expression | number, measure or ratio |
| `product` | no argument | expression | number or ratio |
| `min`, `max` | no argument | expression | ordered value |
| `count` | no argument | no argument | number |
| `any`, `all` | `op value` | condition | boolean |
| `where` | `op value` | condition | same list type |
| `sort [asc\|desc]` | no argument | expression | same list type, stable |
| `top n` | `n` | `n` | same list type, first `n` rows |
| `find` | row number | one value per key field | row |
| `first`, `last` | no argument | no argument | row |
| `add` | values | field pairs | same list type |

- A value-list condition is a comparison with the row value as left operand: `fares -> where >= 100 eur`, `fares -> where in 100 eur...200 eur`, `codes -> any is "A1"`. Compound `and` / `or` needs call form: `fares -> where(> 5 or is 3)`, `fares -> where((> 5 and < 10) or is 3)`. Bare `where > 5 or is 3` is a parse error. Chained `where` commands still mean conjunction. An instance-list predicate is an ordinary boolean row expression: `people -> where(adult or guardian)`. Commas are not disjunction.
- In an instance-list argument, the row's Data and Rules and the enclosing Spec's names are in scope. A name defined on both sides must be qualified with the list name (`components.quantity`). A path that starts with a list name and has more than one valid reading, such as `parts.share` inside `parts.parts -> sum ...`, is a planning error; write the list in full (`parts.parts.share`).
- `top n` takes a literal or a reference of type `number`. A reference that is not a whole number of at least 0 vetoes.
- Row values are read with a dot: `selected_drink.price`, `(staff -> sort salary desc -> first).bonus`. If that property is a `uses` instance, it remains bound to the selected row and can be read or returned: `(lines -> first).item.price`, `(lines -> first).item`.
- Veto: `avg`, `product`, `min`, `max`, `first`, `last` on an empty list; `find` with no row. If any row vetoes, the reduction or filter vetoes with the first such row's reason. `sum` over no rows is 0, `count` is 0, `any` is false, `all` is true, `where` gives an empty list.

### Reserved keywords

`list`, `key`, `find`, `first`, `last`, `sum`, `avg`, `product`, `count`, `min`, `max`, `any`, `all`, `where`, `sort`, `top`, `asc`, `desc`, `is`, `past`, `future`, `permille`, `mod`, `or`, `that` and `global` are reserved in any case. They cannot be data, rule, spec, alias or unit names.

### Evaluation data and results

- A list is one input key with an array that replaces every source row: literal strings for a value list, objects keyed by row data names for an instance list. A dotted input such as `fares.2` changes the second value in a source list. Use `staff.2.salary` to change an open field of the second instance. Positions start at 1. All other rows retain their defaults. Sending both the whole list and a dotted key for the same list in one request is an error. `name=value` and form bodies cannot carry a list.
- Missing row fields are reported by row number: `staff.2.salary`, `components.1.components.2.own_cost`.
- A list result has `list` (one value per row). A row written in the spec is an instance like a `uses` instance: its result has `spec`. A row from evaluation data or appended by a rule, including a `uses` instance projected from such a row, has `row` (`spec`, `effective`, `instance`, `index`); `instance` names the bound path (`staff.2`, `lines.1.item`) and `index` is a 0-based offset into the response's top-level `rows`, which lists each referenced row once with its `data` and `rules`.
- Show types have `kind: "list"` with `element` and `key` (`"numbered"` or `{"fields": [...]}`).

## Data

Every input slot and every named type is declared with `data`. The right-hand side is either a **literal value** or a **type** (a primitive like `number`, or another data name as parent type). Constraints chain with `->`.

### Values

A literal **fills** the slot and Lemma infers the type. Callers may override at evaluation time; interactive UIs typically skip review for filled fields. A `uses` block `  -> with` binding is different: it is sealed, so evaluation data for it is a request error and Show does not list it as Data:

```lemma
spec employment

uses lemma units

data name:       "Alice"
data age:        35
data start_date: 2024-01-15
data tax_rate:   15%
data is_manager: true
data workweek:   40 hour
data salary:     75_000
```



### Open inputs

Declare a type without a value to leave the slot open for evaluation. Add constraints on the same declaration. Use `-> default` to set a committed value on a typed slot (same evaluation behavior as a literal; callers may override). Use `-> suggest` for a **suggestion** (UIs may offer it; Enter to accept); suggestions do not commit — the engine still requires the value unless `-> default` or a literal is present. `-> default` and `-> suggest` cannot appear on the same declaration.

```lemma
spec loan_application

data birth_date: date
data rating: number
  -> minimum 0
  -> maximum 100
  -> default 50

data status: text
  -> option "active"
  -> option "inactive"
  -> suggest "active"

data amount: measure
  -> unit eur: 1.00
  -> unit usd: 0.91
```

A literal on the right-hand side fills the slot. A type alone leaves it open. `-> default <value>` fills a typed slot. `-> suggest` is only a suggestion for callers or UIs; it does not fill and so the engine still requires the value to be provided.

Constraints such as `-> minimum`, `-> maximum`, `-> option`, `-> unit`, `-> precision`, `-> default`, `-> suggest`, and `-> help` depend on the primitive: see [Data commands](#data-commands). At evaluation, an open input with no supplied value yields a missing-data veto when the rule needs it; a bad value (wrong type, failed constraint, disallowed option) vetoes that data. Duplicate names that canonicalize to the same identifier (for example `Age` and `age`) are a request error.

### Named types

When the right-hand side is a primitive or another data name (not a literal), the declaration defines a **named data definition** that other data can extend:

```lemma
spec warehouse

data mass: measure
  -> unit kilogram: 1.0
  -> unit pound: 0.453592

data weight:         mass
data package_weight: 75 kilogram
```

`data weight: mass` is an open input whose parent is `mass`. `data package_weight: 75 kilogram` is a value whose parent is inferred as `mass`.

## Extending data

A `data` declaration whose right-hand side is a primitive or another data name can carry `->` constraints. Other data extend it by naming it on the right-hand side.

### Example: money

```lemma
spec money_type

data money: measure
  -> unit eur: 1.00
  -> unit usd: 0.91
  -> minimum 0 eur
```

A data declaration can also extend another data name:

```lemma
spec extended_types

data money: measure
  -> unit eur: 1.00
  -> unit usd: 0.91

data price: money
  -> minimum 0 eur
```

On `measure` parents, a child `-> unit` may **add** new units. Redeclaring a unit already inherited from the parent with a **different** factor, reference scale, or decomposition is a planning error (same as `ratio`); an identical redeclare is allowed.

### Data commands

Each `->` row on a `data` declaration is a **data command**. Built-in primitives ship default `help` text (override with `-> help "…"`):


| Type            | Default help                                                     |
| --------------- | ---------------------------------------------------------------- |
| `boolean`       | Whether this holds (true or false).                              |
| `number`        | A dimensionless number.                                          |
| `number range`  | The lower and upper bound of the number range.                   |
| `text`          | A text value.                                                    |
| `measure`       | A numeric amount in one of this type's units.                    |
| `measure range` | The lower and upper bound of the measure range. |
| `ratio`         | A ratio in one of this type's units (e.g. percent).              |
| `ratio range`   | The lower and upper bound of the ratio range.                    |
| `date`          | A date, or a date and time with optional timezone.               |
| `date range`    | The start date and end date of the date range.                   |
| `time`          | A time of day, with optional timezone.                           |
| `time range`    | The start time and end time of the time range.                   |


Use `minimum` and `maximum` to include a boundary, and `above` and `below` to exclude it. You can combine them. Here an 18-year-old qualifies, a 65-year-old does not, and the price must be positive.

```lemma
spec admission

data age: number
  -> minimum 18
  -> below 65

data price: number
  -> above 0

rule ticket_age:
  age

rule amount:
  price
```

`option` and `options` constrain any type, including each element of a list. `-> option` adds one literal of that type. `-> options` adds literals of that type, or names exactly one rule whose result is a list of that type. A later `-> option` or `-> options` adds to the set. For `data vehicles: spec list`, options name the permitted local imports. A fixed row type such as `van list` already selects one import and rejects both commands. A quoted string is text. A bare name that is both a legal value and a rule is a planning error. A value outside the set vetoes. No `options` leaves the value unconstrained by a set. On a data list, `minimum` and `maximum` limit the number of rows. To constrain individual values, put the bounds, `above`, `below`, `precision`, or `length` on the element type. Text keeps those static displays on the type as `options`, and `show` also publishes them as `enum`. A rule result's `open_options` is the closed list of values for this run. An open input with no entry is not constrained. An empty array means nothing is valid.

**For** `number`**:**

- `precision <step>` - Round the value to the nearest whole multiple of the step: `precision 0.01` keeps two decimals, `precision 0.25` rounds to quarters, `precision 50` rounds to fifties. The step is a positive number literal
- `minimum <value>` - Set minimum value (inclusive)
- `maximum <value>` - Set maximum value (inclusive)
- `above <value>` - Require a value strictly greater than the bound
- `below <value>` - Require a value strictly less than the bound
- `help "<text>"` - Add help text
- `with <value>` - Fill the slot with a value (committed; callers may override). Cannot combine with `suggest` on the same declaration
- `suggest <value>` - Set suggestion value (UI hint; does not commit)

**For** `measure`**:**

- `unit <name> <value>` - Define a unit (see [Compound units](#compound-units) for derived forms). The value is a number, a compound expression, or a reference to a `data` or `rule` of type `number` (the scale is evaluated before every rule that holds a value of that measure). Literals and `as` targets that use the unit follow [Qualifying units](#qualifying-units). Dynamic units may appear in compound expressions (including two distinct dynamic bases) and in `minimum`, `maximum`, `above`, `below`, `suggest`, and `option`. A compound that inherits dynamics uses `coefficient * Π settled(t_i)^e_i`. A unit factor is set per instance (`uses` alias or list row), never shared: write, convert, read, and display a dynamic unit through `uses` the same way as a literal one; a value from a row keeps that row's factors.
- `precision <step>` - Round the value to the nearest whole multiple of the step, which carries a unit of the measure: `precision 0.05 eur` rounds to 5 cent, also for a value in cent, and `precision 15 minute` turns `1.4 hour` into `1.5 hour`
- `minimum <value>` - Set minimum value (inclusive)
- `maximum <value>` - Set maximum value (inclusive)
- `above <value>` - Require a value strictly greater than the bound
- `below <value>` - Require a value strictly less than the bound
- `help "<text>"` - Add help text
- `with <value>` - Fill the slot with a value (committed; callers may override). Cannot combine with `suggest` on the same declaration
- `suggest <value>` - Set suggestion value (UI hint; does not commit)

`precision` rounds like `-> round <step>`: an exact half goes away from zero. It never rejects a value. A value has one precision: a `precision` on the type itself leads over the one of its parent type. `minimum`, `maximum` and options check the rounded value, and an explanation shows the supplied value below the rounded one.

**For** `ratio`**:**

- `unit <name> <value>` - Define custom ratio units
- `precision <step>` - Round the value to the nearest whole multiple of the step, which carries a ratio unit: `precision 0.1 percent` rounds to tenths of a percent
- `minimum <value>` - Set minimum value (inclusive)
- `maximum <value>` - Set maximum value (inclusive)
- `above <value>` - Require a value strictly greater than the bound
- `below <value>` - Require a value strictly less than the bound
- `help "<text>"` - Add help text
- `with <value>` - Fill the slot with a value (committed; callers may override). Cannot combine with `suggest` on the same declaration
- `suggest <value>` - Set suggestion value (UI hint; does not commit)

In the **show JSON**, `x-lemma-bounds` lists these limits with the value and unit the Spec writes.

**For** `text`**:**

- `length <n>` - Exact string length
- `help "<text>"` - Add help text
- `with "<value>"` - Fill the slot with a value (committed; callers may override). Cannot combine with `suggest` on the same declaration
- `suggest "<value>"` - Set suggestion value (UI hint; does not commit)

**For** `date` **and** `time`**:**

- `minimum <value>` - Minimum date/time
- `maximum <value>` - Maximum date/time
- `above <value>` - Require a later date/time
- `below <value>` - Require an earlier date/time
- `help "<text>"` - Add help text
- `with <value>` - Fill the slot with a value (committed; callers may override). Cannot combine with `suggest` on the same declaration
- `suggest <value>` - Set suggestion value (UI hint; does not commit)

**For** `date range`**,** `number range`**,** `measure range`**,** `time range`**, and** `ratio range`**:**

- `lower <value>` - Minimum left endpoint (element type)
- `upper <value>` - Maximum right endpoint (element type)
- `minimum <value>` - Minimum span width (see span table; not an endpoint envelope)
- `maximum <value>` - Maximum span width
- `above <value>` - Require a wider span
- `below <value>` - Require a narrower span
- `help "<text>"` - Add help text
- `with <lo>...<hi>` - Fill the slot with an interval (half-open; committed). Cannot combine with `suggest` on the same declaration
- `suggest <lo>...<hi>` - Suggested interval (half-open; UI hint)

On ranges, `minimum`, `maximum`, `above` and `below` constrain **width**. Endpoint limits use `lower` / `upper`. Measure and ratio range bounds may use any declaring unit of the type (same mixed-unit model as scalar measure min/max). Date range width may be duration or calendar, but not both on one type; time range width is duration only.

Ranges take no `unit` rows. Endpoints of a `measure range` share one unit family, the family of its element type.

**For** `boolean`**:**

- `help "<text>"` - Add help text
- `with <value>` - Fill the slot with a value (committed; callers may override). Cannot combine with `suggest` on the same declaration
- `suggest <value>` - Set suggestion value (UI hint; does not commit)



### Qualifying units

Qualify a unit when its bare name is ambiguous in scope; otherwise qualification is optional. A qualified unit takes the rate of what it names, also for a value that got its rate elsewhere: `price as b.money.usd` uses the rate of `b`.

| Form | Meaning |
|------|---------|
| `kilogram` | Bare: the one type in scope that declares the unit |
| `my_weight.kilogram` | Extension (or owning) type |
| `units.mass.kilogram` | Import alias + type |
| `lines.money.gbp` | Instance-list name + type: the unit of the list's rows |

Several independent types may declare the same unit name, locally or through imports (`data bag: measure -> unit kilogram: 999` beside `uses lemma units`). Bare literals and `as` targets bind the only declarer in scope; when two or more types declare the name, a bare use is a planning error that lists the qualified forms to write instead. Write `Type.unit` or `alias.Type.unit` to name the type. When the imported spec identifies a single declarer, `alias.unit` also works, as in `units.kilogram`. Extensions inherit units: bare still binds the declarer; use `Type.unit` or cast to bind the extension. The same rule applies to each factor in a compound unit expression. A type and its extensions are one family, and so are the measure types that meet through the same data or rule of the same spec in different versions (through one import that spans several versions, or two imports at different versions), whatever each version calls the type. Types from unrelated places are not one family, even with identical units. Types of one family must give a shared unit name the same value, and a unit with a fixed value in one cannot be sized by data or a rule in another. Types that meet across versions must share a unit with a fixed value. Where versions meet, a measure type offers the units its versions share.

Units reach a spec only through `uses` imports and its own types. A `uses` brings in the units of the types the used spec declares, not the units that spec has through its own `uses`. A list of a spec (`data lines: line list`) imports no units: outside the list's arguments a bare `gbp` binds the `uses line` instance's unit, and the rows' unit is written `lines.money.gbp`. Inside a list argument the row is in scope: a bare unit binds the row's own unit first (sized by that row's data and rules), and `line.money.gbp` names the import's. Literals and `as` targets resolve alike. A value read from a row keeps that row's scales also outside the list: `(lines -> first).amount as gbp` takes that row's scale of `gbp`.

A unit of the rows that data or a rule of the row sizes (`usd: eur_per_usd`) has a size only in one row, so planning requires every use to name one:

- A value written in it (`1 lines.money.usd`) stands in an argument that a command over rows of that Spec reads once per row (`where`, `any`, `all`, `sum`, `avg`, `min`, `max`, `sort`), and takes each row's size. Anywhere else it is a planning error, in a rule or in `data`; write the unit of an instance (`line.money.usd`).
- Outside such an argument, `as lines.money.usd` takes a value that names one row: a value read from a row or from a `uses` instance (`(lines -> first).price`, directly or through Rules), that value multiplied or divided by a number or ratio, a sum or difference of values of the same row, or a Rule whose branches are all such values. The same holds for `as number` on a value already in that unit. A `sum`, `min` or `max` over rows, `abs` or rounding of a value, a value combined from different rows or with a value of no row, a value of a value list, and the Spec's own data name no single row: a planning error. A unit whose size depends on a shared input has one size in every row, so `as` into it is allowed for every value.
- `data` cannot take a type with such a unit through the list name (`data fee: lines.money`, `data fees: lines.price list`); write the type through the `uses` (`line.price`).

```lemma
spec line

data eur_per_usd: number
data money: measure
  -> unit eur: 1
  -> unit usd: eur_per_usd

data price: money


spec basket

uses line

data lines: line list

rule first_in_usd:
  (lines -> first).price as lines.money.usd

rule over_one_usd:
  lines -> where price > 1 lines.money.usd -> count

rule one_usd:
  1 line.money.usd as eur
```

Custom units on `ratio` types follow the same rule. Builtin `percent` and `permille` (`%` / `%%`) are primitive: bare use always binds them (never require `Type.percent`), and they sit on every ratio type's unit list. `as percent` / `as permille` always works; `as` into a uniquely in-scope custom ratio unit (for example `basis_points`) works from any ratio.

In `evaluate` and `show` results, measure unit maps use bare declared names (`eur`, not `price.eur`). Qualification exists only in Lemma source.

### Compound units

On `measure`, `-> unit` may define a **named** unit from other units with `/`, `*`, and `^`. Declare base units on earlier measure types in the same spec (or import them) so dimensions resolve. Import `uses lemma units` when the expression needs stdlib time bases (`second`, `hour`, …). Factor labels in the compound expression follow [Qualifying units](#qualifying-units).

```lemma
spec rates

uses lemma units

data money: measure
  -> unit eur: 1.00
  -> unit usd: 0.90

data rate: measure
  -> unit eur_per_hour: eur/hour

data time_worked: 120 hour
data wage:        60 eur_per_hour

rule total:
  wage * time_worked
```

For `total` you can just multiply the rate by the time worked. Lemma keeps the units consistent, so the product is an amount of money in the currencies you defined. You do not need to write any conversions yourself and you prohibit anyone from accidentally adding money and time together.

A range over a named compound measure is written `<type> range`. The range takes its units from the measure:

```lemma
spec rates

uses lemma units

data money: measure
  -> unit eur: 1.00

data rate: measure
  -> unit eur_per_hour: eur/hour

data wage_band: rate range
  -> default 10 eur_per_hour...100 eur_per_hour

data wage: 60 eur_per_hour

rule wage_in_band:
  wage in wage_band
```

Layer compounds: a later unit may reference an earlier named compound (`eur_per_hour/employee`). Planning checks dimensional consistency.

### Built-in Lemma units (`uses lemma units`)

`Engine::new()` embeds `book lemma` / `spec units`. Import with `uses lemma units` (or `uses si: lemma units`).

Unit names are **singular only** (`8 hour`, not `8 hours`). Length uses American spelling (`meter`, not `metre`). Thermodynamic temperature is `kelvin` only (no Celsius/Fahrenheit: affine scales need a local single-unit type).

| Type | Role | Notes |
| ---- | ---- | ----- |
| `units.duration` | Time periods | Canonical `second`; includes `nanosecond`…`week` |
| `units.length` | Length | Canonical `meter`; SI scales + imperial (`inch`, `foot`, `yard`, `mile`) |
| `units.mass` | Mass | Canonical `kilogram`; SI scales + imperial (`ounce`, `pound`, `ton`) |
| `units.current` | Electric current | Canonical `ampere` |
| `units.temperature` | Thermodynamic temperature | Canonical `kelvin` |
| `units.substance` | Amount of substance | Canonical `mole` |
| `units.luminous_intensity` | Luminous intensity | Canonical `candela` |
| `units.calendar` | Calendar periods | Canonical `month`; `year` = 12 × `month` |
| `units.area` | Area | `square_meter`, `acre` |
| `units.volume` | Volume | `cubic_meter`, `liter`, `milliliter`, `gallon` |
| `units.force` | Force | `newton`, `kilonewton` (compounds of mass×length/time²) |
| `units.pressure` | Pressure | `pascal`, `kilopascal`, `bar` |
| `units.energy` | Energy | `joule`, `kilojoule`, `watt_hour` |
| `units.power` | Power | `watt`, `kilowatt` |
| `units.frequency` | Frequency | `hertz`, `kilohertz` |
| `units.charge` | Electric charge | `coulomb` |
| `units.voltage` | Electric potential | `volt`, `millivolt`, `kilovolt` |
| `units.resistance` | Electric resistance | `ohm`, `kilohm` |
| `units.capacitance` | Capacitance | `farad`, `microfarad` |
| `units.information` | Digital information | `bit`, `byte`; SI `kilobyte`…`petabyte` (1000ⁿ); IEC `kibibyte`…`pebibyte` (1024ⁿ) |

After `uses lemma units`, declare slots against those types directly:

```lemma
spec shipment

uses lemma units

data package_weight: units.mass
data transit_time:   units.duration
```

Or use unit literals once the types are in scope (`12 kilogram`, `8 hour`, `1 inch`). Prefer the stdlib types over redefining kilogram or hour in every spec.

User loads cannot claim the reserved book name `lemma`.

## Boolean Literals

Multiple aliases for readability: `true` = `yes` and `false` = `no`.

All are interchangeable:

```lemma
spec boolean_examples

data is_active:   true
data is_approved: yes
data can_decline: false
```



## Special Expressions



### `now`

The same clock applies to all imports, global aliases and list rows. Use bare `now` without an import or declaration. For older specs, remove `rule now: std.now`, replace `std.now` with `now` in expressions, and rename unrelated fields called `now` to a name such as `observed_at`. Import `uses lemma units` for duration units.

Rust callers pass `evaluation_at` to `evaluate`. The HTTP server and the SDKs require `now` in every request. `lemma evaluate`, the forms in `/docs` and MCP `evaluate` use the current moment when you leave it out. The CLI `--effective` and HTTP `Accept-Datetime` select a spec version independently. Use `now as time` for the time of day.

### Date predicates and windows

Require duration/calendar units from `uses lemma units` (or local equivalents) where noted.


| Form                                                   | Meaning                                                                                        |
| ------------------------------------------------------ | ---------------------------------------------------------------------------------------------- |
| `date in past` / `date in future`                      | Strictly before / after `now` (parenthesize when another declaration follows on the next line) |
| `date in past N <duration>` / `in future N <duration>` | Within the last / next `N` duration units of `now` (inclusive window)                          |
| `past N <duration>` / `future N <duration>`            | A date range window relative to `now` (usable as a range value or with `in`)                   |
| `date in calendar year\|month\|week`                   | Same calendar period as `now`                                                                  |
| `date in past\|future calendar year\|month\|week`      | Adjacent calendar period relative to `now`                                                     |
| `date not in calendar year\|month\|week`               | Not the current calendar period                                                                |


```lemma
spec recency

uses lemma units

data event_date: date
data delivered:  date

rule was_before_now:
  event_date in past

rule recent:
  delivered in past 7 day

rule this_year:
  event_date in calendar year

rule last_month:
  event_date in past calendar month

rule this_week:
  event_date in calendar week

rule window:
  past 7 day
```



### Veto

Blocks the rule entirely (no valid result):

```lemma
spec veto_example

data value:               number
data constraint_violated: boolean

rule result:
  value
  unless constraint_violated
    then veto "Constraint violated"
```

A veto is not a boolean: it prevents the rule from producing any result at all. If another rule needs a vetoed value, the veto propagates. An `unless` arm that does not evaluate the vetoed dependency can still produce a value (the fallback wins). Missing open inputs and failed runtime constraints also surface as veto. See [Veto](../learn/types_and_units.md#veto).

Use `is veto` to decide whether to try another provider.

```lemma
spec delivery

data suspended: boolean

rule price:
  18
  unless suspended then veto "Route suspended"

rule charge:
  price
  unless price is veto then 25
```

With `suspended: false`, the charge is 18. With `suspended: true`, the charge is 25.
With no answer to `suspended`, the charge still needs that input.

| Outcome of `price` | `price is veto` | `price is not veto` |
|---|---|---|
| A value | `false` | `true` |
| Every cause is final | `true` | `false` |
| Any cause is missing data | Original violation | Original violation |

`veto is price` and `not veto is price` give the same results as the two columns,
respectively. Both comparisons preserve every cause in order when data is missing,
even if another cause is final. They inspect the result itself. Inspecting a list
does not evaluate each element.

## Date and time formats

### Dates and datetimes

Dates use whole microseconds. The earliest instant is `0001-01-01T00:00:00Z` and the latest is `9999-12-30T22:00:00.999999Z`. The bound applies after conversion to UTC. For example, `9999-12-31T00:00:00+02:00` is within range, while `9999-12-31T00:00:00Z` is outside it.

`2025-01-01T00:15:00+02:00 as time` yields `00:15:00+02:00`. Date comparisons use the instant, so that date equals `2024-12-31T22:15:00Z`. Calendar membership uses the offset of the calculation's `now`.

Dates use UTC when the offset is omitted. This applies to effective starts, pins, literals and input data. The host timezone and the value of `now` have no effect on a date’s interpretation.

In a date position, `2027` means `2027-01-01T00:00:00Z`. Both `2027+02:00` and `2027-01-01+02:00` mean midnight on 1 January at `+02:00`. In a numeric expression, `2027` is a number.

```lemma
spec date_formats

data date_only:     2024-01-15
data date_time:     2024-01-15T14:30:00Z
data with_timezone: 2024-01-15T14:30:00+01:00
```

Datetimes that denote the same absolute instant compare equal even when offsets differ (`2024-01-15T14:30:00Z` is `2024-01-15T15:30:00+01:00`).

### Times

Time-of-day literals use `HH:MM:SS` with an optional timezone. Seconds range from `00` to `59`. Lemma rejects leap seconds such as `23:59:60` in times and dates, including spec selection instants. Time-range endpoints must share a timezone (both offset/Z or both local); mixing is a planning error.

```lemma
spec time_formats

data open:  09:00:00
data close: 17:30:00+01:00
```

See also [date predicates](#date-predicates-and-windows).

### Date arithmetic

Dates compare directly. Add or subtract a duration or calendar quantity to shift a date (requires `uses lemma units` or local equivalents):

```lemma
spec deadlines

uses lemma units

data today:    2024-09-30
data deadline: 2024-12-31

rule days_until:
  today...deadline as day

rule follow_up:
  deadline + 14 day
```

**Calendar vs duration:** calendar units (`year`, `month`) use calendar-aware arithmetic; duration units (`day`, `hour`, `second`, …) use fixed length. Adding one month to March 1 yields April 1; adding 30 day always adds exactly 30 × 86400 second.

**Month-end clamping:** adding month or year clamps to the last valid day of the target month. January 31 + 1 month → February 28 (or 29 in a leap year).

## Ratios

Ratio values represent proportions. The `ratio` type includes `percent` and `permille` units by default.

**Literal syntax:**

- `15 percent` or `15%`: 15 percent (canonical multiplier 0.15)
- `5 permille` or `5%%`: 5 permille (canonical multiplier 0.005)

```lemma
spec ratio_literals

data tax_rate:   15%
data discount:   20%
data completion: 87.5%
data error_rate: 2%%
```

**Custom ratio types:**

```lemma
spec custom_ratios

data discount_ratio: ratio
  -> minimum 0%
  -> maximum 100%

data discount: 25%
```

**Use in calculations:**

```lemma
spec ratio_math

data price:         100
data discount_rate: 20%

rule discount_amount:
  price * discount_rate

rule after_discount:
  price * (100% - discount_rate)
```

**Number to ratio conversion:**

```lemma
spec number_to_ratio

rule discount_as_percent:
  0.25 as percent
```

`as percent` / `as permille` always work. When a custom ratio unit is unique in scope, any ratio may convert into it (`margin as basis_points`).

## Evaluate JSON / explanations

Evaluate responses (`lemma evaluate --json`, HTTP POST, SDK `evaluate`) carry per-rule values, the `required` and `open` data of each rule, and, when explanations are opted in, a per-rule `explanation` tree. Shape: [`api.v1.json`](../../../engine/schemas/api.v1.json) (root `"type":"rule"` with a `"rules"` table; nested uses `"type":"rule_ref"` by `id`; bound data `"type":"data"`; unused cause paths `"type":"data_unused"`; list reads `"type":"row"` / `"type":"filter"`). See [CLI: Explanations](cli.md#api-defaults).

## Test coverage

- [Engine test coverage](coverage/engine.md)
- [CLI test coverage](coverage/cli.md)

Run `nix develop -c cargo coverage all` to generate both reports under `target/coverage/`.

## Benchmarks

- [CLI benchmarks](benchmarks/cli.md)
- [Logistics benchmarks](benchmarks/logistics.md)
- [Core benchmarks](benchmarks/core.md)

