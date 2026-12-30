**Standard library: `uses lemma units`**

Lemma embeds SI bases, derived compounds (force, pressure, energy, power, frequency, electrical), imperial, area/volume, and information (`bit`/`byte`) in `book lemma` / `spec units`. Import: `uses lemma units`. Reference types: `units.mass`, `units.duration`, `units.length`, `units.force`. Unit names: **singular only** (`8 hour`). Length uses American `meter`. After `uses lemma units`, duration literals (`hour`, `day`, `week`) work; `units.duration` is the type name when you declare a duration slot. No Celsius/Fahrenheit (kelvin only).

```lemma
spec logistics
"""
Physical shipment constraints using SI units from the standard library.
"""

uses lemma units

data package_weight: 12 kilogram
data shift_length:   8 hour
data route_distance: 45 kilometer

rule is_heavy:
  package_weight > 20 kilogram

rule is_long_shift:
  shift_length >= 8 hour
```

Prefer `units.mass`, `units.duration`, `units.length` over redefining units. Convert in family: `as <unit>`. Strip unit: `amount as eur as number`. Cross-family relabel: `5 eur as kg` -> `5 kg`. Name the concept, not the unit (see **Anti-patterns**).

**Qualifying units**

Bare unit when exactly one declarer is in scope (`5 kilogram`, `5 eur`). When two or more types declare the same name (local type beside `uses lemma units`, or two imports), bare use is a planning error: write `Type.unit` or `alias.Type.unit` (or `alias.unit` when unique in the imported spec), e.g. `units.mass.kilogram`, `crate_weight.kilogram`. Same rule for each factor in a compound unit. Builtin `percent` / `permille` (`%` / `%%`) are always bare primitives; `as percent` / `as permille` always works.

**Ranges: half-open intervals**

Ranges: lower bound inclusive, upper bound exclusive (`lo...hi`). Test with `in`. Width: `lo...hi as <unit>` (duration/measure). Add `as number` only when a bare number is required. Bare `as number` on date/measure ranges fails. Read an endpoint with `lower` / `upper` (`lower 5...10`, `upper period`). `lower` is included; `upper` is excluded. `...` binds tighter than those operators. `-> lower` / `-> upper` still constrain a range slot; they are not the operators. `lower` and `upper` are reserved names. Typedefs: `number range`, `date range`, `measure range`, `ratio range`. Month/year intervals: `uses lemma units` and inline literals (`18 year...67 year`) or `units.calendar range`. Mathematical prefixes take one signed operand. `abs x + 1` adds to the result, `abs (x + 1)` takes the absolute value of the sum, and `sqrt abs -x` composes prefixes. Write `not(a) and b` or `not (a and b)` for logical negation. Rounding is postfix: `x -> round` or `price -> round 0.05 eur`.

The snippet below is a syntax sample, not one policy.

Working age (calendar range):
```lemma
spec working_age

uses lemma units

data employee_age: 42 year
data eligible_band: units.calendar range
  -> suggest 18 year...67 year

rule is_working_age:
  employee_age in eligible_band
```

Upper bound exclusive: `67 year` is NOT inside `18 year...67 year`.

Custom measure types can declare their own range (`data band: <type> range`) without importing SI; see Reference.

**Derived measures: compound units**

Build compound units with `/`, `*`, `^`. Name derived unit, then give compound expression. Prior measure types must declare referenced base units. Import `uses lemma units` if using time (`eur/hour`).

```lemma
spec contractor

uses lemma units

data money: measure
  -> unit eur: 1.00

data wage_rate: measure
  -> unit eur_per_hour: eur/hour

data time_worked: 120 hour
data wage: wage_rate
  -> suggest 85 eur_per_hour

rule total:
  wage * time_worked
```

Layer compound units: `eur_per_hour` builds on `eur` and `hour`. Dimensional checks run at plan time. A quantity raised to an integer power is a declared unit with that composition: `2 meter ^ 2` is `4 square_meter`. A power with no declared unit in scope is a planning error.

**Dynamic unit scales**

The right-hand side of `-> unit <name>:` on a measure may be a literal factor, a compound unit path, or a reference to a `data` or `rule` of type `number`:

```lemma
spec fx

data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate

rule total:
  100 gbp
```

Scales are evaluated before every rule that holds a value of that measure. A value written in a dynamic unit takes that unit's scale: unbound scale data is missing data, a vetoing scale passes its veto through, and a scale of zero or less is a computation veto. A scale the value does not need leaves the rule's result alone. The result has the unit the spec asks for: the target of `as`, the unit a value was supplied or written in, or the first unit of its measure. An `unless` branch that applies brings its own unit. When that unit has no size, the result is shown in another unit that has one, and `measure` in the JSON leaves out the unit without a size. A scale rule that itself holds a value of its measure is a circular dependency. A unit factor is set per instance: each `uses` alias and each list row has its own factor, never shared. Through a `uses` alias you write, convert, read, and display a dynamic unit the same way as a literal one; a value read from a row keeps that row's factors, and values combined across rows keep only factors the rows agree on. Dynamic units may appear in compound unit expressions (`gbp/kilogram`, `0.001 gbp/kilogram`, `usd/pack` with two distinct dynamic bases) and in `minimum`, `maximum`, `suggest`, and `option`. A compound that inherits dynamics uses `coefficient * Π settled(t_i)^e_i`. `ratio` units stay literal-only. Strip a unit with `amount as gbp as number` (an explicit unit is required before `as number`).

**Date predicates relative to `now`**

`now` reads the calculation clock. The effective date selects a spec version independently. Import `uses lemma units` for duration windows.

| Form | Meaning |
|------|---------|
| `date in past` / `in future` | Before / after `now` |
| `date in past N day` / `in future N day` | In last / next N duration units |
| `past N day` / `future N day` | Relative date-range window |
| `date in calendar year\|month\|week` | Current calendar period |
| `date in past\|future calendar year\|month\|week` | Adjacent calendar period |
| `date not in calendar year\|month\|week` | Not current calendar period |

```lemma
spec recency

uses lemma units

data event_date: date
  -> help "When did the event happen?"

rule recent:
  event_date in past 7 day

rule this_year:
  event_date in calendar year
```
