# Lemma surface as sugar over the core

This document maps every construct of the current surface language (`engine/src/parsing/ast.rs`) onto the core of `CORE.md`. The mapping is designed from the core towards the surface: for each construct it names the core pattern the construct denotes. Phase 4 implements it as elaboration from the AST into core terms.

Each construct is classified:

- **Sugar**: it maps onto existing core concepts.
- **Core gap**: the core needs a concept `CORE.md` does not define yet. Each gap is listed in section 9.
- **Surface only**: metadata with no semantics, such as help text.
- **Does not fit**: a candidate for removal or change, with the reason.

Facts about today's behavior come from `cli/documentation/` unless marked as checked against the engine.

## 1. Programs

| Construct | Core pattern | Class |
|---|---|---|
| `repo name` block (`LemmaRepository`) | A namespace for definition names. Global instances are owned per repository: `?global(R, x)` (5.5). | Sugar |
| Repository qualifier on `uses` (`accounting invoice`, `@owner/name x`) | Name resolution to a definition. | Sugar |
| `spec name` (`LemmaSpec`) | A definition `def name(…) = letrec {…}`. | Sugar |
| `spec name 2025-01-01` (`EffectiveDate`) | A version: see section 7. | Sugar, with gaps G8 and G9 |
| Commentary `"""…"""` | Annotation on the definition. | Surface only |
| `meta key: value` (`MetaField`) | Annotation on the definition. Duplicate keys are a static error of the surface. | Surface only |
| A date without an offset | Placed in the zone of the request's effective date, else UTC (`CORE.md` 3.4). A date written with an offset is anchored. There is no zone per spec: an author who means one place writes the offset. | Sugar |

## 2. Data declarations (`DataValue::Definition`)

A `data` declaration does two jobs at once: it declares a parameter, and it may declare a named type that other declarations extend. Elaboration splits it into a parameter and, where it introduces one, a type (a measure family, a refinement, or both).

| Construct | Core pattern | Class |
|---|---|---|
| `data x: 35` | Parameter `x : number := 35`, type inferred from the literal. | Sugar |
| `data x: number` | Parameter without default. | Sugar |
| `data x: number -> with 50` | Parameter with default `50`, same as a literal. | Sugar |
| `data x: date` and the other primitives (`PrimitiveKind`) | Parameter of that base type. | Sugar |
| `-> suggest v` | Annotation for interviews; never a default. | Surface only |
| `-> help "…"` | Annotation. | Surface only |
| `-> minimum v`, `-> maximum v` | Refinement predicates (4.3). The bound is a term, so a dynamic unit inside it is an ordinary dependency. | Sugar |
| `-> option v`, `-> options v₁, v₂` | `Options` predicate. | Sugar |
| `-> options some_rule` (a rule whose result is a list) | Membership in a list-valued term. | Core gap G5 |
| `-> decimals n` (number) | A predicate on the decimal scale of a provided value. | Core gap G4 |
| `-> length n` (text) | A predicate on text length. | Core gap G4 |
| `-> lower v`, `-> upper v`, span `-> minimum` / `-> maximum` on ranges | Predicates over range values (range primitives of section 8). | Sugar, not implemented |
| `-> unit eur: 1.00` | A unit with a literal scale in the declared family. | Sugar |
| `-> unit gbp: rate` (a data or rule of type number) | A unit with a term scale, evaluated per instance (3.3). | Sugar |
| `-> unit eur_per_hour: eur/hour` (compound) | A unit whose scale is the product of its factors' scales and whose dimension is their product. | Core gap G1 |
| `-> trait duration`, `-> trait calendar` | A kind on a measure family that date arithmetic requires. | Core gap G2 |
| Parent type `data price: money` (`ParentType::Custom`) | The parent's type, with its refinements conjoined to the child's. | Sugar |
| A child that adds units to a parent family (`-> unit` on an extension) | A family extension: same dimension, a superset of units, values interchangeable with the parent's. | Core gap G3 |
| Parent type from another spec `data country: iso.code` (`ParentType::Qualified`) | A type declared by another definition, referenced statically. | Sugar |
| `data period: date range`, `money range` (`ParentType::Ranged`) | Range types (4.1): `number`, `ratio`, `date`, `time` and `measure range`, and `<type> range` of a declared or imported type. A range of an imported dynamic type is sized by the `uses` instance it is named through. `measure range` is a range of a fresh family of the spec, as `measure` declares one; a range takes no unit rows (a static error), so that family has no units. `boolean range` and `text range` are static errors: the element has no order. | Sugar |
| `data fares: money list` (`ParentType::List`) | List types (4.1). | Sugar |

## 3. Instance lists and value lists

| Construct | Core pattern | Class |
|---|---|---|
| `data staff: employee list` | A parameter of type `list(employee)` and its instances `rows(staff)` (5.3). Request rows have paths `staff.1`, `staff.2`. | Sugar |
| `-> with name: "Ada", salary: 9_000 eur` source rows | The parameter's default: a list literal of applications `employee(name = "Ada", salary = 9000 eur)` named `staff.1`, `staff.2`. The fields a row binds are sealed; the others are open under `staff.n.field`, which is how dotted patches reach them. Request rows replace the default. | Sugar |
| `-> with ada, grace` (named `uses` instances as rows) | List literal of applications that repeat the named instances' bindings under the list's paths. Instances have no identity, so a copy is the same applied function. | Sugar |
| `-> key drink` | A keyed list type (4.1). Duplicate literal keys and overlapping literal range keys are static errors (6.5), checked on source rows and on the rows of `-> with` on a keyed list expression; duplicate keys in request rows give a refinement veto on the list. | Sugar |
| `-> option` rows on an instance list (`InstanceListBody::option_rows`) | None. The parser accepts them so that planning can reject them: a list of spec instances takes no options (`reject_spec_option_rows`, `engine/src/planning/graph.rs`). | Rejected by planning |
| Self-list `data components: part list` inside `spec part` | `rows(components)`, structural recursion (5.6). | Sugar |
| Type of a rule read through its own self-list | Today: the type is seeded from the rule's non-recursive part, then the full body is checked against it (`infer_rule_types`, `engine/src/planning/graph.rs`). The core currently asks for a declared type instead. | Core gap G10 |
| `data fares: money list -> with 89 eur, 120 eur` | Parameter default: a list literal of measure values. | Sugar |
| `uses c: consumer -> with rows: catalog.rows` (list-typed wiring) | An argument that binds a list parameter to a list-valued term. | Sugar |
| `rule catalog: row list -> with n: 5` (sealed catalog) | A result whose body is a list literal of applications. | Sugar |

## 4. `uses` (`DataValue::Import`)

| Construct | Core pattern | Class |
|---|---|---|
| `uses alias: spec`, `uses spec` | A result `alias = spec()` named `alias`. Its open parameters are request keys `alias.x`. | Sugar |
| `-> with x: 42` | An argument: a sealed parameter (5.3). | Sugar |
| `-> with x: src`, `-> with x: p.doubled` | An argument that reads a data item or rule of the caller. | Sugar |
| `-> with pricing.tax_rate: x` (a path into an instance inside the imported spec) | An argument for an open parameter of a nested instance. Core application binds only the callee's own parameters. | Core gap G6 |
| `-> with x: i` with `i` an alias | A type error: a record where a scalar is expected. Lemma rejects it with "a Spec reference, not a value". | Sugar |
| A single-instance data slot (`data buyer: party`) | A parameter of record type. Not in today's surface: only list slots take instances. | Core gap G11 |
| `uses global rates` | An implicit read `?global(R, rates)`. | Sugar |
| `uses global rates -> with usd_per_eur: 1.25` (provider) | A provider binding `?global := rates(usd_per_eur = 1.25, f = (?global).f …)`: the fields it does not bind pass through from outside (5.5, 6.4). | Sugar |
| Provider restrictions: no second `uses global x` in a providing spec; one version per repository; no `-> with` into a provided global from outside; global keys sealed when no rule reads them outside a provider | Static checks and request checks expressible as queries over the core graph (`implicits`, `request_keys`). | Sugar |
| Pinned `uses dep 2025-06-01` | See section 7. | Sugar, with gaps G8 and G9 |
| Dynamic pin `uses dep -> effective birth_date` | See section 7. | Sugar, with gaps G8 and G9 |

## 5. Rules

| Construct | Core pattern | Class |
|---|---|---|
| `rule r: e` | A result. | Sugar |
| `e₀ unless c₁ then e₁ … unless cₙ then eₙ` | `choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ)`, scanned from the last branch (7.6). | Sugar |
| `rule chosen: basic unless high then higher` | `choose` over records of one definition (6.3). | Sugar |
| `veto`, `veto "message"` | `veto(m)`. | Sugar |

## 6. Expressions (`ExpressionKind`)

| Construct | Core pattern | Class |
|---|---|---|
| Number, text, boolean, date literals | Literals. | Sugar |
| `9_000 eur`, `25%`, `3%%` (`NumberWithUnit`) | A measure literal with its unit's scale, or a ratio literal. | Sugar |
| Time literals `09:00` | Time values (3.1). | Sugar, not implemented |
| Range literal values and `lo...hi` (`RangeLiteral`) | Range construction (section 8), which orders the ends by base magnitude (`CORE.md` 3.1). A range of two unit literals that binds a parameter of the family's owner is sized by the bound instance (`CORE.md` 6.3). | Sugar |
| `Reference` (`age`, `employee.salary`, `staff.salary` in a row) | After name resolution: a parameter, a result, a projection, or an element binder. The rules for row scope and qualification are resolved before the core (5.2). | Sugar |
| `ImplicitRowValue` (the row in `fares -> where >= 100 eur`) | The element binder of the list operator. | Sugar |
| `now` | `?now`. | Sugar |
| `x in past`, `x in future` (`DateRelative`) | A comparison of `x` with `?now`. | Sugar |
| `x in calendar year`, `in past calendar month`, `not in calendar week` (`DateCalendar`) | A calendar primitive of `x` and `?now`. `?now` is fixed within a scope, so it has no change points to find. | Sugar, not implemented |
| `past 7 day`, `future 30 day` (`PastFutureRange`) | A range primitive of `?now`. | Sugar, not implemented |
| `x in r` (`RangeContainment`), `lower r`, `upper r` (`RangeBound`), `(lo...hi) as u` | Range primitives: `in` is half-open, `lower` and `upper` return the stored ends in their own units, and `r as u` is the span (`CORE.md` 3.1, 7.11). | Sugar |
| `and`, `or` (`Logical`) | `and` / `or` (7.5). | Sugar |
| `not` (`LogicalNegation`) | Strict `not`. | Sugar |
| `+`, `-`, `*`, `/` (`Arithmetic`) | Strict primitives. | Sugar |
| `mod`, `^` | Strict primitives (section 8): floored `mod`, and `^` exact when rational, else correctly rounded to 28 decimal places (`CORE.md` 8.1). A power keeps the base's kind, with a number or a ratio exponent (`2 ^ 50%` is a number); a power of a measure needs an integer literal exponent and is typed as a product (`CORE.md` 4.2). | Sugar |
| `>`, `<`, `>=`, `<=`, `is`, `is not` (`Comparison`) | Strict comparisons. | Sugar |
| `x as eur` (`UnitConversion` to a unit) | `as`. | Sugar |
| `x as eur as number` | Magnitude in a unit (`in_unit`). | Sugar |
| `5 as eur` (number to measure), `as percent`, `as time`, `as date`, `as boolean` | Conversion primitives. `5 eur as kilogram` (a conversion across dimensions) is a static error (`CORE.md` 4.2). | Sugar, not implemented |
| `sqrt`, `sin`, …, `abs` (`MathematicalComputation`) | Approximate and exact primitives (`CORE.md` 8 and 8.1): `abs` is exact, the others are correctly rounded to 28 decimal places. | Sugar |
| `x is veto`, `x is not veto` (`ResultIsVeto`) | `is_veto`, with `not`. | Sugar |
| `text list`, `money list` in expression position (`ListType`) | An empty typed list literal. | Sugar |
| `-> sum`, `-> avg`, `-> product`, `-> min`, `-> max`, with or without an argument | Folds; without an argument, the element itself is the body. | Sugar |
| `-> count` | `fold_count`. | Sugar |
| `-> any`, `-> all`, `-> where` (value-list and instance-list forms) | Absorbing folds and `filter`, with the element binder. | Sugar |
| `-> sort asc|desc`, `-> top n` | `sort`, `top` (5.2). | Sugar, not implemented |
| `-> first`, `-> last` | `first`, `last`. | Sugar |
| `-> find k` (by key or row number) | `find` (5.2) with one condition per key field: `row.field is k`, or `k in row.field` for a key field of a range type (`CORE.md` 6.3). Find by row number is not implemented. | Sugar |
| `-> with rows` on a list expression | Append, `++`, of a list literal. | Sugar, not implemented |
| `-> key a, b` on a list expression | A keyed list. | Sugar |
| `x -> round`, `x -> floor 15 minute` (`StepRounding`) | Rounding primitives (section 8): to an integer for a number, or to a multiple of a positive literal step, taking the step's unit. | Sugar |
| `(e).field` (`Member`) | Projection. | Sugar |

## 7. Temporal versions

Checked against the engine with `lemma evaluate` on a spec with two versions, imported pinned and unpinned:

- inside a pinned dependency, the version is the one active at the pin date, but `now` is the evaluation instant;
- inside an unpinned dependency, both follow the evaluation instant.

So the language has two independent time values, which coincide at the root:

- `now` is a global value: the request's effective date, and Lemma has no system clock. A spec can override it for a dependency, the way it provides any global. Overriding it never selects a version.
- The version instant selects which temporal version of a spec applies. A pin selects the version at its date for the pinned dependency and everything below it. A pin never changes `now`.

The core models them as `?now` and `?effective` (gap G9). The versions of a spec are a list in the core, so selection is a `find` on that list and a calculation over time is a fold over it (`CORE.md` 5.7 and 9).

| Construct | Core pattern | Class |
|---|---|---|
| Versions `spec pricing`, `spec pricing 2025-01-01` | One definition per version, and the list `versions(pricing)`: one element per period between consecutive version boundaries of `pricing` and of its unpinned dependencies, each holding its period and the version's instance (`CORE.md` 5.7). | Sugar, with gap G8 |
| Unpinned `uses dep` | `find(versions(dep), ?effective).version`. | Sugar, with gap G8 |
| Pinned `uses dep 2025-06-01` | `find(versions(dep), 2025-06-01).version`. The selected element's instance is bound at its period's start, so the pinned dependency's own imports follow the pin. | Sugar, with gap G8 |
| Dynamic pin `uses dep -> effective birth_date` | `find(versions(dep), birth_date).version`. | Sugar, with gap G8 |
| Slicing a consumer at dependency boundaries | Not needed: the periods of `versions(n)` are the slices, and `find` selects at evaluation. `as_of` folds the selection when the instant is known. | Sugar |
| Coverage: an unpinned dependency must exist across the consumer's range | A `find` whose key has a static domain and that can match nothing is a static error (`CORE.md` 5.7). For a dynamic pin the key is data, so an uncovered instant vetoes, as today. | Sugar |
| Interface compatibility: names read through an unpinned import keep their type across versions | Typing of a projection on `family(n)`: the field must have one type in every version within the static domain of the selection. | Core gap G8 |
| A calculation over a period whose rates change between versions (no surface syntax today) | A fold over `within(versions(rates), period)`, with each element's own period and version. A period the versions do not cover vetoes. | Sugar, with gap G8 |
| Under a dynamic pin, option sets may differ across versions; under an unpinned import, type sameness also covers constraints such as `maximum` and `help` text | In the core, options and constraints are refinements, checked at evaluation, so they never affect typing. The core explains why a dynamic pin can allow differing options. The stricter rule for unpinned imports is a policy that a query can check (`interface_diff` extended with refinements). Including `help`, which has no semantics, in it does not fit. | Does not fit (the `help` part) |
| Overriding `now` for a dependency | A provider binding `?now := e`, scoped to the application (gap G7). Today's surface has no syntax for it; `uses dep -> with now: e` is one candidate. It leaves version selection alone. | Core gap G7 |
| Self-reference: a version may import an earlier version of its own name | Different definitions, so no cycle. A version that resolves to itself is a cycle (6.2). | Sugar |

## 8. Outside the core

These belong to the request and response layers, not to the AST:

- evaluation data: JSON values, whole-list replacement, dotted patches (`staff.2.salary`), `null` handling, duplicate keys, sealed keys;
- response formatting: decimal strings, unit columns, row references with `instance` and `index`.

They translate into core requests and from core outcomes.

## 9. Core gaps

| Gap | Needed in the core | Size |
|---|---|---|
| G1 | Compound units: dimension algebra in typing (4.2) and the scale of a compound unit as a product of its factors' scales. | Large |
| G2 | A kind on a measure family (duration, calendar) that date arithmetic primitives require. | Small |
| G3 | Family extension: a child type that adds units to its parent's family and stays interchangeable with it. | Medium |
| G4 | Predicates for decimal scale and text length. | Small |
| G5 | An `Options` predicate over a list-valued term. | Small |
| G6 | Arguments for open parameters of nested instances, by path. One way is to let an application bind any open key below it, the same paths requests use. | Medium |
| G7 | Implicit bindings scoped to one application, not to a whole definition. Implemented: an application's `provides` (`core/src/term.rs`). | Small |
| G8 | Versions as a list: `versions(n)` with its static boundaries, `within` with its coverage veto, and the record type `family(n)`, typed field by field over the versions in the static domain (`CORE.md` 5.7). Needs date ranges with an open upper bound, intersection and span. | Version selection is implemented as `Select` (`find` on the list, with each candidate bound to the version instant by its pin); the list itself and `within` are not yet. | Medium |
| G9 | A second time parameter, `?effective`, for version selection, independent of `?now`. | Small |
| G10 | Seeded typing of a result read through its own self-list, as the engine does today. | Small |
| G11 | A parameter of record type (a single-instance data slot). | Small |
| G12 | The display unit and scales of an empty sum of measures (`CORE.md` section 11). | Small |
| G13 | Named zones with daylight saving time, such as `Europe/Amsterdam`: a time-zone database. Fixed offsets work today. | Medium |

## 10. Summary

Sections 1 to 7 have 96 rows. Several rows can share one gap.

| Class | Rows |
|---|---|
| Sugar: maps onto concepts `CORE.md` defines | 70 |
| of which the Rust core does not implement the primitive or type yet | 12 |
| Sugar that also needs a core gap | 9 |
| Core gap | 11 |
| Surface only | 4 |
| Does not fit | 1 (`help` text as part of interface compatibility) |
| Rejected by planning, not part of the language | 1 (`-> option` rows on instance lists) |

The core gaps are 13 concepts (section 9). Two are large or medium in the type system (compound units, family extension), three are medium elsewhere (nested-path arguments, versions as a list, named time zones), and the rest are small. None of them breaks totality, determinism or first-order application, so the stop criterion of the plan is not met.

Elaboration (phase 4) implements none of this yet: it is the mapping it will follow.
