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
| `spec name 2025-01-01` (`EffectiveDate`) | A version: see section 7. | Sugar, with gaps G7 to G9 |
| Commentary `"""…"""` | Annotation on the definition. | Surface only |
| `meta key: value` (`MetaField`) | Annotation on the definition. Duplicate keys are a static error of the surface. | Surface only |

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
| `data period: date range`, `money range` (`ParentType::Ranged`) | Range types (4.1). | Sugar, not implemented |
| `data fares: money list` (`ParentType::List`) | List types (4.1). | Sugar |

## 3. Instance lists and value lists

| Construct | Core pattern | Class |
|---|---|---|
| `data staff: employee list` | A parameter of type `list(employee)` and its instances `rows(staff)` (5.3). Request rows have paths `staff.1`, `staff.2`. | Sugar |
| `-> with name: "Ada", salary: 9_000 eur` source rows | The parameter's default: a list literal of applications `employee(name = "Ada", salary = 9000 eur)` named `staff.1`, `staff.2`. The fields a row binds are sealed; the others are open under `staff.n.field`, which is how dotted patches reach them. Request rows replace the default. | Sugar |
| `-> with ada, grace` (named `uses` instances as rows) | List literal of applications that repeat the named instances' bindings under the list's paths. Instances have no identity, so a copy is the same applied function. | Sugar |
| `-> key drink` | A keyed list type (4.1). Duplicate literal keys are a static error (6.5); duplicate keys in request rows give a refinement veto on the list. | Sugar |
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
| A single-instance data slot (`data buyer: party`) | A parameter of record type. Not in today's surface: only list slots take instances. | Core gap G12 |
| `uses global rates` | An implicit read `?global(R, rates)`. | Sugar |
| `uses global rates -> with usd_per_eur: 1.25` (provider) | A provider binding `?global := rates(usd_per_eur = 1.25, f = (?global).f …)`: the fields it does not bind pass through from outside (5.5, 6.4). | Sugar |
| Provider restrictions: no second `uses global x` in a providing spec; one version per repository; no `-> with` into a provided global from outside; global keys sealed when no rule reads them outside a provider | Static checks and request checks expressible as queries over the core graph (`implicits`, `request_keys`). | Sugar |
| Pinned `uses dep 2025-06-01` | See section 7. | Sugar, with gaps G7 and G9 |
| Dynamic pin `uses dep -> effective birth_date` | See section 7. | Sugar, with gaps G7 and G9 |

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
| Range literal values and `lo...hi` (`RangeLiteral`) | Range construction (section 8). | Sugar, not implemented |
| `Reference` (`age`, `employee.salary`, `staff.salary` in a row) | After name resolution: a parameter, a result, a projection, or an element binder. The rules for row scope and qualification are resolved before the core (5.2). | Sugar |
| `ImplicitRowValue` (the row in `fares -> where >= 100 eur`) | The element binder of the list operator. | Sugar |
| `now` | `?now`. | Sugar |
| `x in past`, `x in future` (`DateRelative`) | A comparison of `x` with `?now`. Its change points are found by the sweep (10.4). | Sugar |
| `x in calendar year`, `in past calendar month`, `not in calendar week` (`DateCalendar`) | A calendar primitive of `x` and `?now`. The sweep has no boundary rule for it yet: its outcome changes at calendar period starts. | Core gap G11 |
| `past 7 day`, `future 30 day` (`PastFutureRange`) | A range computed from `?now`. The sweep has no boundary rule for it yet. | Core gap G11 |
| `x in r` (`RangeContainment`), `lower r`, `upper r` (`RangeBound`) | Range primitives. | Sugar, not implemented |
| `and`, `or` (`Logical`) | `and` / `or` (7.5). | Sugar |
| `not` (`LogicalNegation`) | Strict `not`. | Sugar |
| `+`, `-`, `*`, `/` (`Arithmetic`) | Strict primitives. | Sugar |
| `mod`, `^` | Strict primitives (section 8). | Sugar, not implemented |
| `>`, `<`, `>=`, `<=`, `is`, `is not` (`Comparison`) | Strict comparisons. | Sugar |
| `x as eur` (`UnitConversion` to a unit) | `as`. | Sugar |
| `x as eur as number` | Magnitude in a unit (`in_unit`). | Sugar |
| `5 as eur` (number to measure), `5 eur as kilogram` (cross-family relabel), `as percent`, `as time`, `as date`, `as boolean` | Conversion primitives. | Sugar, not implemented |
| `sqrt`, `sin`, …, `abs` (`MathematicalComputation`) | Approximate and exact primitives (section 8). | Sugar, not implemented |
| `x is veto`, `x is not veto` (`ResultIsVeto`) | `is_veto`, with `not`. | Sugar |
| `text list`, `money list` in expression position (`ListType`) | An empty typed list literal. | Sugar |
| `-> sum`, `-> avg`, `-> product`, `-> min`, `-> max`, with or without an argument | Folds; without an argument, the element itself is the body. | Sugar |
| `-> count` | `fold_count`. | Sugar |
| `-> any`, `-> all`, `-> where` (value-list and instance-list forms) | Absorbing folds and `filter`, with the element binder. | Sugar |
| `-> sort asc|desc`, `-> top n` | `sort`, `top` (5.2). | Sugar, not implemented |
| `-> first`, `-> last` | `first`, `last`. | Sugar |
| `-> find k` (by key or row number) | `find` (5.2). | Sugar, not implemented |
| `-> with rows` on a list expression | Append, `++`, of a list literal. | Sugar, not implemented |
| `-> key a, b` on a list expression | A keyed list. | Sugar |
| `x -> round`, `x -> floor 15 minute` (`StepRounding`) | Rounding primitives (section 8). | Sugar, not implemented |
| `(e).field` (`Member`) | Projection. | Sugar |

## 7. Temporal versions

Checked against the engine with `lemma evaluate` on a spec with two versions, imported pinned and unpinned:

- inside a pinned dependency, the version is the one active at the pin date, but `now` is the evaluation instant;
- inside an unpinned dependency, both follow the evaluation instant.

So today's language has two time values that coincide at the root: the instant that selects versions, and `now`. Pins move the first and not the second. The sugar below follows today's behavior, which needs a second implicit parameter `?effective` next to `?now` (gap G9). Section 10 asks you to decide whether to keep that.

| Construct | Core pattern | Class |
|---|---|---|
| Versions `spec pricing`, `spec pricing 2025-01-01` | One definition per version. Where a spec name is used, a `choose` on `?effective` over the versions' applications, scanned from the latest version: `choose(veto "no version active"; ?effective >= 2025-01-01 ⇒ pricing@2025(…), …)`. The applications share the alias name, so their request keys are the same in every version. | Sugar, with gap G8 |
| Unpinned `uses dep` | The version `choose` reads `?effective` from the consumer. | Sugar |
| Pinned `uses dep 2025-06-01` | The application binds `?effective := 2025-06-01` for the dependency and everything below it. Core providers are per definition, not per application. | Core gap G7 |
| Dynamic pin `uses dep -> effective birth_date` | The application binds `?effective := birth_date`. | Core gap G7 |
| Slicing a consumer at dependency boundaries | Not needed: the version `choose` decides at evaluation. `as_of` folds it when the instant is known. | Sugar |
| Coverage: an unpinned dependency must exist across the consumer's range | Totality of the version `choose` over the static domain of `?effective`: the consumer version's own range. A gap is a static error. For a dynamic pin the domain is not static, so an uncovered instant vetoes, as today. | Sugar |
| Interface compatibility: names read through an unpinned import keep their type across versions | Typing of a projection on a `choose` whose candidates are different definitions: the projected field must have one type in every candidate within the domain. The core types `choose` over records of one definition only. | Core gap G8 |
| Under a dynamic pin, option sets may differ across versions; under an unpinned import, type sameness also covers constraints such as `maximum` and `help` text | In the core, options and constraints are refinements, checked at evaluation, so they never affect typing. The core explains why a dynamic pin can allow differing options. The stricter rule for unpinned imports is a policy that a query can check (`interface_diff` extended with refinements). Including `help`, which has no semantics, in it does not fit. | Does not fit (the `help` part) |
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
| G7 | Implicit bindings scoped to one application, not to a whole definition. | Small |
| G8 | A version family: `choose` over instances of different definitions, with projection typed field by field over the candidates in the static domain. | Medium |
| G9 | A second time parameter, `?effective`, for version selection. See section 10. | Small, or none |
| G10 | Seeded typing of a result read through its own self-list, as the engine does today. | Small |
| G11 | Change-point rules for calendar windows and ranges relative to `?now`. | Medium |
| G12 | A parameter of record type (a single-instance data slot). | Small |
| G13 | The display unit and scales of an empty sum of measures (`CORE.md` section 11). | Small |

## 10. Decision needed

Today a pin selects a dependency's version, but `now` inside the pinned dependency stays the evaluation instant. Two options:

1. **Keep today's behavior.** The core has `?now` and `?effective`, equal at the root, and pins bind only `?effective`. This needs gap G9. It also means that in the version-free direction, pinning cannot be expressed as binding `now`.
2. **One time parameter.** A pin binds `?now` for the dependency, so a pinned dependency sees the pin date as `now` too, for age calculations, `in past`, and everything else that reads `now`. This changes the meaning of pinned specs that read `now`, and it is what a version-free language with "pin by binding `now`" would do.

## 11. Summary

Sections 1 to 7 have 93 rows. Several rows can share one gap.

| Class | Rows |
|---|---|
| Sugar: maps onto concepts `CORE.md` defines | 69 |
| of which the Rust core does not implement the primitive or type yet | 12 |
| Sugar that also needs a core gap | 4 |
| Core gap | 14 |
| Surface only | 4 |
| Does not fit | 1 (`help` text as part of interface compatibility) |
| Rejected by planning, not part of the language | 1 (`-> option` rows on instance lists) |

The core gaps are 13 concepts (section 9). Two are large or medium in the type system (compound units, family extension), three are medium elsewhere (nested-path arguments, version families, calendar change points), and the rest are small. None of them breaks totality, determinism or first-order application, so the stop criterion of the plan is not met.

Elaboration (phase 4) implements none of this yet: it is the mapping it will follow.
