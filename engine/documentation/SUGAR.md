# Lemma surface lowered to the IR

This document gives the lowering of the surface language (`cli/documentation`) into the IR of `engine/verification/lean/Specification/Ir`, the static errors the front end reports before the IR checks a program, and the layers around the IR: requests, responses and error presentation. The lowering is designed from the IR towards the surface: each construct is stated as the IR terms it denotes. The front end implements it as elaboration into IR terms, then lets the IR checker accept or reject the result (`VERIFIED.md`, Decisions). It is a record of decisions and is removed once the front end is proven.

**Reading** marks a proposed interpretation that still needs checking. Unmarked rules define the intended behaviour.

Notation: `⟦s⟧` is the IR term a surface construct `s` lowers to. `violate(g, ē)` is the term `Expr.violate`, written without the type it stands for. A goal `g` is a label of the program: the name of a surface construct (`minimum`, `maximum`, `options`, …) or the author's text. Every member the front end makes is declared `about` the surface member it came from (`Program`). `count(l)` is `sum(l, z. 1)`. A surface name that resolves to a member or a binder is written as that name. Every binder a lowering introduces gets a fresh label, distinct from every other binder and member of the definition (`Scoped`), and a fresh label for an application differs from every other application name of the definition (`Program`). Every copy of a lowered subterm, in a lowering that uses it more than once, gets fresh binder labels and application names of its own. The IR admits no application in the body of a list operator that is not closed below (`Program.ClosedBelow`, `Scoped`): it binds every member with a `given` of its definition, and so does every application in the definitions that it reaches through applications, transitively. No lowering places another there. A surface expression that would (a list expression with `-> with` rows inside a condition, key or element expression of a list operation, or a lookup key) is a front-end error that names the expression: it is written as a rule outside the list operation and read there. An application closed below is allowed there: the calendar and the rows of a list that bind every member are such, when no application below them leaves a `given` unbound. `unit(e, M, u)` stands for `unit((e, M, u)^1)` (`Expr`). `Calendar(at: a, offset: o)` and the other definitions of the standard library stand for a closed application with a fresh name. A projection `e.l` is written without its definition set `D̄`; the front end sets `D̄` to the definitions of the inferred instance type of `e` (`Expr.project`).

## 1. Programs

| Construct | Lowering |
|---|---|
| `repo name` | A namespace for definition names. Two definitions of one name in two repositories are two IR definitions. |
| Repository qualifier on `uses` (`accounting invoice`, `@owner/name x`) | Name resolution to an IR definition. Spec names and repository names contain no dots. |
| `spec name` | An IR definition. |
| `global spec name` | An ordinary definition whose external data is shared within each consuming repository. See [repository inputs](#repository-inputs). |
| `spec name 2025-01-01` | A temporal version: one IR definition per version (section 7). |
| Commentary `"""…"""`, `meta key: value` | Annotations of the definition, with no semantics. Duplicate `meta` keys are a front-end error. |
| A date or time written with an offset | The instant, or the standing, that it stands for (6.4). The offset and the form are kept for display only. |
| A date or time written without an offset | Use UTC. An omitted clock means midnight. A year in a date position starts on 1 January (section 9). |
| A program that reads dates | The front end synthesizes the definitions of the calendar (6.4) in the program. |

## 2. Data declarations

A `data` declaration declares a member and may declare a measure that other declarations extend.

| Construct | Lowering |
|---|---|
| `data x: 35` | A member `x : number = given else 35`. |
| `data x: number`, `date`, `text`, … | A member `x : T about x = given`: a `present` violation when nothing supplies it. |
| `data x: number -> with 50` | `x : number = given else 50`. |
| `-> suggest v`, `-> help "…"` | Annotations for interviews and documentation. Planning checks a scalar or range suggestion against its declared type. Both endpoints must match the range type, and clock times must use the same offset. Suggestions and help produce no evaluation expressions. An input with only a suggestion remains required. |
| `-> minimum t`, `-> maximum t` | The constraints `(y. ge(y, ⟦t⟧), minimum, [⟦t⟧])` and `(y. le(y, ⟦t⟧), maximum, [⟦t⟧])` of the datum. |
| `-> option v`, `-> options v₁, …, vₙ` | One constraint `(y. any([⟦v₁⟧, …, ⟦vₙ⟧], z. eq(y, z)), options, [⟦v₁⟧, …, ⟦vₙ⟧])`, with `eq(y, z)` the term `is(y, z)`, and on a range type `and(is(lower(y), lower(z)), is(upper(y), upper(z)))`. `any` is decided by an option that matches, so an option that is a violation matters only when none matches: then the check is that violation. A later `-> option` adds to the same list. |
| `-> options some_rule` (a rule whose result is a list) | `(y. any(some_rule, z. eq(y, z)), options, [])`: a list is no argument of a goal. When the rule itself is a violation and nothing matches, so is the check. |
| `-> decimals n` (number only) | `(y. is(round(y, 10⁻ⁿ), y), decimals, [n])`. On a ratio or a measure it is a front-end error: their precision depends on the unit, and a rule rounds them to a step instead. |
| `-> length n` (text) | `(y. is(text_length(y), n), length, [n])`. |
| `-> lower t`, `-> upper t` on a range | `(y. ge(lower(y), ⟦t⟧), lower, [⟦t⟧])`, `(y. le(upper(y), ⟦t⟧), upper, [⟦t⟧])`. |
| Span `-> minimum t`, `-> maximum t` on a range | A comparison of the span of `y` (6.4) with `⟦t⟧`. A named element type contributes its scalar minimum and maximum as lower and upper endpoint limits. Its scalar fallback and suggestion stay on that type. |
| Parent type `data price: money` | The parent's type, with the parent's constraints before the child's. |
| Parent type from another spec `data country: iso.code` | The type declared by that definition. |
| `data period: date range`, `money range` | `range(date)`, `range(measure(M))`. `boolean range` and `text range` are front-end errors: the element has no order. |
| A value list `data fares: money list`, `data codes: text list` | A member of type `list(E)`, with `E` the element type, `= given else []` (the empty list is the fallback: a list with nothing supplied and no fallback would be a `present` violation). Each constraint `(y. c, g, ā)` of the element type, and that of the options of the list, is `(y. all(y, e. c[e/y]), g, ā)` of the list, with `e` a fresh binder. `minimum`, `maximum`, `decimals` and `length` on the list itself are a front-end error. |

Planning rejects negative width limits, a lower endpoint above the upper endpoint, and a minimum width above the maximum. A fixed minimum width must fit between fixed endpoint limits. A date range uses either calendar periods or durations for its width limits. For literal ranges, Core checks suggestions and fallbacks against the bounds whose unit sizes are known at planning time. Bounds that depend on a supplied rate are checked during evaluation.

**Constraints.** A constraint `(y. c, g, ā)` of a datum `x : T` is a check: `c` is a boolean expression, `y` stands for the member `x`, `g` is its goal, a fixed label per construct that names the constraint (`minimum`), and `ā` are its arguments, the bound as written (`18`). A datum with constraints `(y. c₁, g₁, ā₁), …, (y. cₙ, gₙ, āₙ)` lowers to two members. `x : T about x = given [else e]` is the external value. `x#checked : T about x = choose(x; not(cₙ[x/y]) ⇒ violate(gₙ, āₙ, T); …; not(c₁[x/y]) ⇒ violate(g₁, ā₁, T))` is the checked value, with a label that no other member has. The branches are in reverse order, so that the first check that is false decides (`Chooses`). A refused value is a violation with the source `(x, stated(g, ā))`. When `x` is a `present` violation, so is `x#checked`, because `choose` reads `x` in its conditions and passes the violation on.

Every read of `x` in a rule, in `-> with` and in a response is a read of `x#checked`. The member `x` is read by `x#checked` only, and a request key and an argument name `x`. That every read goes through the checks is a property of this lowering, and not of the IR (`Expr.given`). A datum without constraints is the one member `x`.

**Values of data.** All data needs a value, from the caller or from the author. Data that the spec gives a value (`data x: 35`, `-> with 50`, source rows) has a fallback: a key that is not given takes it, and a request may give another value, which asks another question. A list without declared rows has the empty list as fallback. Other data that is not given is a `present` violation. A value of the wrong shape, or one that a constraint refuses, is a violation and never takes the fallback. Nothing is given as absent: optionality that rules reason about is data of its own, such as `data has_discount: boolean`.

### 2.1 Measures and units

A measure type is a measure of the program (`Program`) and the tables of it that definitions hold.

| Construct | Lowering |
|---|---|
| `data money: measure` | The measure `money`, with a dimension of its own. The declaring definition holds a table of it. |
| `-> unit eur: 1.00` | A row `eur` of that table, with the size `1.00`. |
| `-> unit gbp: rate` (a data or rule of type number) | A row `gbp` of that table, with the size `rate`, an expression of the declaring definition. The size is data, and may differ per instance. |
| `-> unit eur_per_hour: eur/hour`, `-> unit kilonewton: 1000 kilogram * meter / second^2` | A row of a derived measure. Resolve and normalize the factors as described below. Write the size as `unit(fs)` or `mul(n, unit(fs))`, where `n` is the numeric coefficient. |
| `-> trait duration`, `-> trait calendar` | The table is of the measure of the duration, or of the calendar period, whose units `second`, with `microsecond`, and `month` have the sizes of 6.4. Without a trait a measure is a measure of its own dimension. |
| A child that adds units to a parent type | The same measure. The child's table has the parent's rows and the ones it adds. A value of the child type is of the parent type, and shows only the parent's units in a response. |
| `data price: shop.money` | The measure of that declaration, so the same measure: its tables in different instances are linked by the shared unit (`Program.Linked`). |

**Base measures.** For a measure with its own dimension, [Program.Linked](../verification/lean/Specification/Ir/Static.lean) requires a constant numeric unit if there are any tables. The tables must connect by shared unit names with the same literal size, possibly through other tables. This also applies across versions. A nonpositive literal size fails planning. A computed size that is not positive raises `scalePositive` when read.

**Derived measures.** The following is the lowering contract to implement and prove. The IR already checks [MeasureOk, FactorSize and SizeOk](../verification/lean/Specification/Ir/Static.lean). A derived measure has one list of measure and exponent pairs. Each row must use that list up to permutation, including multiplicity. Matching dimensions alone do not satisfy this check.

1. Resolve each occurrence to its defining instance, measure and unit before expansion. Keep the original occurrence and declaration spans. Detect a cycle in the definitions used for expansion and report its path. A reference to an earlier unit of the same measure need not be a cycle.
2. Compute a canonical **dimension** for comparison. Expand derived measures down to measures of their own dimension, multiply exponents along each path, negate divisor exponents, add exponents of equal base measures and remove zero totals. Order this comparison vector by resolved base measure identity. Check the existing IR bounds, including the nonempty dimension of a derived measure. Compare all rows of a measure against the same vector.
3. Separately construct the **ordered size expression**. Use one common factor multiset for the table. Preserve each row’s written evaluation order and the full instance of each unit. A decimal coefficient is exact. When expanding an unconditionally constant abbreviation, raise its coefficient to the enclosing exponent and combine it with the outer coefficient using exact arithmetic. Only fold operations proved to succeed within the IR limits. Keep an unexpanded factor when it is already in the common form and expanding it would lose a read.
4. Emit the row with the common factor list and the row's actual unit references. Generate the corresponding annotations and lower unit ranks on dependencies. Pass the result through ordinary planning. The front end has to justify every rewrite that changes the order, number or identity of reads, the first arithmetic failure or the subject of a violation. A dimension equality is insufficient. Report the conflicting rows and spans if there is no semantics-preserving common form. Never substitute a constant for a data-dependent size.

For example, with `newton = kilogram * meter / second^2` and constant positive base sizes, the abbreviation `kilonewton = 1000 newton` expands to the same factors with coefficient 1000. Likewise `newton * meter` and `kilogram * meter^2 / second^2` have the same dimension. Combining the two meter factors requires the same resolved unit and proof that the rewrite preserves arithmetic limits and observable dependencies. The product in [unit_product](../src/core/eval/units.rs) can fail at an intermediate power or multiplication.

For a counterexample to cancellation by dimension alone, consider two units of money with different exchange rates. Their quotient has zero money exponent, yet its value still depends on both rates. Even dividing a unit by itself can read a missing or invalid rate. Keep those reads and their order in the emitted expression. The front-end proof must cover supplied, missing and invalid rates, nested powers, alias cycles, distinct instances and exact-limit failures, as well as equality on successful constant examples.

**Products across instances.** The [compiler](../src/compiler/lower/units.rs) reads the sizes of the individual factors in their own instances. It uses exact size-one units to recover scalar coefficients and to express the final dimension. A generated size-one unit has a fresh label local to its owning table. It cannot connect two declarations of a measure, appear as a caller unit or be supplied in a request. The [conformance tests](../src/compiler/tests/units.rs) cover the order of missing rates, invalid sizes and arithmetic limits.

**Full names.** The IR names every unit in full: instance, measure and unit (`Expr.unit`). The front end writes the full name for every shorthand by the rules of 6.1, and never leaves a name for the IR to resolve.

## 3. Lists, instance lists and keyed lists

**Row isolation.** Each placement of a spec into a row creates a local copy, recursively including nested uses. Even two placements of the same configured instance have independent local inputs. An explicit binding or a [repository input](#repository-inputs) can supply both rows. Preserve explicit `-> with` bindings and the scope in which their expressions were written. A binding to a common employer can therefore read one caller input for every row. An unbound salary belongs to each row separately. Supplying the original instance's salary cannot fill either row.

For a named source row, instantiate the use again with a fresh application label for that position and its original bindings. Apply the same rule inside list arguments. A read of an existing row keeps its identity. The compiler may share definitions and storage whenever sharing is invisible to the author and caller.

A table is a list of instances of one definition (`Value.keyed`).

| Construct | Lowering |
|---|---|
| `data staff: employee list` | A member `staff : list(inst([employee])) = given else []`. The request gives a row count, and row `j` has the keys `[…, staff, j, field]` (`Evidence.KeyOf`), written `staff.j.field` (section 9). |
| `-> with name: "Ada", salary: 9_000 eur` source rows | The fallback `[employee[s₁](name = "Ada", salary = ⟦9_000 eur⟧), …]`, with `sⱼ` a fresh label per source row: an application name is one label. A row's bound members are sealed; the others are open under the keys `[…, sⱼ, field]`, written `staff.j.field` (section 9). Request rows replace the fallback. |
| `-> with ada, grace` (named `uses` instances as rows) | The fallback contains fresh applications for the two positions, carrying the bindings of `ada` and `grace` respectively. Open fields use `staff.j.field` (section 9). |
| `-> with rows: catalog.rows` (a list reference) | An argument binding the list member to that list term. The member is sealed. |
| Self-list `data components: part list` inside `spec part` | A row member (`Elem.row`): `components : list(row(part)) = given else []`. `-> with` rows of its own on a self-list are a front-end error that names the member: every row would have rows again. A use that binds it: copies, below. |
| A named use as a row, `-> with children: left, right` on `uses mix: node` | An argument `children` containing two fresh row applications configured from `left` and `right`. Open inputs belong under `mix.children.1` and `mix.children.2`. When `children` is a self-list of `node`, `mix` is an application of a copy of `node`, below. |
| `data fares: money list -> with 89 eur, 120 eur` | The fallback `[⟦89 eur⟧, ⟦120 eur⟧]`. |
| `rule catalog: row list -> with n: 5` | A member whose expression is a list literal of applications `row[sⱼ](n = 5)`, with `sⱼ` a fresh label per row. Its rows are sealed, for such a list is a catalog that the caller does not replace: a row that leaves a member with a `given` open, in its own instance or in one that its expressions make, transitively, is a front-end error that names the rule, the row and the member. The same holds for rows that a rule appends (`staff -> with name: "Ada"`, section 6.5). |
| `-> option` rows on an instance list | A front-end error: a list of spec instances takes no options. |
| An instance list whose element spec has versions | A use of the element spec: one member whose rows are instances of the element version, or, under a pin or with several selectable versions, instances of a synthesized row definition that holds the use's selection (section 7, rows). |

**Definition specialisation.** Multiple independent rows can use one specialised definition. A row member has no argument (`Elem.row`), and a definition does not apply itself. A use that binds a self-list is an application of a copy of the definition, in which that member is an ordinary list member. `part⁰` is `part` as section 1 lowers it. A use of `part` that binds its self-lists `l₁, …, lₘ` (`m ≥ 1`) to lists whose elements are instances of the definitions `V` is an application of the definition `part⟨l₁, …, lₘ; V⟩`: the members of `part`, with every `lᵢ` of type `list(inst(V))` and every expression that reads an element of `lᵢ` carrying `V` (section 7, where versions meet). Equal `l̄` and `V` are one copy. The copy has the members of `part` and the keys of the use (`mix.is_leaf`), so a copy is not visible in a request or a response.

- A copy is listed after the definitions of `V` and before the spec that applies it. Its members have higher ranks than theirs: a read of a row is a read of a lower definition. So only the rows of `part⁰` are rows of a request, and `children` of an element of `V` is that element's own.
- An expression that reads an instance that a use or a list holds carries the definitions that can be there: `[node⁰]`, `[node⁰, node⟨children; [node⁰]⟩]`.
- A list member of another spec that receives copies (`-> with rows: mix.children` on `uses c: consumer`) makes `c` an application of a copy of `consumer` in the same way. A list that a request can give has rows of `part⁰` only.
- A copy holds the tables of the measures that `part` holds, with the sizes of its own copy.
- Wiring that needs a copy of itself (`uses a: node -> with children: b` with `uses b: node -> with children: a`) is a front-end error that names the uses: no finite number of copies serves it.

**Bindings that hold for rows.** The `-> with` of a `uses` also holds for every row of a list that names its alias, request rows and written rows alike. For a list `l` of a definition `H` whose alias binds the field `f` to `e`:

- **Reading:** the IR has no value that a row reads from the list that holds it. The front end splits the element definition `d` into a definition `d⁻` that has the open fields of the rows, and a definition `d⟨f⟩` with `f` a member bound by an argument, and writes `l` as the result of a `map` over the rows of `d⁻` that applies `d⟨f⟩` to each, with `f = ⟦e⟧` and the other fields read from the row. The application binds every member with a `given`, so it is closed, and it may stand in the body when every application in `d⟨f⟩` and below it is closed too (`Program.ClosedBelow`, `Scoped`). The request rows are the rows of `d⁻`, with the keys `[…, l, j, field]`.
- So `e` is read in `H`, and data it asks for is asked of `H`, once.
- A bound field is never given: a request key for `f` of a row is a request error, a written row that sets `f` is a front-end error, and `show` lists it as no field of the rows.
- Front-end errors: a binding of a `-> key` field; a binding that reads, directly or through other members, the rows that it binds (a cycle). A row that a rule appends sets its own fields.

**Keyed lists.** `-> key k₁, …, kₙ` on a list of rows of a definition `d` is the declaration `key k₁, …, kₙ` of `d` (`Program`), with a key member of a range type last: at most one key member is a range, and a second one is a front-end error that names it. Values of a key are written in `-> key` order; the front end moves the one for the range to the end.

- **Uniqueness of request rows.** A keyed list member carries the constraint `(y. unique(y), duplicate_key, [])`. `unique` reads the keys strict, so a row with a key such as `5...5`, that contains no value, makes the check the violation `keyContainsValue` (`keyedOut`). With duplicate request rows the check is false, and the list is a violation `stated(duplicate_key, [])`. A fallback is checked as a supplied value is.
- **The index.** For a keyed list member `l` of a definition that some lookup reads, the definition has one more member `l#key = index(l)`, with a label that no other member has. It is not shown in a response. A list that is no member, such as `filter` of one, is made a member of the definition whose member or binder it reads innermost, when it reads only members of one instance; otherwise it is indexed where it is read.
- **Literal rows** (source rows, `-> with` rows on a keyed list expression): duplicate and overlapping keys are front-end errors. Two rows conflict when every key member conflicts: equal scalars, or half-open ranges with a non-empty intersection. A row whose key is not all literals is not checked statically. Two literal ends are ordered without evaluation when both are plain numbers, dates or times, or amounts whose units have constant sizes, or amounts of units of one table (by magnitude, since a positive size preserves order). When the check must order two ends that cannot be ordered this way, it is a front-end error: the rows may overlap for some size.
- **Options on keys.** A literal key on a member with options must be one of those options: a front-end error otherwise.
- **Lookup by key** `l -> find v₁, …, vₙ`: `lookup(⟦l#key⟧, ⟦v₁⟧, …, ⟦vₙ⟧)`. The result is an instance, not a row of the own instance: a recursion over rows (`Elem.row`) that goes through a `find` by key is written with `find(⟦l⟧, y. K(y))`, with `K(y)` one condition per key member, `is(y.kᵢ, ⟦vᵢ⟧)` or `member(⟦vᵢ⟧, y.kᵢ)`.
- **Lookup by row number** `l -> find n` on a numbered list: `choose(last(top(⟦l⟧, n)); lt(count(⟦l⟧), n) ⇒ violate(no_row, [n]); lt(n, 1) ⇒ violate(no_row, [n]))`. A fractional `n` is the violation `countWhole` in `top`.

## 4. `uses`

**Local instances.** Each use imports an isolated instance of the whole spec, including its descendants. Repeated reads of one alias reach the same local instance. Two uses of one definition have separate paths. Each ordinary instance requests its own unbound data as needed, even when an ancestor has a member of the same name. The parent need neither redeclare nor forward those inputs. For example, a rule reading only `applicant.income.salary` introduces no demand for `partner.income.salary`.

An explicit `-> with` seals the destination. If its expression needs missing data, follow that expression to its source. Preserve the destination's checks. Adding a new input to a descendant requires no forwarding changes in the ancestors.

| Construct | Lowering |
|---|---|
| `uses alias: spec`, `uses spec` | A member `alias = spec[alias]()`. Its open members have keys `alias.x`. A use with several versions is a selection, with one application name per version (section 7). |
| `-> with x: 42` | An argument `x = 42`: a sealed member. |
| `-> with x: src`, `-> with x: p.doubled` | An argument that reads a member of the caller. When `p` is another use of the same spec, specialise as needed to avoid a definition-level cycle (below). Reject an actual dependency cycle. |
| `-> with x: 12 usd` | An argument `x = 12 * unit(…)`, with `unit` named by the rule of 6.1: the `usd` of the consuming spec. The used spec's own is written `10 shop.usd`. |
| `-> with pricing.tax_rate: x` (a path into a nested instance) | An application of a copy of the imported spec that passes the argument on, below. |
| `-> with x: i` with `i` an alias | A front-end error: a spec reference where a value is expected. Only members with a `given` can be provided: a consumer never injects or replaces another spec's `uses` instance. |

**Path bindings.** `uses p: product -> with pricing.tax_rate: e` binds data of `pricing` as `product` uses it. It is an application of the definition `product⟨pricing.tax_rate⟩`: the members of `product`, one more member `x` with a `given` and a label that no source name has, and in its application of `pricing` the argument `tax_rate = x`. The use applies it with `x = ⟦e⟧`, so `e` is read in the consumer.

- `x` has the declared type of `tax_rate`: the argument binds the member `tax_rate` of `pricing`, and `pricing` reads it through its `tax_rate#checked`, so the constraints of `tax_rate` are checked where `pricing` reads it. The key `p.pricing.tax_rate` is sealed.
- A longer path `a.b.c` makes a copy of each definition along it, and each passes the argument to the next.
- All path bindings of one use make one copy. Uses with the same paths and the same arguments share it. The copy has the members and the application names of the definition, so it is not visible in a request or a response. It is listed after the definitions that it applies and before the spec that applies it, as the copies of section 3 are.
- Every selectable version of every use along the path is copied, or takes the argument, and must type (section 7): a version without the member, or whose member types do not meet in one type for `x`, is a front-end error that names the versions.
- Front-end errors: a path to data that the spec on the way binds itself, which is sealed; a path through a list.

**Arguments through another instance of the same spec.** The ranking has one node per member of a definition, not per instance (`Ranked`). So where an argument `x: e` of a use of `n` reads, directly or through other members, a member of another instance of `n` that reads `x`, as in `uses a: tax` with `uses b: tax -> with income: a.net` where `net` reads `income`, the front end applies a copy of `n` for the use that is fed: another definition, with the members and application names of `n`, so that no cycle is left. Copies are made along a chain of such uses, one per link, and are listed as the copies of section 3. An argument that reads, directly or through other members, a member of the very instance it binds is a cycle: the front end reports it and names its members (section 10).

### Repository inputs

The author of a spec declares `global spec`. Consumers write ordinary `uses`. Reject `uses global x` at the use site. Every use still creates an isolated instance. Only the external inputs declared by the global spec are shared. Its rules, bindings, ordinary descendants and row-local calculations belong to each instance.

The embedded [standard library](FRONTEND.md#repository-inputs-and-lemma-std) declares `global spec std` in `repo lemma`. It contains the standard measures and units and declares `data now: date`. A calculation that uses only kilograms has no demand for the date.

```lemma
repo tax

spec income_tax

uses lemma std

data birth_date: date

rule age:
  birth_date...std.now as year


repo payroll

spec salary

uses lemma std

uses current: tax income_tax
  -> with std.now: std.now

uses historical: tax income_tax 2021
  -> with std.now: 2021-06-01
```

- **Ownership.** Two specs in `payroll` importing `lemma std` share one source for `std.now`, even under different aliases or in different rows. A use in `tax` has its own source. The repository publishing the global declaration does not tie those consumers together. Every evaluation starts with its own request.
- **Crossing a boundary.** In `current`, the destination on the left resolves inside `income_tax`. The expression on the right resolves in `salary`. The binding supplies that global field throughout the imported `tax` subtree, including deeper imports of the same global declaration. A further crossing into another repository requires its own binding. Removing the binding makes `tax` request its own date.
- **Overrides.** A nearer explicit binding for the field takes precedence over an inherited binding, which takes precedence over the repository input. A missing value or violation in a chosen binding follows that expression. Never retry a lower-priority source. An override affects only its branch. Preserve duplicate destination and sealed ordinary input errors.
- **Selection.** The pin in `historical` selects the spec in force at the start of 2021. Its date binding supplies the calculation instant. Neither supplies the other. The two birth dates remain independently writable.
- **Demand.** Lower all consumers of a shared input to one Core source. One request entry supplies it. With no supplied value, demand for it produces one public key, even through multiple read paths. Preserve the distinct meanings of Needed, Known and must. A branch that cannot read the input introduces no demand for it.

## 5. Rules

| Construct | Lowering |
|---|---|
| `rule r: e` | A member `r : T = ⟦e⟧` with no `given`, with `T` inferred (`VERIFIED.md`, Decisions). |
| `e₀ unless c₁ then e₁ … unless cₙ then eₙ` | `choose(⟦e₀⟧; ⟦c₁⟧ ⇒ ⟦e₁⟧; …; ⟦cₙ⟧ ⇒ ⟦eₙ⟧)`. The last true condition wins. Lemma has no other conditional. |
| `veto "message"` | `violate(message, [])`, with the author's text as the label of the goal. |
| `veto` | `violate(veto, [])`. |

## 6. Expressions

### 6.1 Literals and units

| Construct | Lowering |
|---|---|
| Number, text, boolean literals | IR literals. |
| Date and time literals | Section 1. |
| `25%`, `3%%`, `50 basis_point` | `to_ratio(1/4)`, `to_ratio(3/1000)`, `to_ratio(50/10000)`: the unit is a literal factor (`percent` 100, `permille` 1000, a declared `-> unit basis_point: 10000`). Ratio units are written by the front end, and the IR sees only the ratio. |
| `9_000 eur` | `9000 * unit(e, money, eur)`, with the instance `e` by the rule below. |
| Range literal `lo...hi` | `range(⟦lo⟧, ⟦hi⟧)`. |
| `std.now` | A projection through `uses lemma std`. A different alias changes the reference spelling. |
| `now` | An ordinary local member reference. Declare `data now: date` where needed. Lower it like any other date input, including its fallback, checks, instance path and explicit bindings. |

**Unit qualification.** The full name is the default. For an imported unit use `invoice.money.usd`. Accept `invoice.usd` when the import uniquely identifies the measure, and `usd` when its meaning is unique in context. Resolve shorthand to the same qualified unit for literals, conversions and compound factors. Report ambiguous spellings with the qualified alternatives.

**Which unit a bare name is.** A bare unit written with a number names one unit, and so one instance `e` that holds its table of the measure, only where it has one possible size. The front end decides this from the specs alone:

| Unit | Sizes in play | Bare unit |
|---|---|---|
| A unit of a constant size, such as `eur: 1` | one, in every instance | works: `e` is the instance of the consuming spec when it holds the table, and otherwise the one instance that does |
| A size from data, from one source | one | works: `e` is that source |
| A size from data that each row or import can have of its own | possibly many | full name |
| A constant size that differs between two versions that are both in play | two | full name |

- A value set by `uses line -> with` is set in every row of a list of that name, so such a size has one source. A written row names its own unit as `lines.money.gbp`.
- Sizes from data that happen to be equal at evaluation still need the full name.
- A bare name with more than one meaning is a front-end error that asks for the full name. There is no order of precedence.
- The full name is import, measure and unit, as in `shop.money.usd`. `shop.usd` also works where `shop` has only one measure with a `usd`.
- The same rule holds in a `-> with`, in a list and in a request alike. That a bare unit got the right full name is part of the later proof of the front end.

### 6.2 Arithmetic and dimensions

The IR computes and checks the dimension of every product, quotient and power (`Typed.unit`, `opType`). The front end computes dimensions too, to choose the measure that a result goes into and to report an error with its span.

| Construct | Lowering |
|---|---|
| `a + b`, `a - b` on measures | `add`, `sub`. Measures of different dimensions are a front-end error. |
| `a + b`, `a - b` on scalars | `add`, `sub`. A number plus or minus a ratio is a front-end error. |
| `x * r`, `r * x`, `x / r` with one measure `x` and `r` a number or a ratio | `mul`, `div`. |
| A product or a quotient of two or more measures, a number divided by a measure, or a power of a measure | `mul`, `div`, `pow`: a dimension combines, and the IR types the result as a number when it is empty and as a measure otherwise. A result that is returned, bound or listed needs named units to show (section 9): one whose dimension has no measure with named units is a front-end error. A dimension with a measure that is not named combines as it is. |
| A ratio divided by a measure | A front-end error, as it is untyped in the IR (`Typed`). |
| `x ^ n` on a measure | `n` must be an integer literal, negative allowed. Another exponent on a measure is a front-end error. |
| A measure as an exponent | A front-end error. |
| `mod`, `abs`, `sqrt`, `sin`, …, `exp`, `^` on scalars | The primitives of `Op.apply`. |
| `>`, `<`, `>=`, `<=`, `is`, `is not` | `gt`, `lt`, `ge`, `le`, `is`; `is not` is `not(is(…))`. On measures of one dimension. |
| `and`, `or`, `not` | `and`, `or`, `not`. |
| `x -> round`, `-> floor`, `-> ceil` | `round(⟦x⟧)`; on a measure or a ratio without a step it is a front-end error that suggests a step. |
| `x -> round s` | `round(⟦x⟧, ⟦s⟧)`. The step must be a positive literal of `x`'s kind or dimension: a front-end error otherwise. |

### 6.3 Conversions

A value carries no unit (`Value.amt`). A conversion names the unit it uses, in full.

| Construct | Lowering |
|---|---|
| `x as u`, `u` a bare unit of `x`'s measure | `⟦x⟧`: the amount stays, and a response shows it in the named units that are available (section 9). |
| `x as u as number` | `div(⟦x⟧, unit(e, M, u))`: a number. `e` is the instance of the source of `x`: the instance whose table `x`'s measure units come from. If the possible sources leave the unit ambiguous, require qualification. |
| `x as b.money.usd` | The same, with `e = b`: the unit of the instance the name says, whatever the source of the value. |
| `x as u` across dimensions (`5 eur as gram`) | A front-end error. There is no relabel: moving a number across measures is written out, as in `(x as eur as number) * 1 kilogram`. |
| `n as eur` with `n` a number | `mul(⟦n⟧, unit(e, money, eur))`. |
| `n as u` with `n` a number and `u` a ratio unit: percent, permille or a declared one | `to_ratio(⟦n⟧)`: the number keeps its value, so `0.25 as percent` is `25%`. |
| `r as u` with `r` a ratio and `u` a ratio unit | `⟦r⟧`: a response shows a ratio in every ratio unit (section 9). |
| `r as number`, `r as u as number` with `r` a ratio | `to_number(⟦r⟧)`: the proportion, so `25% as percent as number` is `0.25`. |
| `d as time` | `Calendar(at: ⟦d⟧, offset: offset).time` (6.4). The identity on a time. |

**The source of a value.** The front end determines statically, for every expression of a measure type, the instances whose tables its units come from: a member of an instance `a` has `a`, a sum or a product the union of its operands'. Apply the same uniqueness check as in section 6.1. If `price` and `fee` use independently supplied USD rates, reject `(price + fee) as usd` and offer the qualified alternatives, such as `invoice.money.usd` and `expenses.money.usd`. A value picked from a list of values, as by `lines -> max amount`, has the instances of its rows: with rows that each have their own size, a conversion to a bare unit is a front-end error.

### 6.4 Dates, times and ranges

The IR has no date and no time (`VERIFIED.md`, Decisions). The surface has the types `date`, `time` and `number` for an offset, and the front end types their arithmetic: a date plus or minus a duration, or a calendar period, is a date; two dates differ by a duration; a date plus a date, or times a number, is a front-end error, and so is a duration where a date is meant. Everything below is lowered to amounts and expressions.

**Representation.** A **date** is an amount of the duration: the seconds from the **origin**, 0001-01-01T00:00 in UTC, times `unit(self, duration, second)`. It carries no offset and no form. A **time** is a standing, the amount of the duration from the start of a day, with the offset in which it was read taken out: `14:00` in `+02:00` is 12:00, and `23:00` in `-02:00` is 25:00; it is not wrapped into the day. An **offset** is a number of minutes. The table of the duration holds `second` of size 1 and `microsecond` of size 1/1,000,000, and that of the calendar period `month` of size 1 (2.1). Dates and times are ordered as amounts, so a date written in two offsets is one date.

**Checks.** A date is **valid** when it is a whole number of microseconds, `is(mod(x / unit(self, duration, microsecond), 1), 0)`, from the origin up to, and not including, 10000-01-01T00:00 in UTC: at least 0 and less than 315,537,897,600 seconds. A time is valid when it is whole microseconds, greater than -24 hours and less than 48 hours. An offset is valid when it is whole and less than 1,440 minutes either way. Every data member of the type `date` or `time` has the validity as constraints of its `given`, with the messages `the date is out of range`, `the time is out of range` and `the seconds are not a whole number of microseconds`, and the calendar definitions check their offset, with `the offset is not valid`. The IR checks none of this.

**Arithmetic.** `d + x` and `d - x` for a date or a time `d` and a duration `x` is `r = add(⟦d⟧, ⟦x⟧)` or `sub(⟦d⟧, ⟦x⟧)` under `choose(r; invalid_range(r) ⇒ violate(date_out_of_range, [r]); not_whole(r) ⇒ violate(not_whole_microseconds, [r]))`, with the range of a time for a time and the goal `time_out_of_range`. A difference `a - b` of two dates, or of two times, is `sub(⟦a⟧, ⟦b⟧)`, a duration. So a computed date is valid or a violation, wherever it is made.

**Relative dates.** In the translations for `past`, `future` and calendar periods relative to today, resolve `now` as a local date member. Apply ordinary name and type checks. An undeclared name is a planning error. A declared input without a value or fallback produces a `present` requirement when demanded. No implicit member or parent binding is generated.

**The calendar.** In the translations below, `offset` is a fixed offset in minutes, zero when omitted (section 9). A program that reads dates or calendar periods has these definitions, which the front end must synthesize and call by an application closed below (`Program.ClosedBelow`); each definition that reads `unit(self, duration, second)` or `unit(self, period, month)` has its table of the duration or of the calendar period. Their meaning is the calendar's own, proven of the lowering in work of its own.

`Calendar(at, offset)`, with `at` a `date` and `offset` a number, has the members:

- `local`, the seconds of `at` in the offset: `at / unit(self, duration, second) + 60 · offset`;
- `day`, `floor(local / 86400)`, the days since 0001-01-01 of the local calendar, and `clock`, `local - 86400 · day`;
- `civil_year`, `civil_month` and `civil_day`, the Gregorian date of `day`. With `z = day + 306`, `era = floor(z / 146097)`, `doe = z - 146097 · era`, `yoe = floor((doe - floor(doe / 1460) + floor(doe / 36524) - floor(doe / 146096)) / 365)`, `doy = doe - (365 · yoe + floor(yoe / 4) - floor(yoe / 100))`, `mp = floor((5 · doy + 2) / 153)`: the day is `doy - floor((153 · mp + 2) / 5) + 1`, the month is `mp + 3` for `mp < 10` and `mp - 9` otherwise, and the year is `yoe + 400 · era`, plus 1 for a month of at most 2;
- `year`, `month` and `week`, each a `range(date)` from the first instant of the local year, month or week containing `at` up to the first instant of the next. A week starts on Monday: 0001-01-01 is a Monday, so it starts at `day - mod(day, 7)`;
- `time`, `(clock - 60 · offset) · unit(self, duration, second)`: the time of day of `at` in the offset, as a standing.

An instant of a local day `k` and clock `σ` is `(86400 · k + σ - 60 · offset) · unit(self, duration, second)`, and the days since 0001-01-01 of a Gregorian date `(y, m, d)` are `z - 306` with `y' = y` less 1 for `m ≤ 2`, `era = floor(y' / 400)`, `yoe = y' - 400 · era`, `doy = floor((153 · c + 2) / 5) + d - 1` with `c = m - 3` for `m > 2` and `m + 9` otherwise, `doe = 365 · yoe + floor(yoe / 4) - floor(yoe / 100) + doy` and `z = 146097 · era + doe`. A year is a leap year when `mod(y, 4) = 0` and `mod(y, 100) ≠ 0` or `mod(y, 400) = 0`. A month has 31 days, but 30 for April, June, September and November, and 28, or 29 in a leap year, for February.

`Shifted(at, months, offset)` has the member `date`: `at` moved by `months`, an amount of the calendar period, which is read as the number `n = months / unit(self, period, month)` and must be whole, else `violate(months_not_whole, [n])`. With `civil_year` and `civil_month` those of `Calendar(at, offset)` and `t = 12 · civil_year + civil_month - 1 + n`, the year is `floor(t / 12)`, the month `t` less 12 times that, plus 1, and the day is the least of `civil_day` and the days of that month. The result is that day at `clock` in the offset, valid as above.

`Spanned(between, offset)`, with `between` a `range(date)`, has the member `months`: the amount of the calendar period `n · unit(self, period, month)`, for the greatest whole `n` with `Shifted(lower, n, offset) ≤ upper`. It is the difference of `12 · civil_year + civil_month` of the two ends, or one less when that shift is after `upper`.

**The calendar's theorem.** For every date and every valid offset, `civil_year`, `civil_month` and `civil_day` of `Calendar` are the Gregorian date of the local day of the date; the instant of a Gregorian date, taken in the same offset, is the date; every month has its days; `month`, `year` and `week` contain the date, and the next of each starts where it ends; `Shifted` is the date of the clamped day; `Spanned` is the greatest whole number of months that fits. Wherever a result is valid the definitions give it, and otherwise a violation. It is a statement about the IR program that the front end lowers the calendar to, and it is proven with the lowering.

| Construct | Lowering |
|---|---|
| `d + x`, `x` a duration | `add(⟦d⟧, ⟦x⟧)`, checked as in the arithmetic above. |
| `d - x`, `x` a duration | `sub(⟦d⟧, ⟦x⟧)`, checked as in the arithmetic above. |
| `d + x`, `d - x`, `x` a calendar period | `Shifted(at: ⟦d⟧, months: ±⟦x⟧, offset: offset).date`. |
| `x in r` | `member(⟦x⟧, ⟦r⟧)`. A date tested against a time range is `member(Calendar(at: ⟦d⟧, offset: offset).time, ⟦r⟧)`. |
| `lower r`, `upper r` | `lower(⟦r⟧)`, `upper(⟦r⟧)`. |
| Span `r as u` of a range of measures | The difference `s = sub(upper(⟦r⟧), lower(⟦r⟧))`; then `r as u` is `s`, and `r as u as number` is the conversion of `s` (6.3). |
| Span `r as u` of a date range, `u` a duration unit | The difference `s = sub(upper(⟦r⟧), lower(⟦r⟧))`, an amount of the duration; then as above. |
| Span `r as u` of a date range, `u` a calendar unit | `Spanned(between: ⟦r⟧, offset: offset).months`. A span in a unit of another dimension is a front-end error. |
| Span of a time range, `r as u` with `u` a duration unit | `s = sub(upper(⟦r⟧), lower(⟦r⟧))`, then as above. A calendar unit is a front-end error. |
| Span of a number or a ratio range, `r as number` | `sub(upper(⟦r⟧), lower(⟦r⟧))`. A ratio range `as u` with `u` a ratio unit is the same. |
| A range where `+`, `-` or a comparison has a number, ratio or measure on the other side: `shift > 7 hour` | The span of the range takes its place, as above. |
| `x in past`, `x in future` | `lt(⟦x⟧, now)`, `gt(⟦x⟧, now)`. |
| `x in past N u`, `x in future N u` (inclusive) | `and(ge(⟦x⟧, ⟦now - N u⟧), le(⟦x⟧, now))`, respectively `and(ge(⟦x⟧, now), le(⟦x⟧, ⟦now + N u⟧))`, the sum or difference by the rows above. |
| `past N u`, `future N u` as a range | `range(⟦now - N u⟧, now)`, `range(now, ⟦now + N u⟧)`. |
| `x in calendar year` (`month`, `week`) | `member(⟦x⟧, Calendar(at: now, offset: offset).year)` (`month`, `week`). |
| `x in past calendar month`, `future` | `member(⟦x⟧, Calendar(at: ⟦now - 1 month⟧, offset: offset).month)`, with `1 month` added for `future`; a year shifts by 12 months, a week by 7 days. |
| `x not in calendar …` | `not(…)`. |

### 6.5 Violations, members and lists

| Construct | Lowering |
|---|---|
| `x is veto`, `x is not veto` | A front-end error: a final violation is final and nothing catches it (`FinalIsFinal`). The error says to state the condition that makes `x` a violation, so that what would violate is not read. |
| A reference `age`, `employee.salary` | A member, a projection or an element binder, after name resolution. |
| The implicit row value (`fares -> where >= 100 eur`) | The element binder of the list operator. |
| `(e).field` | `⟦e⟧.field`. |
| `text list`, `money list` in expression position | `[]` at that type. |
| `-> sum` | `sum(l, y. e)`. A body that is an intermediate of a dimension with no measure is a front-end error, as in 6.2. Without an argument the body is the element itself, here and in the rows below. |
| `-> avg` | `choose(div(sum(l, y. e), count(l)); is(count(l), 0) ⇒ violate(list_empty, []))`. |
| `-> min`, `-> max` | `first(sort(map(l, y. e), z. z, asc))`, respectively with `desc`. The sort is stable, so the first of equal least (greatest) values wins; an empty list gives the violation `listNotEmpty` from `first`. |
| `-> product` | `product(l, y. e)`. |
| `-> count` | `count(l)`. |
| `-> any`, `-> all`, `-> where` | `any`, `all`, `filter`. |
| `-> sort asc`, `-> sort desc`, `-> top n` | `sort(l, y. e, asc)`, `sort(l, y. e, desc)`, `top(l, n)`. |
| `-> first`, `-> last` | `first(l)`, `last(l)`. |
| `-> with rows` on a list expression | `l ++ [rows]`. |
| `-> key a, b` on a list expression | The key lowering of section 3. |

## 7. Temporal versions

The selection rules are settled. The translation to IR is proposed and its proof is deferred.

A spec name `n` has dated versions `n@d₁ … n@dₖ`, ordered by their effective-from dates `d₁ < … < dₖ`, and at most one version without a date, `n@-`, which starts at the beginning of time. `V(n)` is the set of all versions of `n`: the dated ones, and `n@-` when it exists. Versions are different specs: each version is one IR definition, and nothing ties two versions together except a use that selects among them.

**Identity and selection.** A spec's identity is its repository, name and effective-from date. The caller supplies the effective date for root selection. Rules have no access to that parameter. Each instance owns its calculation data, including any declared `now`.

In this section `selectionKey` denotes a compiler-private argument used only to choose versions. It starts at the caller’s effective date. An unpinned use inherits the key. A pin supplies its date for the selected subtree, including nested unpinned uses. A calculation over time uses each interval's key to select its versions. The compiler supplies these arguments internally. Keep the key out of the authored namespace and the data interface.

For example, `uses income_tax 2021` selects the declaration in force on 1 January 2021. Adding `-> with now: 2021-06-01` supplies 1 June to that instance's declared input. Removing the pin leaves the binding intact and restores inherited selection. An author can explicitly use a local date in `-> effective` to select a dependency by that datum.

**Every use is a selection of versions by a key.** Let `vᵢ = n@dᵢ[aᵢ](args)` be the application of version `i` with the arguments of the use. Its name `aᵢ` is the use's alias `a` when the use has one selectable version (below), and the label `a@dᵢ` (`a@-` for `n@-`) otherwise, which no surface name is. So application names are distinct (`Program`): each version has keys of its own in the IR and judges its own data. The caller's key is `a.x`, and the request layer delivers it to the versions that can be read and have `x` (section 9).

| Use | Key | Lowering |
|---|---|---|
| unpinned `uses a: n` | the caller's `selectionKey` | `choose(v₀; ge(selectionKey, d₁) ⇒ v₁; …; ge(selectionKey, dₖ) ⇒ vₖ)`. Each application inherits the caller's selection key. |
| dynamic pin `uses a: n -> effective e` | `⟦e⟧` | `choose(v₀; ge(⟦e⟧, d₁) ⇒ v₁; …; ge(⟦e⟧, dₖ) ⇒ vₖ)`, every `vᵢ` applied with `selectionKey = ⟦e⟧`. |
| literal pin `uses a: n 2025-06-01` | the pin date | One version, no selection: the version in force at the pin date, chosen statically, applied with `selectionKey = 2025-06-01`, so that the pinned dependency's own unpinned uses follow the pin. |

`v₀` is the application `n@-[a₀](args)` of the version without a date when there is one, `a₀` its name, else `violate(no_version_in_force, [])`. The last true condition wins, so the selection is the version with the greatest `dᵢ` at or before the key. A spec without dated versions has the one version `n@-`, and every use of it is the application `n@-[a](args)`.

The key of a dynamic pin on a use that reads, directly or through other members, an unpinned use anywhere in the program is a cycle through `selectionKey`, even where evaluation would not loop: the ranking has a node per member, not per instance. The front end reports it as a cycle and names its members (section 10).

The arguments of every candidate, and of the version applications of a calculation over time below, follow section 2.

**The domain of `selectionKey`.** The static domain of `selectionKey` in a definition `D` is the set of instants it can have in `D`'s expressions: the union, over every way `D` is reached, of:

- `D`'s own period, when `D` is the root `f₀` (section 9), or a candidate of a dynamic pin: each has, binds, or is read only under, `selectionKey` within that period;
- the domain of the caller within `D`'s own period, when `D` is a candidate of an unpinned selection: it is selected only when the caller's `selectionKey` lies in that period;
- the pin date, when `D` is the version of a literal pin;
- the selection keys within `D`'s period that a requested history can reach, including a range starting partway through the period;
- the domain of the caller, for every other way `D` is instantiated without a binding of `selectionKey`: an application (a source row included), or a request row of a list member of a definition `C`, whose caller is `C`.

The period of a version runs from its date to the next version's date; a definition without dated versions has every instant.

**Selectable versions.** The selectable versions of a use are the versions its key can select: for an unpinned use, the versions whose periods meet the static domain of `selectionKey` in the consumer, `n@-` included when the domain reaches before `d₁`; for a dynamic pin, every version; for a literal pin, its one version. The branch of every version that is not selectable, `v₀` included, keeps its condition and becomes `violate(no_version_in_force, [])`, and the selection has the type `inst(V)` with `V` its selectable versions (`Typed`). A use with no selectable version is a front-end error. So is an unpinned use, or the use of an unpinned instance list, in a consumer whose domain of `selectionKey` holds an instant that no version covers: before `d₁` when there is no `n@-`. A dynamic pin, whose key is data, is still the violation `no_version_in_force`.

**Every selectable version must type.** The expressions of the consumer over a use are typed against every selectable version: every argument of the use (`-> with`), at the member's type in each version; every member read through the use; and every type and unit named through it. A selectable version that does not type is a front-end error that names the versions; the use never gives a violation for it. A dependent depends on exactly what it uses: the members it reads and binds, their types, the units it names, and the units of the data provided for its members. A version that lacks a unit the dependent names is a front-end error. Members it does not read, rules, units it does not name, help text and constraints may change between versions.

**Where versions meet.** A member read through a selection, a projection `e.l` with `e` of type `inst(V)` (`Typed`), has the common type of the types of `l` in the versions of `V`. The same type serves every other meeting point of types from different versions: the values of two uses of one spec at different versions that one construct combines (the branches of a choice, the elements of a list, the ends of a range, the operands of one operator), and a member read through the elements of a calculation over time. The types meet by `Ty.Sub`: a type meets itself, ranges and lists by their elements, `inst(D̄₁)` and `inst(D̄₂)` at `inst(D̄₁ ∪ D̄₂)`. No other two types meet, and a measure type meets only itself, so versions meet where they use one measure. A member whose types in the selectable versions do not meet is a front-end error that names the versions.

**Measures of versioned specs.** Each version declares its own measure types. Measure types that reach a meeting point through one member of one spec in different versions are one measure, whatever each version calls its type, and so are a type and its extensions. So are the factors of compound units: where declarations of one measure in different versions have a compound unit of one name, the measures of its factors, taken in order, are one measure. This is the least equivalence on measure declarations that holds every such link of the program, and each class is one measure of the program (`MeasureDecl`). **Reading:** this is how the front end lowers types to IR measures, not a typing rule: it types each spec with its own declarations as distinct types, and the expressions of a consumer against each selectable version with that version's declarations. Two distinct declarations of one version, neither an extension of the other, therefore never meet, also when the links of the program put them in one class.

The IR rejects a measure whose tables disagree or are not connected (`Program.MeasureOk`). The front end reports it, naming the unit and the declarations:

- two declarations that a meeting point links (in different versions) and that share no unit of one name and one constant size: nothing ties their scales together (`Program.Linked`). Any other unit, with a different constant size or a size from data, may differ between the declarations, as a rate does;
- declarations of one measure with different kinds (`-> trait`) or different dimensions.

**Constraints and help text.** Help text, `minimum`, `maximum`, options and `decimals` are not part of a type: constraints are expressions of other members, so they never affect typing, and help text is not in the IR. They govern accepting data, and data is checked when it is read, against the version in force. A member of a version keeps its own constraints, so data bound to it is checked by the version the key selects. A consumer member whose type is named through a use with several selectable versions takes, before its own constraints, the constraints of that type in every selectable version `vᵢ`, each `(y. c, m)` of `vᵢ` as `(y. choose(true; in_force(vᵢ) ⇒ c), m)`. `in_force(vᵢ)` is the condition that the selection takes the branch of `vᵢ`: `and(ge(key, dᵢ), not(ge(key, dᵢ₊₁)))`, without the first conjunct for `n@-` and without the second for `n@dₖ`. A member of `vᵢ` that `c` reads is read through the use, so it is a read through the selection.

**Rows.** An instance list `data l: n list` is a use of `n` (section 3) with alias `a = l`: unpinned, or pinned as the `uses` that imports `n` is. Every row of one list is an instance of the version that the use's key selects.

- When the use is unpinned and has one selectable version `v`, `l` is one member of type `list(inst([v]))`, lowered as in section 3. A self-list is always this case: it is read only in its own version, whose period holds the domain.
- Otherwise (a pin, or several selectable versions) the front end synthesizes a **row definition** `Row_l` with one member `src : inst(V)` and no result, with `V` the selectable versions, and a member `selectionKey : date`. The fallback of `src` is the lowering of the use itself (the table above): the selection among `vᵢ = n@dᵢ[aᵢ]()`, or for a literal pin its one version applied with the pin date. `l` is one member of type `list(inst([Row_l]))`. `src` has an instance type, so no request gives it (`Ty.Suppliable`): only the row's data is provided.
  - **Reading:** a request row is made by the request, so no argument reaches its `selectionKey`. The front end uses the split of section 3: the request rows are rows of `Row_l⁻`, which holds the open fields and `src`'s data, and `l` is a `map` over them that applies `Row_l` with `selectionKey` bound. For an unpinned use the argument is the declaring definition's own `selectionKey`; for a dynamic pin `-> effective e` it is `⟦e⟧`, and the selection in `Row_l` is keyed on it, every `vᵢ` applied with `selectionKey` equal to it.
  - A source row `j` is `Row_l[sⱼ](src = Sⱼ)`, with `Sⱼ` the use's lowering whose applications `n@dᵢ[tⱼᵢ](…)` bind the row's fields as in section 3, and `sⱼ`, `tⱼᵢ` fresh labels, one per row and one per row and version. For a named-use row configured from `ada`, build `Sⱼ` with that use’s bindings and fresh per-row version labels. Include its selectable versions in `V`.
  - Every read of a row is read through `src`: the front end writes `t.src` for every expression `t` that yields an element of `l` (an element binder of a list operator over `l`, and `first`, `last` or `find` of `l`, through `filter`, `sort` and `top` of `l`), so a field read `y.f` becomes `y.src.f`, with the common type of `f` in `V`.

### Demand-driven temporal history

Required for the initial frontend. A history belongs to a requested calculation, its supplied data and a finite interval. Different rules of one spec can have different histories. The same rule can have different histories for different data.

**Demand.** The expression consuming the history determines which members to evaluate. A calculation that reads only `income_tax` discovers no boundaries from an independent `property_tax` rule in the same spec. If the expression reads both, follow both sets of actual reads. Apply the same rule to nested uses.

**Discovery.** Start at the lower end of the interval. Evaluate the requested calculation and follow the rules it actually consults, recursively. Each consulted version whose selection follows the interval can contribute its next boundary. An unused branch contributes no dates, data requirements or rows. Never enumerate its changes to construct or filter the history.

End the period at the earliest applicable change or the upper end of the interval. At a change, evaluate the calculation again with the new selections and discover demand afresh. A dependency can become active or cease to apply. Simultaneous changes start one period. A fixed pin holds its subtree's selection fixed. A change to a consulted rule that computes a dynamic pin can change the selection.

**Incomplete data.** When a missing input prevents the calculation from determining the next period, propagate the ordinary `present` requirement. Leave the unresolved period undetermined. Never guess a branch, insert a speculative row or treat an unknown remainder as an empty list. Re-evaluate the demand with the supplied data.

**Row identity.** Within expressions, use ordinary list positions. Caller-supplied data must stay attached to the intended period when earlier rows are discovered. A change of position alone must never redirect data to another period. See the [key design](RFC-002-selection-domains.md#history-row-keys).

**List semantics.** Return an ordinary chronological list of independent rows. Each row exposes its clipped half-open `period` and the selected `version` instance. The first period begins at the requested start. Each subsequent period starts where the previous one ends. Omit empty periods. Keep the existing coverage check: a range starting before the first covered root date gives `violate(versions_do_not_cover, [lower(p)])`. A local `now` follows the ordinary binding and data rules.

A calculation of interest over a loan period can consume the history of `annual_rate` directly. In this lowering sketch, `L_p` is that history, `principal` is a number, `annual_rate` is a ratio and `day` is a duration unit.

```
sum(L_p, v. principal * v.version.annual_rate
          * div(sub(upper(v.period), lower(v.period)), unit(self, duration, day)) / 365)
```

[Compiler design](RFC-002-selection-domains.md#demand-driven-history) and [conformance tests](ROADMAP.md#history-conformance-tests) cover discovery and list consumption.

**Version references.** A version may import an earlier version of its own name: they are different definitions, so this is no cycle.

## 8. Front-end static errors

Besides the errors stated in sections 1 to 7, the front end reports:

- **Constant folding.** Every closed expression (no member, binder or `given` inside it) is evaluated with the IR evaluator. A constant violation from a primitive (`1 / (2 - 2)`, a numeric limit) is a front-end error. A constant constraint violation (a literal fallback outside its `minimum`) is a front-end error. These are diagnostics on top of the IR: a constant violation is a valid IR outcome.
- **Declared types.** A member whose type cannot be inferred, for example one read only through its own self-list before its body determines it, needs a declared type.
- Every name it cannot resolve.

## 9. Outside the IR: requests and responses

**Requests.** The request layer reads a request with the program, and turns it into an IR request (`ReqVal`). A request error is one of these, and nothing else:

1. a key that is not in the interface, or that may not be given: it is sealed;
2. the same key twice, names that canonicalize to the same identifier and two names of one cell included;
3. no root version in force at the supplied effective date, or an invalid selection date;
4. a delivered request whose size exceeds Core’s representable or admitted bounds.

A request error is not an outcome: the request asks no question about this program, and nothing is evaluated. A request is valid by the program, its keys and its numbers of rows and elements, never by another value: a value of the wrong shape is the violation `shape` where it is read.

The engine counts each supplied list element and row once per destination in the lowered program. This gives the row budget `N` for Core admission. Hosting services can apply their own quotas before passing data to the engine.

**Fixed offsets.** Apply one rule to effective-from declarations, pins, source literals and request data. Use the written offset, or UTC when omitted. Neither the host timezone nor the offset of `now` changes the interpretation. Omission creates no data requirement. Compare effective starts by instant after normalisation.

**Year shorthand.** In a date position, `2027` means `2027-01-01T00:00:00Z`. A contiguous signed offset can follow the year or the full date directly. Both `2027+02:00` and `2027-01-01+02:00` mean midnight on 1 January at `+02:00`. Preserve bare numbers in numeric expressions. The frontend grammar must distinguish offset suffixes from arithmetic.

**Output.** Return dates with a fixed offset, using `Z` for UTC. The caller can change the displayed offset while preserving the instant. Geographical timezone rules and daylight-saving adjustments belong to the caller.

**Selection and data.** Resolve the root using the caller's `effective` parameter. A CLI or SDK may offer a convenience that uses one instant for selection and for specified open date inputs. Keep both independently configurable and translate convenience inputs to ordinary request keys before intake. Respect explicit values and sealed bindings. Neither selection nor evaluation silently supplies missing dates. See the [general principles](ROADMAP.md#general-principles-of-lemma).

**The interface** is the data of the spec at the root selection date, whether a rule reads it or not: the keys that the instance sites (`Site`) admit, in the names of the caller, but for the rows that a rule makes: these are sealed (section 3). It is what `lemma show` gives for that date. Of a use it has the data of one version, or of several:

| Use | The version |
|---|---|
| The root, an unpinned use | The one in force at the inherited selection key, initially the caller’s effective date |
| A literal pin | Fixed |
| A dynamic pin | Every version it can select |
| A history | Each demanded period has its own row path and selected instance |

Below a pin, unpinned uses inherit the pin’s selection key. The compiler checks all statically reachable interfaces. Only discovery for the requested calculation creates history rows. Instance lists follow the selection rules of section 7.

**Delivery.** In the IR a key belongs to one member of one application, and the applications of one use have distinct names (section 7). One key of the caller, `a.x`, is delivered to `x` of each application representing that same input, including version candidates and compiler copies of a subexpression. History rows have separate paths. An input for one row never fills another row’s open member. A version that the use cannot select under the applicable selection key is not read, and nothing is delivered to it. Each version judges its own: when versions behind one key disagree on its type, the version that reads it judges it, and a version that no rule reads does not matter.

**Values.** A key has one of these states, per member that it is delivered to:

| State | When | The member |
|---|---|---|
| Given | The value has the shape of the member (`Ctx.Intake`), and its constraints hold | The value |
| Wrong shape | The value has not the shape | The violation `shape(T)`, about the member |
| Refused | A constraint is false for the value | The violation `stated(g, ā)` of the constraint, about the member |
| Given, without a value | The value has the shape, and reading it or a constraint is a violation (a size, an order of range ends, a calculation in a constraint) | That violation |
| Not given, with a fallback | The spec gives the data a value, or the list its rows | The fallback |
| Not given, a list without declared rows | | The empty list |
| Not given, otherwise | | The violation `present`: the key is asked for |

A constraint that is `present` makes the member `present` for these keys. A fallback is checked as a given value is, and a constraint that is false for it makes it a violation (section 2).

These values have not the shape (`Ctx.Intake`): a wrong kind; a unit that names a table that no instance has, or a unit of a rank not lower than the member's (`Shape`); a magnitude that is not a number; a number that is not exact (a float), or beyond the limit of exact arithmetic; rows for a member that is not an instance list; a list for an instance list with an item that is no row. A value that has none of the forms of `ReqVal`, such as a float, is delivered as one that has the shape of no type. So is a list with such an item, and nothing is delivered below it.

A supplied amount names its unit in full: the path of an instance, the measure and the unit. A bare unit in a request is full-named by the rule of 6.1: where it has one possible size, the front end writes the name, and otherwise a request that gives it is a request error that asks for the full name.

There is no form for a value that is given as absent. A `null` key, and a `null` field of a row, is not given: it is a `present` violation, has its fallback, or is the empty list. A `null` item of a list is an item without a form: the list is the violation `shape` at its key, for value lists and instance lists alike.

A key below a row that is not given is not used: it is not delivered, and the answer lists it as not used. A row is given when the list that it is in has at least that number of rows.

**Extension.** A request of the caller extends another when what it is delivered as extends it (`Extends`), for the answer that the response is made of: the one for the places of what the response shows (below). So a key of the caller may differ only when every member that it is delivered to, and that this answer has, has no value for it and no fallback. What was shown as a value then stays that value, and the final sources of a violation stay (`Stability`, theorem 7). A key may be `present` for one member while another has its value, or its fallback: two versions with different constraints, for example. Another value there is another question. The response says it of such a key (below).

**The root.** A request names a spec `n`. When `n` has temporal versions, the request layer names as the root `f₀` the version with the greatest `dᵢ` at or before the supplied effective date, or `n@-` before `d₁`. When no version is in force, it is a request error. The root is not lowered to a selection: `f₀` is one IR definition, and the request keys are those of its members. Inside `f₀`, `selectionKey` is therefore within `f₀`'s own period, the domain section 7 assigns to the root; definitions reached otherwise have the domains section 7 gives them.

**Ranges and keys.** A request range whose ends are given in reverse order is accepted; the IR stores it ordered. Whole-list replacement and dotted patches are translated into IR keys:

- When the request gives the list `staff` as rows, `staff.j.field` is the key `[…, staff, j, field]` of request row `j`. A whole list and a dotted key for it may be in one request; where both give one cell it is the same key twice.
- When it gives anything else for `staff`, which is the violation `shape`, nothing is delivered below it, and the key is not used.
- When it does not give `staff`, it is of row `j` of the fallback. For both inline and named source rows use `[…, sⱼ, field]` (section 3), sealed when the row binds the field. With `-> with ada, ada`, the open keys `ada.salary`, `staff.1.salary` and `staff.2.salary` can all occur in one request. The same separation applies to nested keys.
- When there is no row `j`, it is not used.
- For a list whose rows are instances of a row definition (section 7, rows), the row count is given for `staff`, and `staff.j.field` is delivered to the keys `[…, staff, j, staffᵢ, field]` of request row `j`, the members of the versions under their application names `staffᵢ` (section 7), and otherwise to the keys `[…, tⱼᵢ, field]` of source row `j`.

**Names of the caller.** A response shows keys and instance paths in the caller's names. An application `aᵢ` of a use is its alias `a`. A history element retains its list name and current position for display. Use the same stable period identity for its input keys, violation subjects and explanations. For other rows, a source row `sⱼ` or `tⱼᵢ` is its list and its number, `staff.j`, and a row that a rule makes is the rule and its number, `catalog.j`; `src` is left out, and so is the application name under it, as `staff.j.staffᵢ` is `staff.j`. Where several versions are meant and differ, the version is shown beside the name.

**Responses.** A response shows the rules of the evaluated spec: the root members that are surface rules. Aliases of uses, `l#key` and other members that the front end makes are not shown. It shows, recursively, the elements of their list values, and the data and rules of their instance values; these are swept occurrences (`Swept`). For each it shows its value, or the sources of its violation:

- A rational `q` in decimal notation. When `q` has a finite decimal expansion (its reduced denominator is `2^a · 5^b`), every digit is shown, `max(a, b)` places. Otherwise `q` is shown rounded to 28 decimal places, the scale of approximate results (`rounded`). Trailing zeros after the point are dropped, and so is a point with no digits after it; a value shown as `0` has no sign. Display never changes a value.
- An amount of a measure in the named units that are available, each with its full name: the units of the table of the instance that the value comes from (6.3), and, for a derived measure, those of its compound units. A unit whose size is a violation is shown with its sources. A value of a dimension with no named units is a front-end error (6.2). There are no units that the syntax does not name.
- A ratio in every ratio unit in scope, percent first; units of one name from different scopes are shown by their qualified names.
- A date or a time in the form that the front end keeps for it (6.4, section 1).
- A row value with the instance path of the occurrence it was selected from.
- The sources of a violation, each with its subject in the caller's names (the instance path, the row or element, and the surface member it is about) and its requirement with its values: `stated(minimum, [18])` is shown as the goal `minimum` with `18`. A subject inside something the front end made is named by the surface member it is about. The sources are in the order in which they were first read (`SourcesTidy`).
- The `present` sources: the keys the value is waiting for, without a reason. What is wrong at a key that has a value is a final source, and the response shows it as one.

**Lengths.** The front end writes the lengths of the program (`Typed`), each the least that its premises allow, with `N` the limit it gives `plan`.

**Outlets.** The outlets of a response are the rules of the evaluated spec, in their instance frame, and, where the value of an outlet is a list, its elements. What they have in their traces (`ExplainLaw`) is what the response needs. The fields of a row that is shown, and the other units of a measure, are no outlets: showing them neither uses nor asks for data. From the answer for the places of the outlets (`IsAnswer`), whose entries are the places of their traces, a response lists, as keys of the caller, with or without an explanation:

- what to ask the caller: the keys of the `present` sources of the outlets. Each key has one entry, by version where versions differ, and whether another member has used it or its fallback. The entries are in the order in which the traces of the outlets, rules in the order of the spec and elements in the order of their list, first have a site of the key (`Subject`);
- the fallbacks and the empty lists that it used: the data of the interface that is not given, and of which a trace has the place of a `given` that takes its fallback (`Step.givenFallback`);
- the data that was given and not used: the keys for which no trace has the place of a request value at any of the members that they are delivered to, and those below rows that are not given.

So nothing is assumed silently. The last two are in the order of the interface: uses and data as declared, what is below a use or a row after it, and the rows of a list by number.

A response has the explanation of a result only when the request asks for it: it is its trace, as `explain` gives it (`ExplainLaw`), resugared into surface terms. The sources of a violation are part of the answer, and the place where each arose is part of the explanation.

## 10. Errors and their presentation

The IR checker returns every violated premise of its derivation, per expression and per member (`Reports`). The front end attaches source spans, names the members of a cycle from the strongly connected components of the dependency graph, and reports every error of one run, ordered by span.
