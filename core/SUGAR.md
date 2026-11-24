# Lemma surface lowered to the IR

This document gives the lowering of the surface language (`cli/documentation`) into the IR of `CORE.md`, the static errors the front end reports before the IR checks a program, and the layers around the IR: requests, responses and error presentation. The lowering is designed from the IR towards the surface: each construct is stated as the IR terms it denotes. The front end implements it as elaboration into IR terms, then lets the IR checker accept or reject the result (`CORE.md` 11).

Notation: `⟦s⟧` is the IR term a surface construct `s` lowers to. `⊥c(m)` is `veto(computation, m)`. `count(l)` is `sum(l, z. 1, number)`, the count of a list (`CORE.md` 5.2). A surface name that resolves to a parameter, result or binder is written as that name. Every binder a lowering introduces (`z` in `count`, the binders of options, keyed lists, `-> min` and `-> max`, the element binder of a list operation) gets a fresh label, distinct from every other binder, parameter and result of the definition (`CORE.md` 6.1). Every copy of a lowered subterm, in any lowering that uses it more than once, gets fresh binder labels; application names are kept, so the request keys are unchanged. The IR admits no application in the body of a list operator (`CORE.md` 6.1), and no lowering places one there. A surface expression that would (a list expression with `-> with` rows, or a calculation over time, inside a condition, key or element expression of a list operation, or a lookup key) is a front-end error that names the expression: it is written as a rule outside the list operation and read there. A projection `e.l` is written without its definition set `D̄`; the front end sets `D̄` to the definitions of the inferred instance type of `e` (`CORE.md` 5.2).

## 1. Programs

| Construct | Lowering |
|---|---|
| `repo name` | A namespace for definition names. Two definitions of one name in two repositories are two IR definitions. |
| Repository qualifier on `uses` (`accounting invoice`, `@owner/name x`) | Name resolution to an IR definition. Spec names and repository names contain no dots. |
| `spec name` | An IR definition. |
| `spec name 2025-01-01` | A temporal version: one IR definition per version (section 7). |
| Commentary `"""…"""`, `meta key: value` | Annotations of the definition, with no semantics. Duplicate `meta` keys are a front-end error. |
| A date or time written without an offset | An IR literal without an offset: it is placed in the request's offset (`CORE.md` 3.4). A date written with an offset keeps it. There is no zone per spec: an author who means one place writes the offset. |

## 2. Data declarations

A `data` declaration declares a parameter and may declare a named type that other declarations extend. The front end splits it into an IR parameter and, where it introduces one, a measure family.

| Construct | Lowering |
|---|---|
| `data x: 35` | Parameter `x : scalar(number) := 35`, its type from the literal. |
| `data x: number`, `date`, `text`, … | Parameter of that type, without a default. |
| `data x: number -> with 50` | Parameter with default term `50`. |
| `-> suggest v`, `-> help "…"` | Annotations for interviews and documentation. They are not lowered and are not part of the type: the IR has neither. A suggestion is never a default. |
| `-> minimum t` | Predicate `(y. prim(ge, [y, ⟦t⟧], plain), m)`. |
| `-> maximum t` | Predicate `(y. prim(le, [y, ⟦t⟧], plain), m)`. |
| `-> option v`, `-> options v₁, …, vₙ` | One predicate `(y. gt(count(filter([⟦v₁⟧, …, ⟦vₙ⟧], z. eq(y, z))), 0), m)`, with `eq(y, z)` the term `is(y, z)`, and on a range type `and(is(lower(y), lower(z)), is(upper(y), upper(z)))`. `filter` combines vetoes strictly, so an option value that vetoes vetoes the check, where `or` would absorb it on another option's `true`. A later `-> option` adds to the same list. |
| `-> options some_rule` (a rule whose result is a list) | `(y. gt(count(filter(some_rule, z. eq(y, z))), 0), m)`. |
| `-> decimals n` (number only) | `(y. is(round(y, 10⁻ⁿ), y), m)`, with the step the literal `10⁻ⁿ`. On a ratio or a measure it is a front-end error: their precision depends on the unit, and a rule rounds them to a step instead. |
| `-> length n` (text) | `(y. is(text_length(y), n), m)`. |
| `-> lower t`, `-> upper t` on a range | `(y. ge(lower(y), ⟦t⟧), m)`, `(y. le(upper(y), ⟦t⟧), m)`, as `prim(…, plain)` on measures. |
| Span `-> minimum t`, `-> maximum t` on a range | A comparison of the span of `y` (6.4) with `⟦t⟧`. |
| `-> unit eur: 1.00` | A unit of the declared family with a literal scale. |
| `-> unit gbp: rate` (a data or rule of type number) | A dynamic unit declared by the declaring definition, an owner of the family, with the scale term `rate` there. |
| `-> unit eur_per_hour: eur/hour` | A compound unit: gap G1. |
| `-> trait duration`, `-> trait calendar` | The family's kind. A `duration` family's scales are relative to the second, a `calendar` family's to the month. |
| Parent type `data price: money` | The parent's type, with the parent's predicates before the child's. |
| A child that adds units to a parent family | The parent's family (section 7, lineage). The child's unit set is the units it and its parents declare, so a value of the child type is of the parent type by subsumption, which forgets the child's units (`CORE.md` 4.2). A value of the parent type makes only the parent's units available. |
| Parent type from another spec `data country: iso.code` | The type declared by that definition. |
| `data period: date range`, `money range` | `range(scalar(date))`, `range(measure(F, U, o))`. `boolean range` and `text range` are front-end errors: the element has no order. A range takes no unit rows. `measure range` is a range of a fresh family of the spec. |
| `data fares: money list` | `list(measure(F, U, o))`. |

Every predicate's message `m` is a fixed text per construct that names the constraint and its bound as written, for example `minimum 18`. The IR carries it unchanged into `invalid_data(k, m)` or `computation(m)`.

**Unit sets and origins of declared types.** The family of a measure type is the family of its declaration's lineage (section 7), and its unit set `U` is the units its declaration and its parents declare; a type named through a use with several selectable versions has the units of the meet (section 7). The origin of a parameter's type follows from `U`, not from the family. When `U` holds no dynamic unit the origin is `·`, in a dynamic family too: a version or a parent type whose units are all literal has origin `·` even when another declaration of its lineage adds a dynamic unit. When `U` holds a dynamic unit the origin is `one(π)`, with `π` the instance whose definition declares the dynamic units of `U` (`CORE.md` 4.3): `one(self)` when the declaring definition declares them; `one(a)` when the type is named through a `uses` instance `a` (`a.money`, or a bare type that resolves through `a`), and `one(a.b)` through a nested instance. Through a use with several selectable versions, `one(a)` requires every selectable version to declare the dynamic units of the meet; a type named through a use for which no declaring instance exists is a front-end error that names the type and the versions. A result has no fixed origin: the front end infers the origin of every result from its body with the IR's typing rules, in dependency order (`CORE.md` 11). The Application rule types no argument term for a parameter whose type has an origin `one(π)` (`CORE.md` 6.3), so in every application the front end makes (a plain or pinned `uses`, a selection of versions, a global provider, a source row, an element of a calculation over time) an argument for such a parameter must be a literal argument `κ`, sized through the new instance, or a veto term (`-> with x: veto "m"`), which carries no value; any other term there is a front-end error that names the parameter.

## 3. Lists, instance lists and keyed lists

| Construct | Lowering |
|---|---|
| `data staff: employee list` | A parameter of type `list(inst([employee]))`. Without `-> with` rows it has no default term; the request gives a row count, and row `j` has the keys `[…, staff, j, field]` (`CORE.md` 7.8), written `staff.j.field` (section 9). |
| `-> with name: "Ada", salary: 9_000 eur` source rows | The default term `[employee[s₁](name = "Ada"; salary = 9_000 eur), …]` when `salary` has origin `one(π)` in `employee`, and `[employee[s₁](name = "Ada", salary = ⟦9_000 eur⟧), …]` otherwise, with `sⱼ` a fresh label per source row, distinct from every other label: an application name is one label (`CORE.md` 5.3). A literal for a field of a dynamic family with origin `one(π)` in `employee` (`9_000 eur`, or a range of two literals) is a literal argument `κ`, sized through the row's own instance (`CORE.md` 5.3). A row's bound fields are sealed; the others are open under the keys `[…, sⱼ, field]`, written `staff.j.field` (section 9). Request rows replace the default. |
| `-> with ada, grace` (named `uses` instances as rows) | The default term `[ada, grace]`, the results of the two uses (section 4). Each row is that use's instance, with its keys `ada.field`. |
| `-> with rows: catalog.rows` (a list reference) | An argument binding the list parameter to that list term. The slot is sealed. |
| Self-list `data components: part list` inside `spec part` | A row parameter (`CORE.md` 5.5). Without request rows it reads the empty list. `-> with` rows of its own on a self-list are a front-end error that names the parameter: every row would have rows again. A use that binds it: copies, below. |
| A named use as a row, `-> with children: left, right` on `uses mix: node` | An argument `children = [left, right]`. When `children` is a self-list of `node`, `mix` is an application of a copy of `node`, below. |
| `data fares: money list -> with 89 eur, 120 eur` | The default term `[⟦89 eur⟧, ⟦120 eur⟧]`. |
| `rule catalog: row list -> with n: 5` | A result whose body is a list literal of applications. |
| `-> option` rows on an instance list | A front-end error: a list of spec instances takes no options. |
| An instance list whose element spec has versions | A use of the element spec: one parameter whose rows are instances of the element version, or, under a pin or with several selectable versions, instances of a synthesized row definition that holds the use's selection (section 7, rows). |

**Copies.** A row parameter has no argument (`CORE.md` 5.5), and a definition does not apply itself. A use that binds a self-list is an application of a copy of the definition, in which that parameter is an ordinary list parameter. `part⁰` is `part` as section 1 lowers it. A use of `part` that binds its self-lists `l₁, …, lₘ` (`m ≥ 1`) to lists whose elements are instances of the definitions `V` is an application of the definition `part⟨l₁, …, lₘ; V⟩`: the members of `part`, with every `lᵢ` of type `list(inst(V), n)` and every term that reads an element of `lᵢ` carrying `V` (section 7, where versions meet). Equal `l̄` and `V` are one copy. The copy has the fields of `part` and the keys of the use (`mix.is_leaf`), so a copy is not visible in a request or a response.

- A copy is listed after the definitions of `V` and before the spec that applies it. Its results have higher ranks than theirs: a read of a row is a read of a lower definition. So only the rows of `part⁰` are rows of a request, and `children` of an element of `V` is that element's own.
- A term that reads an instance that a use or a list holds carries the definitions that can be there: `[node⁰]`, `[node⁰, node⟨children; [node⁰]⟩]`.
- A list parameter of another spec that receives copies (`-> with rows: mix.children` on `uses c: consumer`) makes `c` an application of a copy of `consumer` in the same way. A list that a request can give has rows of `part⁰` only.
- A copy declares the units that `part` declares: each is a declarer of the family with the scale terms of its own copy. A family of `part` is one family for all copies.
- Wiring that needs a copy of itself (`uses a: node -> with children: b` with `uses b: node -> with children: a`) is a front-end error that names the uses: no finite number of copies serves it.

**Keyed lists.** `-> key k₁, …, kₙ` is the term `entry(y, y.k₁, …, y.kₙ)` on a row `y` (`CORE.md` 7.10), with a key field of a range type last: at most one key field is a range, and a second one is a front-end error that names it. Values of a key are written in `-> key` order; the front end moves the one for the range to the end.

- **Keys contain a value.** A keyed list parameter with a range key field `k` carries the predicate `(y. all(y, a. lt(lower(a.k), upper(a.k))), "the key contains no value")`, before the one for uniqueness: a request row with a key such as `5...5` gives `invalid_data(k, "the key contains no value")`. A literal row with one is a front-end error.
- **Uniqueness of request rows.** A keyed list parameter carries the predicate `(y. unique(y, a. entry(a, a.k₁, …, a.kₙ)), "duplicate key")`. Duplicate request rows give `invalid_data(k, "duplicate key")`; a default with duplicates gives `computation("duplicate key")`.
- **The index.** For a keyed list field `l` of a definition that some `find` reads, the definition has one more result `l#key = index(l, y. entry(y, y.k₁, …, y.kₙ))`, with a label that no other field has. It is not shown in a response. A list that is no field, such as `filter` of one, is made a result of the definition whose field or binder it reads innermost, when it reads only fields of one instance; otherwise it is indexed where it is read.
- **Literal rows** (source rows, `-> with` rows on a keyed list expression): duplicate and overlapping keys are front-end errors. Two rows conflict when every key field conflicts: equal scalars, or half-open ranges with a non-empty intersection. A row whose key is not all literals is not checked statically. Two literal ends are ordered without evaluation when both are measures in literal units (by base magnitude), or both in one dynamic unit sized by one instance (by magnitude, since a positive scale preserves order), or two dates that both carry an offset or both lack one, or two times with equal offsets or both without an offset. When the check must order two ends that cannot be ordered this way, it is a front-end error: the rows may overlap for some scale or offset.
- **Options on keys.** A literal key on a field with options must be one of those options: a front-end error otherwise.
- **Lookup by key** `l -> find v₁, …, vₙ`: `lookup(⟦l#key⟧, ⟦v₁⟧, …, ⟦vₙ⟧)`, with `⟦l#key⟧` the read or the projection of the index where `⟦l⟧` is that of the list. The result is an instance, not a row of the own instance: a recursion over rows (`CORE.md` 5.5) that goes through a `find` by key is written with `find(⟦l⟧, y. K(y))`, with `K(y)` one condition per key field, `is(y.kᵢ, ⟦vᵢ⟧)` or `member(⟦vᵢ⟧, y.kᵢ)`.
- **Lookup by row number** `l -> find n` on a numbered list: `choose(last(top(⟦l⟧, n)); lt(count(⟦l⟧), n) ⇒ ⊥c("no row with that number"); lt(n, 1) ⇒ ⊥c("no row with that number"))`. A fractional `n` vetoes in `top`.

## 4. `uses`

| Construct | Lowering |
|---|---|
| `uses alias: spec`, `uses spec` | A result `alias = spec[alias]()`. Its open parameters have keys `alias.x`. |
| `-> with x: 42` | An argument `x = 42`: a sealed parameter. |
| `-> with x: src`, `-> with x: p.doubled` | An argument that reads a data item or a rule of the caller. When `p` is a use of the same spec and `doubled` reads `x`, directly or through other members, it is a cycle (below). |
| `-> with x: 12 usd`, or a range of two such literals, of a dynamic family, where `x` has origin `one(π)` in `alias`'s spec (`one(self)` when it declares the type, `one(currency)` when it names the family through its own `uses currency`) | A literal argument `κ`, sized through the new instance by the instance `π` evaluates to there (`CORE.md` 5.3). |
| `-> with pricing.tax_rate: x` (a path into a nested instance) | Gap G6. |
| `-> with x: i` with `i` an alias | A front-end error: a spec reference where a value is expected. Only data can be provided: a consumer never injects or replaces another spec's `uses` instance. |
| A single-instance data slot (`data buyer: party`) | Gap G11. |

**Arguments through another instance of the same spec.** The ranking has one node per parameter of a definition, not per instance (`CORE.md` 6.2). So an argument `x: e` of a use of `n` whose `e` reads, directly or through other members, a field of another instance of `n` that reads `x` is a cycle, even where evaluation would not loop: `uses a: tax` with `uses b: tax -> with income: a.net`, where `net` reads `income`. So is an argument of a global provider that reads a field of the outer binding `?global_R_v` that reads the parameter it binds. This is an over-approximation of the IR, as for a dynamic pin (section 7); the front end reports it as a cycle and names its members (section 10).

**Globals.** `uses global x`, declared in a spec of repository `R`, reads one implicit parameter per version `v` of `x` (section 7), `?global_R_v : inst([v])`. A spec without dated versions has the one version `x@-`.

- The root binding of `?global_R_v` is the application `v[n]()` with `n` the segment `global.x` when `R` is the evaluated spec's repository, and `R global.x` otherwise. Every version has the same name `n`, so the open parameters have the keys `global.x.f`, or `R global.x.f`, in every version. There is one root instance per declaring repository, spec name and version.
- A reader `uses global x` is the selection of section 7 with the implicits in place of the applications: `choose(r₀; ge(?effective, d₁) ⇒ ?global_R_{x@d₁}; …; ge(?effective, dₖ) ⇒ ?global_R_{x@dₖ})`, with `r₀` the implicit of `x@-` when it exists and `⊥c("no version in force")` otherwise; without dated versions it is the implicit of `x@-`. Its selectable versions and the meet of a field read through it are those of section 7.
- A provider `uses global x -> with f: e` in spec `S` is one definition provider of `S` per version `v`: `?global_R_v := v[n](f = ⟦e⟧, h = (?global_R_v).h, …)`, where every parameter `h` of `v` the provider does not bind is bound to the field of the outer binding. Every version must type (section 7): a bound parameter `f` that a version lacks, or whose type in a version the provided term does not have, is a front-end error that names those versions. Its arguments follow section 2: a parameter of `v` whose type has an origin `one(π)` must be bound by the provider with a literal argument `κ` or a veto term; passing it through, or binding it to any other term, is a front-end error that names the parameter and the version. A list parameter is bound to the field as any other: its elements are those of the outer instance. For a version with a self-list the provider is an application of a copy of `v` (section 3), whose elements are of the definitions that the outer bindings give them, and `?global_R_v : inst(V)` with `V` the version and those copies. A version that contains an application leaving a parameter open, in a term of `v` other than a default term (the provider binds every parameter of `v`, so its default terms never run) or in a term of a definition such an application makes, transitively; the error names that application. Its open parameters would have keys under the provider, which no request gives (gap G6). `S` and everything below it read the provided instances; an inner provider wins in its subtree; siblings are unaffected. The pass-through arguments are the ranking exception 2 of `CORE.md` 6.2, for each implicit separately: the root binding of `?global_R_v` and every provider binding of it are applications of `v` or of a copy of it, whose parameters that are passed through have the ranks of those of `v`.
- A pinned reader `uses global x -> effective e`, where the errors below admit it, reads the root's import of the version of `x` in force at `e`, the root binding of its implicit: `choose(r₀; ge(⟦e⟧, d₁) ⇒ ?global_R_{x@d₁}; …; ge(⟦e⟧, dₖ) ⇒ ?global_R_{x@dₖ})`, resolved to one implicit statically when `e` is a literal. It binds no `?effective`: there is one instance per version, and its `?effective` is the root's. Only the version depends on `e`.
- Front-end errors: a provider next to another `uses global x` in one spec; a provider with `-> effective`; `uses global x -> effective` below a provider; `-> with` from outside into a global or a provided slot.

## 5. Rules

| Construct | Lowering |
|---|---|
| `rule r: e` | A result `r : T = ⟦e⟧`, with `T` inferred (`CORE.md` 11). |
| `e₀ unless c₁ then e₁ … unless cₙ then eₙ` | `choose(⟦e₀⟧; ⟦c₁⟧ ⇒ ⟦e₁⟧; …; ⟦cₙ⟧ ⇒ ⟦eₙ⟧)`. The last true condition wins. Lemma has no other conditional. |
| `veto "message"` | `veto(user, "message")`. |
| `veto` | `veto(user, "veto")`. |

## 6. Expressions

### 6.1 Literals and units

| Construct | Lowering |
|---|---|
| Number, text, boolean, date and time literals | IR literals. |
| `25%`, `3%%`, `50 basis_point` | `ratio(1/4)`, `ratio(3/1000)`, `ratio(50/10000)`: a ratio unit is its literal factor (`percent` 100, `permille` 1000, a declared `-> unit basis_point: 10000`). Ratio units are literal only. |
| `9_000 eur` | `lit(9000, F, eur, ω)`, with `ω` by unit resolution below. |
| Range literal `lo...hi` | `range(⟦lo⟧, ⟦hi⟧)`. |
| `now` | `?now`. |

**Unit resolution.** The owner `ω` of a literal `n u` and of a fresh result in a target unit `u` follows one rule. A qualified unit (`Type.unit`, `alias.Type.unit`) of a dynamic family names its owner path explicitly; of a static family the qualifier only resolves the name, and step 1 gives `ω = none`. A bare unit of family `F`:

1. `F` static: `ω = none`.
2. Inside a list operation whose element instance reaches an owner instance of `F` through the single path `y.p` (`p` possibly empty): `ω = y.p`. A row's units are always the row's own; the spec's own imported instance is written explicitly there.
3. Otherwise, when the current spec is an owner of `F`, and a declarer of `u` when `u` is dynamic: `ω = self`.
4. Otherwise, when exactly one `uses` instance path `a` of the current spec reaches an owner instance of `F`: `ω = a`. Units are imported only through `uses`, never by instantiating list rows, so outside lists this is unambiguous.
5. Otherwise a literal unit gives `ω = none`, and a dynamic unit is a front-end error. Two or more candidate paths in step 2 or 4 are a front-end error: the unit must be qualified.

A unit that reaches the spec through a use with several selectable versions (bare or qualified, in a literal, `in u`, `as u`, a fresh result or a unit row) is named from the meet of the type that makes it visible (section 7): a unit that one of those versions lacks for that type is a front-end error that names the versions.

### 6.2 Arithmetic and dimensions

The front end computes the dimension of every measure subterm: a family has a dimension, an element of the free abelian group over base dimensions, and a compound unit has the product dimension of its factors. It chooses each family's base so that base magnitudes agree across families of one dimension.

| Construct | Lowering |
|---|---|
| `a + b`, `a - b` on measures of one family `F` | `prim(add, [⟦a⟧, ⟦b⟧], ρ)` (`sub`): `ρ = keep(j)` when every operand's origin is `o` or `·` and operand `j` has origin `o ≠ several`; otherwise `loose(F)`. Measures of different families, or of one family with no shared unit (section 7), are a front-end error. |
| `a + b`, `a - b` on scalars | `add`, `sub`. A number plus or minus a ratio is a front-end error. |
| `x * r`, `r * x`, `x / r` with one measure `x` and `r` a number or a ratio | `keep(j)` at `x`'s position when its origin is not `several`, else `loose(F)`. |
| A product or a quotient with two or more measures, a number or a ratio divided by a measure, or a power of a measure | A chain of such operations is lowered to `prim` terms with `plain` intermediates (base magnitudes). The last step is `fresh(G, ω)` when the chain's dimension is not empty, with `G` the target family: from an explicit `as u` or `in u`, else the single visible family of that dimension, and `ω` by unit resolution for `G`. No target, or two candidates without an explicit unit, is a front-end error. A chain of empty dimension ends `plain`. |
| `x ^ n` on a measure | `n` must be an integer literal, negative allowed: the dimension is multiplied by `n`. Another exponent on a measure is a front-end error. |
| A measure as an exponent | A front-end error of the dimension check, reported with its span: the power has no dimension. The IR does not check dimensions (`CORE.md` 4.5). |
| An intermediate of a dimension with no family | Allowed as an operand of `*`, `/`, `^`, `as` and `in`, and of `+`, `-`, `>`, `<`, `>=`, `<=` and `is` with another intermediate of the same dimension: `prim(op, …, plain)` on their base magnitudes, which agree across a dimension. Mixing dimensions is a front-end error, and so is returning, binding or listing it: a declared type needs a family. |
| `mod`, `abs`, `sqrt`, `sin`, …, `exp`, `^` on scalars | The primitives of `CORE.md` 8.2. On a measure, `abs` takes `keep(1)` or `loose(F)`. |
| `>`, `<`, `>=`, `<=`, `is`, `is not` | `gt`, `lt`, `ge`, `le`, `is`; `is not` is `not(is(…))`. On measures, `plain`, of one family. |
| `and`, `or`, `not` | `and`, `or`, `not`. |
| `x -> round`, `-> floor`, `-> ceil` | `round(⟦x⟧)`; on a measure or a ratio without a step it is a front-end error that suggests a step. |
| `x -> round s` | `prim(round, [⟦x⟧, ⟦s⟧], ρ)`: `ρ = keep(1)` on a measure whose origin is not `several`, `loose(F)` otherwise. The step must be a positive literal of `x`'s kind or family: a front-end error otherwise. |

### 6.3 Conversions

| Construct | Lowering |
|---|---|
| `x as u`, `u` a unit of `x`'s type (its unit set, section 2) | `⟦x⟧`: a value carries no unit (`CORE.md` 3.1), and a response shows every unit, a unit whose scale vetoes with that veto (section 9). The conversion demands no scale, so a vetoing or non-positive scale of `u` does not veto the rule. A dynamic `u` needs `x` of origin `one(π)`; on `·` or `several` it is a front-end error, as `x in u` is in the IR (`CORE.md` 6.3). |
| `x as u` across dimensions (`5 eur as gram`) | A front-end error. There is no relabel: moving a number across families is written out, as in `(x in eur) * 1 kg`. |
| `x as u` across families of one dimension | `prim(mul, [⟦x⟧, 1], fresh(G, ω))` with `G` the family of `u` and `ω` by unit resolution for `G`: for a dynamic `G` it gives a path `ω = π`, so the origin is `one(π)`. |
| `n as eur` with `n` a number | `prim(mul, [⟦n⟧, lit(1, F, eur, ω)], keep(2))`. |
| `x as eur as number`, `x in eur` | `⟦x⟧ in eur`. |
| `n as percent` with `n` a number | `div(to_ratio(⟦n⟧), 100)`; for a ratio unit with factor `f`, `div(to_ratio(⟦n⟧), f)`. |
| `r as number` with `r` a ratio, `r in percent` | `to_number(⟦r⟧)`, `mul(to_number(⟦r⟧), 100)`; for factor `f`, `mul(to_number(⟦r⟧), f)`. |
| `d as time` | `to_time(⟦d⟧)`; the identity on a time. |

### 6.4 Dates, times and ranges

`shift(d, x)` stands for `prim(shift_duration, [d, x], plain)` when `x` is a measure of a `duration` family and `prim(shift_calendar, [d, x], plain)` when it is of a `calendar` family.

| Construct | Lowering |
|---|---|
| `d + x` | `shift(⟦d⟧, ⟦x⟧)`. |
| `d - x` | `shift(⟦d⟧, prim(mul, [-1, ⟦x⟧], ρ))`, with `ρ = keep(2)` when `x`'s origin is not `several` and `ρ = loose(F)` when it is, `F` the family of `x`. |
| `x in r` | `member(⟦x⟧, ⟦r⟧)`. A date tested against a time range is `member(to_time(⟦d⟧), ⟦r⟧)`. |
| `lower r`, `upper r` | `lower(⟦r⟧)`, `upper(⟦r⟧)`. |
| Span `r as u`, `r in u` of a range of measures of `F` | The difference `s = prim(sub, [upper(⟦r⟧), lower(⟦r⟧)], ρ)`, with `ρ = keep(1)` when the range's origin is `·` or `one(π)` and `loose(F)` when it is `several`; then `r as u` is the conversion of `s` to `u` (6.3) and `r in u` is `s in u`. A dynamic `u` on a `several` range is a front-end error. |
| Span `r as u`, `r in u` of a date range, `u` of a `duration` or `calendar` family `G` | The span `s = prim(span_duration, [⟦r⟧], fresh(G, ω))` (`span_calendar` for a calendar family), with `ω` by unit resolution for `G`; then `r as u` is the conversion of `s` to `u` (6.3) and `r in u` is `s in u`. A span in a family of another kind is a front-end error. |
| `x in past`, `x in future` | `lt(⟦x⟧, ?now)`, `gt(⟦x⟧, ?now)`. |
| `x in past N u`, `x in future N u` (inclusive) | `and(ge(⟦x⟧, shift(?now, ⟦-N u⟧)), le(⟦x⟧, ?now))`, respectively `and(ge(⟦x⟧, ?now), le(⟦x⟧, shift(?now, ⟦N u⟧)))`. |
| `past N u`, `future N u` as a range | `range(shift(?now, ⟦-N u⟧), ?now)`, `range(?now, shift(?now, ⟦N u⟧))`. |
| `x in calendar year` (`month`, `week`) | `member(⟦x⟧, calendar_year(?now))` (`calendar_month`, `calendar_week`). |
| `x in past calendar month`, `future` | `member(⟦x⟧, calendar_month(shift(?now, ⟦-1 month⟧)))`, with `1 month` for `future`; a year shifts by 12 months, a week by 7 days. |
| `x not in calendar …` | `not(…)`. |

### 6.5 Vetoes, members and lists

| Construct | Lowering |
|---|---|
| `x is veto`, `x is not veto` | `is_veto(⟦x⟧)`, `not(is_veto(⟦x⟧))`. |
| A reference `age`, `employee.salary` | A parameter, a result, a projection or an element binder, after name resolution. |
| The implicit row value (`fares -> where >= 100 eur`) | The element binder of the list operator. |
| `(e).field` | `⟦e⟧.field`. |
| `text list`, `money list` in expression position | `[]` at that type. |
| `-> sum` | `sum(l, y. e, ζ)`: `ζ = k` for a scalar kind `k`; for a measure body of family `F`, `ζ = own(F, ω)` when the body's origin does not mention `y` and is not `several` (`ω = none` for `·`, `ω = π` for `one(π)`), otherwise `loose(F)`. Without an argument the body is the element itself, here and in the rows below. |
| `-> avg` | `choose(prim(div, [sum(l, y. e, ζ), count(l)], ρ); is(count(l), 0) ⇒ ⊥c("the list is empty"))`, with `ζ` as for `-> sum`, and `ρ = plain` for `ζ = k`, `keep(1)` for `ζ = own(F, ω)` and `loose(F)` for `ζ = loose(F)`. |
| `-> min`, `-> max` | `first(sort(map(l, y. e), z. z, asc))`, respectively with `desc`. The sort is stable, so the first of equal least (greatest) values wins; an empty list gives `"the list is empty"` from `first`, and values without an ordering give `"the values have no ordering"` from `sort`. |
| `-> product` | `product(l, y. e)`. |
| `-> count` | `count(l)`, that is `sum(l, z. 1, number)`. |
| `-> any`, `-> all`, `-> where` | `any`, `all`, `filter`. |
| `-> sort asc`, `-> sort desc`, `-> top n` | `sort(l, y. e, asc)`, `sort(l, y. e, desc)`, `top(l, n)`. |
| `-> first`, `-> last` | `first(l)`, `last(l)`. |
| `-> with rows` on a list expression | `l ++ [rows]`. |
| `-> key a, b` on a list expression | The key lowering of section 3. |

## 7. Temporal versions

A spec name `n` has dated versions `n@d₁ … n@dₖ`, ordered by their effective-from dates `d₁ < … < dₖ`, and at most one version without a date, `n@-`, which starts at the beginning of time. `V(n)` is the set of all versions of `n`: the dated ones, and `n@-` when it exists. Versions are different specs: each version is one IR definition, and nothing ties two versions together except a use that selects among them.

At the root, `?now` and `?effective` are both the request's instant (`CORE.md` 7.2). A pin binds `?effective` for the pinned instance and never changes `?now`; so does an element of a calculation over time. `?now` is never rebound: it is always the request's instant.

**Every use is a selection of versions by a key.** Let `vᵢ = n@dᵢ[a](args)` be the application of version `i` with the use's alias `a` and its arguments. Every candidate has the same name `a`, so their open parameters have the same keys.

| Use | Key | Lowering |
|---|---|---|
| unpinned `uses a: n` | the caller's `?effective` | `choose(v₀; ge(?effective, d₁) ⇒ v₁; …; ge(?effective, dₖ) ⇒ vₖ)`. The caller's `?effective` stays: a dependency computes with the caller's effective instant, the request's instant at the root and the pin date inside an instance made by a pin. |
| dynamic pin `uses a: n -> effective e` | `⟦e⟧` | `choose(v₀; ge(⟦e⟧, d₁) ⇒ v₁; …; ge(⟦e⟧, dₖ) ⇒ vₖ)`, every `vᵢ` applied `with ?effective := ⟦e⟧`. |
| literal pin `uses a: n 2025-06-01` | the pin date | One version, no selection: the version in force at the pin date, chosen statically, applied `with ?effective := 2025-06-01`, so that the pinned dependency's own unpinned uses follow the pin. |

`v₀` is the application `n@-[a](args)` of the version without a date when there is one, else `⊥c("no version in force")`. The last true condition wins, so the selection is the version with the greatest `dᵢ` at or before the key. A spec without dated versions has the one version `n@-`, and every use of it is the application `v₀`.

The ranking has one node per implicit (`CORE.md` 6.2), with edges to the terms of every binding of it. So the key of a dynamic pin on a use that reads, directly or through other members, an unpinned use or an unpinned global reader anywhere in the program is a cycle through `?effective`, even where evaluation would not loop. The front end reports it as a cycle and names its members (section 10).

The arguments of every candidate, and of the version applications of a calculation over time below, follow section 2.

**The domain of `?effective`.** The static domain of `?effective` in a definition `D` is the set of instants `?effective` can have in its terms: the union, over every way `D` is reached, of:

- `D`'s own period, when `D` is the root `f₀` (section 9), or a candidate of a dynamic pin: each has, binds, or is read only under, `?effective` within that period;
- the domain of the caller within `D`'s own period, when `D` is a candidate of an unpinned selection: it is selected only when the caller's `?effective` lies in that period;
- the pin date, when `D` is the version of a literal pin, which applies it `with ?effective` bound to that date;
- the dates `bᵢ` at which a calculation over time applies `D` (`b₀` included), when `D` is one of its versions;
- the domain of the caller, for every other way `D` is instantiated without a binding of `?effective`: an application (a global provider and a source row included), or a request row of a list parameter of a definition `C`, whose caller is `C`;
- every instant, for the root binding of a global implicit `?global_R_D`: it evaluates `D` with the request's instant, while a reader under a pin or inside an element of a calculation over time selects `D` with another key (section 4).

The period of a version runs from its date to the next version's date; a definition without dated versions has every instant.

**Selectable versions.** The selectable versions of a use are the versions its key can select: for an unpinned use, the versions whose periods meet the static domain of `?effective` in the consumer, `n@-` included when the domain reaches before `d₁`; for a dynamic pin, every version; for a literal pin, its one version. In the root instance of a global the domain is every instant, so every version is selectable there. The branch of every version that is not selectable, `v₀` included, keeps its condition and becomes `⊥c("no version in force")`: no instant of the domain reaches it, and the selection has the type `inst(V)` with `V` its selectable versions (`CORE.md` 6.3). A use with no selectable version is a front-end error.

**Every selectable version must type.** The terms of the consumer over a use are typed against every selectable version: every argument of the use (`-> with`), at the parameter's type in each version; every field read through the use; and every type and unit named through it. A selectable version that does not type is a front-end error that names the versions; the use never vetoes for it. A dependent depends on exactly what it uses: the fields it reads and binds, the types of those fields, the units it names (in a literal, `in u`, `as u`, a unit of a declaration), and the units of the data provided for its parameters. A version that lacks a unit the dependent names is a front-end error, as above; a version whose type lacks the unit of provided data makes that data a request error (section 9), since the unit is known only with the request. Fields it does not read, rules, units it does not name, help text and constraints may change between versions.

**Where versions meet.** A field read through a selection, a projection `e.l` with `e` of type `inst(V)` (`CORE.md` 6.3), has the meet of the types of `l` in the versions of `V`. The same meet types every other meeting point of types from different versions: the values of two uses of one spec at different versions that one construct combines (the branches of a choice, the elements of a list, the ends of a range, the operands of one family), and a field read through the elements of a calculation over time. The meet of two types:

- `boolean` and `scalar(k)` meet themselves: booleans, numbers, ratios, texts, dates and times are identified by their kind;
- `range(R₁)` and `range(R₂)`, and `list(T₁)` and `list(T₂)`, meet by their elements;
- `inst(D̄₁)` and `inst(D̄₂)` meet at `inst(D̄₁ ∪ D̄₂)`: their fields meet field by field, when they are read;
- `measure(F, U₁, o₁)` and `measure(F, U₂, o₂)` of one family meet at `measure(F, U₁ ∩ U₂, o)`, with `o` the common origin, `several` when they differ (`CORE.md` 4.2);
- no other two types meet.

The meet is the least common type of `CORE.md` 4.2, so the IR types the meeting point at it. A field whose types in the selectable versions do not meet is a front-end error that names the versions, and so is a meeting point of two measure types of one family that have no common type (`CORE.md` 4.2): an empty unit intersection, or one without a literal unit at origin `·` or `several`. Through a use with several selectable versions a unit is named only from the meet (6.1).

**Families of versioned specs.** Each version declares its own types. Which declarations form one IR family (`CORE.md` 3.3) is decided by place, not by name: the measure types that reach a meeting point through one field of one spec in different versions are of one lineage, whatever each version calls its type, and so are a type and its extensions. A type named through a use (`data price: f.money`) reaches the consumer through the field that declares it. A lineage is the least equivalence on measure type declarations that holds every such link of the program, and each lineage lowers to one family. Measure types that reach a meeting point through unrelated places are not linked by it, even when their units coincide: unless another link puts them in one lineage, they are of different families, and meeting them is the error for measures of different families (6.2). A lineage is how the front end lowers types to IR families, not a typing rule: the front end types each spec with its own declarations as distinct types, and the terms of a consumer against each selectable version with that version's declarations (every selectable version must type, above). Two distinct declarations of one version, neither an extension of the other, therefore never meet, also when the links of the program put them in one lineage: with `price` of type `money` and `cost` of type `points` in one selectable version, `a.price + a.cost` is a front-end error that names that version, whatever the other versions declare. The meet of section 7 applies only at a meeting point of types from different versions.

The units of a family are the units its declarations declare. A measure type makes available the units its declaration and its parents declare in its own version, and a read through a selection the units of the meet. A dynamic unit has as declarers the versions whose declarations size it, each with its own scale term; a value's dynamic scale is evaluated in its owner instance (`CORE.md` 3.3), so values of different instances meet at origin `several`, which blocks a conversion to a dynamic unit. The front end reports, naming the unit and the declarations:

- a unit name with two different literal scales in one lineage;
- a unit name that is a literal unit in one declaration of a lineage and a dynamic unit in another;
- two declarations that a meeting point links (in different versions) and that share no literal unit: nothing ties their bases together, so their scales may measure from different bases;
- declarations of one lineage with different kinds (`-> trait`) or different dimensions (6.2): a family has one kind and one dimension.

A type and its extensions measure from one base: the extension keeps every unit of its parent, with its scale. A link between versions ties two bases together through a shared literal unit, which has one scale in both. So all the scales of a family measure from one base: these are the conditions under which the shared units of a lineage give its base magnitudes one meaning.

**Constraints and help text.** Help text, `minimum`, `maximum`, options and `decimals` are not part of a type: a refinement never affects typing (`CORE.md` 4.4), and help text is not in the IR. They govern accepting data, and data is checked when it is bound, against the version in force. A parameter of a version keeps its own refinement, so data bound to it is checked by the version the key selects. A consumer parameter whose type is named through a use with several selectable versions takes, before its own predicates, the predicates of that type in every selectable version `vᵢ`, each `(y. c, m)` of `vᵢ` as `(y. choose(true; in_force(vᵢ) ⇒ c), m)`. `in_force(vᵢ)` is the condition that the selection takes the branch of `vᵢ`: `and(ge(key, dᵢ), not(ge(key, dᵢ₊₁)))`, without the first conjunct for `n@-` and without the second for `n@dₖ`. A field of `vᵢ` that `c` reads is read through the use, so it is a read through the selection.

**Rows.** An instance list `data l: n list` is a use of `n` (section 3) with alias `a = l`: unpinned, or pinned as the `uses` that imports `n` is. Every row of one list is an instance of the version that the use's key selects.

- When the use is unpinned and has one selectable version `v`, `l` is one parameter of type `list(inst([v]))`, lowered as in section 3. A self-list is always this case: it is read only in its own version, whose period holds the domain.
- Otherwise (a pin, or several selectable versions) the front end synthesizes a **row definition** `Row_l` with one parameter `src : inst(V)`, with `V` the selectable versions, and no result. The default term of `src` is the lowering of the use itself (the table above): the selection among `vᵢ = n@dᵢ[a]()`, or for a literal pin its one version applied `with ?effective` bound to the pin date. `l` is one parameter of type `list(inst([Row_l]))`. `src` has an instance type, so no request gives it (`CORE.md` 7.2): only the row's data is provided.
  - The key of an unpinned use is `Row_l`'s own `?effective`: a request row is made with the bindings of the definition that declares `l` (`CORE.md` 7.8), so it is the caller's.
  - For a dynamic pin `-> effective e` the front end also synthesizes an implicit `?key_l : scalar(date)` with root binding `instant`, and the definition that declares `l` binds it with the provider `with ?key_l := ⟦e⟧` (`CORE.md` 5.4), which reaches its request rows. The selection in `Row_l` is keyed on `?key_l`, and every `vᵢ` is applied `with ?effective := ?key_l`.
  - A source row `j` is `Row_l[sⱼ](src = Sⱼ)`, with `Sⱼ` the use's lowering whose applications `n@dᵢ[tⱼ](…)` bind the row's fields as in section 3, and `sⱼ`, `tⱼ` fresh labels. Its key is evaluated in the declaring definition's frame, which for a dynamic pin is `⟦e⟧`. A named-use row `ada` is `Row_l[sⱼ](src = ada)`, and `V` then also holds the versions `ada` can select.
  - Every read of a row is read through `src`: the front end writes `t.src` for every term `t` that yields an element of `l` (an element binder of a list operator over `l`, and `first`, `last` or `find` of `l`, through `filter`, `sort` and `top` of `l`), so a field read `y.f` becomes `y.src.f`, with the meet of the types of `f` in `V`.

**Coverage.** The boundaries `B(n)` are the dates of the versions of `n` and the dates `dᵢ` of every selection keyed on `?effective`, `choose(…; ge(?effective, dᵢ) ⇒ …)`, that occurs in a term of a version of `n`, or of a definition instantiated from such a definition without a binding of `?effective` (applied from one of its terms, or the element definition of one of its list parameters), transitively. These are the selections of unpinned uses, of unpinned global readers (section 4) and of the row definitions of unpinned instance lists. A pinned or dynamically pinned use binds `?effective`, so no selection below it contributes. The root's import of a version of a global, the root binding of `?global_R_v`, is a root binding, not an application made from `n`, so the selections inside it read the request's instant and do not contribute either. The key of a selection has a static domain when it is a literal pin, or `?effective` with the domain of the consumer. Any instant that no version covers vetoes with `⊥c("no version in force")`, from `v₀`, and so does an uncovered key of a dynamic pin, which is data.

**Calculations over time.** A fold over the versions of `n` within a finite date range `p` lowers to a list `L` of applications of a synthesized definition `E_n`, with parameters `period : range(scalar(date))` and `version : inst(V(n))`. Every version of `n` is selectable for it. Every element binds `version`, and `E_n` is neither a root nor the element definition of a list parameter, so `version` needs no default term (`CORE.md` 6.4). Write `later(a, b)` for `choose(a; lt(a, b) ⇒ b)` and `earlier(a, b)` for `choose(a; lt(b, a) ⇒ b)`, and `n@(b)` for the version of `n` in force at `b`: the one with the greatest `dⱼ ≤ b`, and `n@-` when `b < d₁`.

The **coverage start** of `n` is the beginning of time when `n` has a version without a date, and `d₁` otherwise. Let `b₁ < … < bₘ` be the boundaries of `B(n)` at or after the coverage start. `n@(bᵢ)` exists for every `i`: without `n@-` every `bᵢ` is at or after `d₁`, and with it `n@-` is in force at every `bᵢ < d₁`. Element `i`, for `i = 1 … m`, with `bₘ₊₁` standing for `upper(p)`:

```
loᵢ = later(bᵢ, lower(p)),  hiᵢ = earlier(bᵢ₊₁, upper(p))
Lᵢ  = choose([]; lt(loᵢ, hiᵢ) ⇒ [E_n[a](period = range(loᵢ, hiᵢ),
                                       version = n@(bᵢ)[a](args) with ?effective := bᵢ)])
```

When `n` has a version `v₀` without a date, the period before `b₁` is `v₀`'s, and an initial element covers it, with `b₀` the date `0001-01-01`, the first representable date (`CORE.md` 3.4). Every selection below `v₀` keyed on `?effective` has its dates in `B(n)`, at or after `b₁`, so it selects at `b₀` as at every instant before `b₁`. A version date or selection date at or before `b₀` is a front-end error:

```
lo₀ = lower(p),  hi₀ = earlier(b₁, upper(p))       (hi₀ = upper(p) when m = 0)
L₀  = choose([]; lt(lo₀, hi₀) ⇒ [E_n[a](period = range(lo₀, hi₀),
                                       version = v₀[a](args) with ?effective := b₀)])
```

`L` is `L₀ ++ L₁ ++ … ++ Lₘ`, without `L₀` when every version has a date. Each `Lᵢ` holds an element only for a non-empty period, tested before the range is constructed, so no period is a reversed pair of clipped ends. All elements use the same names, so request keys are the same in every version. When every version has a date, the list is guarded, `L_p = choose(L; lt(lower(p), d₁) ⇒ ⊥c("the versions do not cover the period"))`; when one has none, every instant is covered and `L_p = L`. Interest over a loan period with rates that change between versions of `rates`, with `principal : scalar(number)` a parameter of the reader, `annual_rate : scalar(ratio)` a field of every version of `rates`, and `duration` the program's static family of kind `duration`, in which `day` is a literal unit:

```
sum(L_p, v. principal * v.version.annual_rate
          * (prim(span_duration, [v.period], fresh(duration, none)) in day) / 365, number)
```

Each element contributes its own period and its own version's rate. `?now` stays the request's instant.

A version may import an earlier version of its own name: they are different definitions, so this is no cycle.

## 8. Front-end static errors

Besides the errors stated in sections 1 to 7, the front end reports:

- **Constant folding.** Every closed term (no parameter, result, binder or implicit inside it) is evaluated with the IR evaluator. A constant veto from a primitive (`1 / (2 - 2)`, a numeric limit) is a front-end error. A constant refinement violation (a literal default outside its `minimum`) is a front-end error. These are diagnostics on top of the IR: a constant veto is a valid IR outcome.
- **Declared types.** A result whose type cannot be inferred, for example one read only through its own self-list before its body determines it, needs a declared type.
- Every name it cannot resolve.

## 9. Outside the IR: requests and responses

**Requests.** The request layer validates a request against the program and turns it into an IR request (`CORE.md` 7.2) that satisfies `ReqOK`. It rejects, before evaluation, with request errors that are not IR outcomes:

- duplicate keys, including names that canonicalize to the same identifier;
- a key that reaches a sealed parameter;
- a value that does not fit the shape of every parameter that constrains its key (`CORE.md` 7.2): a wrong kind, a unit outside the unit set of the type (`CORE.md` 7.2), a magnitude that is not a number, a dynamic unit at an origin `·` or `several`, rows for a parameter that is not an instance list. The versions of a spec share their keys (section 7), so a key whose parameters have different shapes in different versions accepts only a value that fits all of them;
- numbers that are not exact (floats).

It gives the request's instant, one date, as a whole: the date the caller gives, or, when the caller gives none, the host's current time with its offset. It never composes one from parts of both. An instant given without an offset is in UTC: a date without a time is that calendar day in UTC, and a time without an offset is of UTC. A date that the request or a spec writes without an offset is placed in the offset of this instant (`CORE.md` 3.4). At the root, `?now` and `?effective` both read this instant (`CORE.md` 7.2); only the change-point query (`CORE.md` 10.4) evaluates the request with other instants. Its sweep covers the swept occurrences of `CORE.md` 10.4, the root results and, recursively, the elements and fields of their list and instance values, which are the values this section shows.

**The root.** A request names a spec `n`. When `n` has temporal versions, the request layer names as the root `f₀` the version in force at the request's instant: the one with the greatest `dᵢ` at or before it, or `n@-` before `d₁`. When no version is in force, it is a request error. The root is not lowered to a selection: `f₀` is one IR definition, and the request keys are those of its parameters. Inside `f₀`, `?effective` is therefore within `f₀`'s own period, the domain section 7 assigns to the root; definitions reached otherwise have the domains section 7 gives them.

**Change points.** The change-point query over a period `[t₀, t₁)` splits it at the dates `dᵢ` of the root's versions that lie inside it. For each piece it names as `f₀` the version in force over the piece, by the rule above, and runs the sweep of `CORE.md` 10.4 over the piece with that `f₀`, so the instant of every `σ[s]` stays within `f₀`'s period. A piece where no version is in force is reported with the request error "no version in force". The segments of the query are the segments of the pieces, in order. A request range whose ends are given in reverse order is accepted; the IR stores it ordered. Whole-list replacement and dotted patches are translated into IR keys: `staff.j.field` is the key `[…, staff, j, field]` of request row `j` when the request gives a row count for `staff`, and otherwise the key `[…, sⱼ, field]` of source row `j` (section 3). For a list whose rows are instances of a row definition (section 7, rows), the row count is given for `staff`, `staff.j.field` is the key `[…, staff, j, staff, field]` of request row `j`, the parameters of the selected version under the application name `staff`, and otherwise the key `[…, tⱼ, field]` of source row `j`; the open and asked keys are shown as `staff.j.field`.

**Responses.** A response shows each value of a root result:

- A rational `q` in decimal notation. When `q` has a finite decimal expansion (its reduced denominator is `2^a · 5^b`), every digit is shown, `max(a, b)` places. Otherwise `q` is shown rounded to 28 decimal places, the scale of approximate results (`CORE.md` 8.3). Trailing zeros after the point are dropped, and so is a point with no digits after it; a value shown as `0` has no sign. Display never changes a value.
- A measure `meas(q, F, w)` in every unit of the unit set of its declared type (the type of its result, field or list element): a literal unit by its literal, a dynamic unit by its scale in `w`. A dynamic unit of a value without an owner is not shown. A unit whose scale vetoes is shown with that veto.
- A ratio in every ratio unit in scope, percent first; units of one name from different scopes are shown by their qualified names.
- A row value with the instance path of the occurrence the demanded set selected it from.
- A vetoed result with its reason and with its asked keys as missing data (`CORE.md` 10.3).

The explanation of a result is its demanded set, resugared into surface terms.

## 10. Errors and their presentation

The IR checker returns every violated premise of its derivation, per term and per member (`CORE.md` 13). The front end attaches source spans, names the members of a cycle from the strongly connected components of the dependency graph, and reports every error of one run, ordered by span.

## 11. Gaps

Surface constructs the lowering cannot express yet:

| Gap | Needed |
|---|---|
| G1 | Compound units: the scale of a compound unit as the product of its factors' scales, possibly of families with different owners. |
| G6 | Arguments for open parameters of nested instances, by path. |
| G11 | A parameter of instance type (a single-instance data slot) and a request form for it. |
| G13 | Named zones with daylight saving time, such as `Europe/Amsterdam`. Fixed offsets work. |
