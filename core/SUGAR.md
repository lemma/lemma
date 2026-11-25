# Lemma surface lowered to the IR

This document gives the lowering of the surface language (`cli/documentation`) into the IR of `CORE.md`, the static errors the front end reports before the IR checks a program, and the layers around the IR: requests, responses and error presentation. The lowering is designed from the IR towards the surface: each construct is stated as the IR terms it denotes. The front end implements it as elaboration into IR terms, then lets the IR checker accept or reject the result (`CORE.md` 11).

Notation: `⟦s⟧` is the IR term a surface construct `s` lowers to. `veto(m)` is the veto term of `CORE.md` 5.2, written without the type it stands for. `count(l)` is `sum(l, z. 1, number)`, the count of a list (`CORE.md` 5.2). A surface name that resolves to a parameter, result or binder is written as that name. Every binder a lowering introduces (`z` in `count`, the binders of options, keyed lists, `-> min` and `-> max`, the element binder of a list operation) gets a fresh label, distinct from every other binder, parameter and result of the definition (`CORE.md` 6.1). A fresh label for an application differs from every other label of the program, those of the root binding terms included (`CORE.md` 5.1). Every copy of a lowered subterm, in any lowering that uses it more than once, gets fresh binder labels and application names of its own (`CORE.md` 5.1); the request layer delivers the caller's key to each copy (section 9). The IR admits no application in the body of a list operator (`CORE.md` 6.1), and no lowering places one there. A surface expression that would (a list expression with `-> with` rows, or a calculation over time, inside a condition, key or element expression of a list operation, or a lookup key) is a front-end error that names the expression: it is written as a rule outside the list operation and read there. A projection `e.l` is written without its definition set `D̄`; the front end sets `D̄` to the definitions of the inferred instance type of `e` (`CORE.md` 5.2).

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
| `-> suggest v`, `-> help "…"` | Annotations for interviews and documentation. They are not lowered and are not part of the type: the IR has neither. A suggestion is never a default: data with a suggestion only is required. |
| `-> minimum t` | Predicate `(y. prim(ge, [y, ⟦t⟧], plain), m)`. |
| `-> maximum t` | Predicate `(y. prim(le, [y, ⟦t⟧], plain), m)`. |
| `-> option v`, `-> options v₁, …, vₙ` | One predicate `(y. any([⟦v₁⟧, …, ⟦vₙ⟧], z. and(not(is_veto(z)), eq(y, z))), m)`, with `eq(y, z)` the term `is(y, z)`, and on a range type `and(is(lower(y), lower(z)), is(upper(y), upper(z)))`. An option that vetoes is not available: it has no value to be equal to. The others are. An option that waits makes the check wait, unless another one is equal. A later `-> option` adds to the same list. |
| `-> options some_rule` (a rule whose result is a list) | `(y. any(some_rule, z. and(not(is_veto(z)), eq(y, z))), m)`. When the rule itself vetoes, so does the check. |
| `-> decimals n` (number only) | `(y. is(round(y, 10⁻ⁿ), y), m)`, with the step the literal `10⁻ⁿ`. On a ratio or a measure it is a front-end error: their precision depends on the unit, and a rule rounds them to a step instead. |
| `-> length n` (text) | `(y. is(text_length(y), n), m)`. |
| `-> lower t`, `-> upper t` on a range | `(y. ge(lower(y), ⟦t⟧), m)`, `(y. le(upper(y), ⟦t⟧), m)`, as `prim(…, plain)` on measures. |
| Span `-> minimum t`, `-> maximum t` on a range | A comparison of the span of `y` (6.4) with `⟦t⟧`. |
| `-> unit eur: 1.00` | A literal unit of the declared family. |
| `-> unit gbp: rate` (a data or rule of type number) | A dynamic unit declared by the declaring definition, an owner of the family, with the scale term `rate` there. |
| `-> unit eur_per_hour: eur/hour`, `-> unit kilonewton: 1000 kilogram * meter / second^2` | A compound unit of the declared family: the coefficient as written, 1 when none, and one factor per unit named, with its exponent, negative after `/`. Each factor's name resolves to a family and a unit as unit names do (6.1). The front end orders families and units so that every factor is listed before its compound. The IR computes its dimension and scale (`CORE.md` 3.3). |
| `-> trait duration`, `-> trait calendar` | The family's kind. A `duration` family's scales are relative to the second, a `calendar` family's to the month. Without a trait a measure that has no compound unit is a base dimension of its own. |
| Parent type `data price: money` | The parent's type, with the parent's predicates before the child's. |
| A child that adds units to a parent family | The parent's family and declaration (section 7, lineage). The child's unit set is the units it and its parents declare, so a value of the child type is of the parent type by subsumption, which forgets the child's units (`CORE.md` 4.2). A value of the parent type makes only the parent's units available. |
| Parent type from another spec `data country: iso.code` | The type declared by that definition. |
| `data period: date range`, `money range` | `range(scalar(date))`, `range(measure(F, U, o))`. `boolean range` and `text range` are front-end errors: the element has no order. A range takes no unit rows. `measure range` is a range of a fresh family of the spec. |
| A value list: `data fares: money list`, `data codes: text list` | `list(E)`, with `E` the element type. Each predicate `(y. c, m)` of the element type, and that of the options of the list, is the predicate `(y. all(y, e. c[e/y]), m)` of the list, with `e` a fresh binder: it is said of every element. So a list with an element that it refuses is refused at its key. `minimum`, `maximum`, `decimals` and `length` on the list itself are a front-end error: they belong on the element type. |

Every predicate's message `m` is a fixed text per construct that names the constraint and its bound as written, for example `minimum 18`. The IR carries it unchanged: into `(k, refused(m))`, which the parameter waits for, when the value is given by the request, and into `veto(m)` when it is an argument or a default (`CORE.md` 7.8).

**Values of data.** All data needs a value, from the caller or from the author. Data that the spec gives a value (`data x: 35`, `-> with 50`, source rows) has a default: a key that is not given takes it, and a request may give another value, which asks another question. A list without declared rows is the empty list when it is not given. Other data that is not given is waited for: it is missing. A value that is invalid never becomes the default. Nothing is given as absent: optionality that rules reason about is data of its own, such as `data has_discount: boolean`.

**A fixed unit.** Every measure type has a unit with a fixed value: a plain number, or a compound of such units. A type whose units all take their scales from data, or are compounds of such units, is rejected by the IR (`CORE.md` 4.3); the front end reports it with its span.

**Compound units.** A measure has compound units only, or none: a plain number or a data reference as the scale of a unit beside compound ones is rejected by the IR, and so is a compound unit whose factors cancel, such as `eur/usd`, which has no dimension (`CORE.md` 6.4); the front end reports both with their span. A compound unit takes each family from one instance. Two factors qualified to different instances of one family, as `a.money.gbp / b.money.eur`, are a front-end error that names the unit and both qualifiers: the IR cannot express them.

**Unit sets and origins of declared types.** The family of a measure type is the family of its declaration's lineage (section 7), and its unit set `U` is the units its declaration and its parents declare; a type named through a use with several selectable versions has the units of the meet (section 7). The origins of a parameter's type follow from `U`, family by family. A dynamic family `G` with no unit in the expansions of `U` (`dyn(U, G)` empty, `CORE.md` 3.3) is absent: a version or a parent type whose units are all literal has no owner, also when another declaration of its lineage adds a dynamic unit. Otherwise the origin for `G` is `one(π)`, with `π` the instance whose definition declares the units of `dyn(U, G)`: `self` when the declaring definition declares them; `a` when the type or the factor is named through a `uses` instance `a` (`a.money`, or a bare name that resolves through `a`), `a.b` through a nested instance. Through a use with several selectable versions, `one(a)` requires every selectable version to declare the dynamic units of the meet; a type for which no declaring instance exists is a front-end error that names the type and the versions. A result has no fixed origins: the front end infers the type of every result from its body with the IR's typing rules, in dependency order (`CORE.md` 11). The Application rule types no argument term for a parameter whose type has an origin `one(π)` (`CORE.md` 6.3), so in every application the front end makes (a plain or pinned `uses`, a selection of versions, a source row, an element of a calculation over time, a copy for a path binding) an argument for such a parameter must be a literal argument `κ`, sized through the new instance, or a veto term (`-> with x: veto "m"`), which carries no value; any other term there is a front-end error that names the parameter.

## 3. Lists, instance lists and keyed lists

| Construct | Lowering |
|---|---|
| `data staff: employee list` | A parameter of type `list(inst([employee]))`. Without `-> with` rows it has no default term, and is the empty list when the request does not give it; the request gives a row count, and row `j` has the keys `[…, staff, j, field]` (`CORE.md` 7.8), written `staff.j.field` (section 9). |
| `-> with name: "Ada", salary: 9_000 eur` source rows | The default term `[employee[s₁](name = "Ada"; salary = 9_000 eur), …]` when `salary` has origin `one(π)` in `employee`, and `[employee[s₁](name = "Ada", salary = ⟦9_000 eur⟧), …]` otherwise, with `sⱼ` a fresh label per source row, distinct from every other label: an application name is one label (`CORE.md` 5.3). A literal for a field of a dynamic family with origin `one(π)` in `employee` (`9_000 eur`, or a range of two literals) is a literal argument `κ`, sized through the row's own instance (`CORE.md` 5.3). A row's bound fields are sealed; the others are open under the keys `[…, sⱼ, field]`, written `staff.j.field` (section 9). Request rows replace the default. |
| `-> with ada, grace` (named `uses` instances as rows) | The default term `[ada, grace]`, the results of the two uses (section 4). Each row is that use's instance, with its keys `ada.field`: `staff.j.field` is another name of that key (section 9). |
| `-> with rows: catalog.rows` (a list reference) | An argument binding the list parameter to that list term. The slot is sealed. |
| Self-list `data components: part list` inside `spec part` | A row parameter (`CORE.md` 5.5). Without request rows it reads the empty list. `-> with` rows of its own on a self-list are a front-end error that names the parameter: every row would have rows again. A use that binds it: copies, below. |
| A named use as a row, `-> with children: left, right` on `uses mix: node` | An argument `children = [left, right]`. When `children` is a self-list of `node`, `mix` is an application of a copy of `node`, below. |
| `data fares: money list -> with 89 eur, 120 eur` | The default term `[⟦89 eur⟧, ⟦120 eur⟧]`. |
| `rule catalog: row list -> with n: 5` | A result whose body is a list literal of applications `row[sⱼ](n = 5)`, with `sⱼ` a fresh label per row. Its rows are sealed, for such a list is a catalog that the caller does not replace: a row that leaves a required parameter open, in its own instance or in one that its terms make, transitively, is a front-end error that names the rule, the row and the parameter. Its other open parameters have their default, or the empty list. The same holds for rows that a rule appends (`staff -> with name: "Ada"`, section 6.5). |
| `-> option` rows on an instance list | A front-end error: a list of spec instances takes no options. |
| An instance list whose element spec has versions | A use of the element spec: one parameter whose rows are instances of the element version, or, under a pin or with several selectable versions, instances of a synthesized row definition that holds the use's selection (section 7, rows). |

**Copies.** A row parameter has no argument (`CORE.md` 5.5), and a definition does not apply itself. A use that binds a self-list is an application of a copy of the definition, in which that parameter is an ordinary list parameter. `part⁰` is `part` as section 1 lowers it. A use of `part` that binds its self-lists `l₁, …, lₘ` (`m ≥ 1`) to lists whose elements are instances of the definitions `V` is an application of the definition `part⟨l₁, …, lₘ; V⟩`: the members of `part`, with every `lᵢ` of type `list(inst(V), n)` and every term that reads an element of `lᵢ` carrying `V` (section 7, where versions meet). Equal `l̄` and `V` are one copy. The copy has the fields of `part` and the keys of the use (`mix.is_leaf`), so a copy is not visible in a request or a response.

- A copy is listed after the definitions of `V` and before the spec that applies it. Its results have higher ranks than theirs: a read of a row is a read of a lower definition. So only the rows of `part⁰` are rows of a request, and `children` of an element of `V` is that element's own.
- A term that reads an instance that a use or a list holds carries the definitions that can be there: `[node⁰]`, `[node⁰, node⟨children; [node⁰]⟩]`.
- A list parameter of another spec that receives copies (`-> with rows: mix.children` on `uses c: consumer`) makes `c` an application of a copy of `consumer` in the same way. A list that a request can give has rows of `part⁰` only.
- A copy declares the units that `part` declares: each is a declarer of the family with the scale terms of its own copy. A family of `part` is one family for all copies.
- Wiring that needs a copy of itself (`uses a: node -> with children: b` with `uses b: node -> with children: a`) is a front-end error that names the uses: no finite number of copies serves it.

**Bindings that hold for rows.** The `-> with` of a `uses` also holds for every row of a list that names its alias, request rows and written rows alike, at every level. For a list `l` of definition `H` whose alias binds the field `f` to `e`:

- The rows are instances of a copy `d⟨f⟩` of the element definition in which `f` is no parameter but a result, `f = ?l.f`. `?l.f` is an implicit of its own for `H`, `l` and `f`, with the declared type of `f` and the root binding `veto("no row holds this")`, which no row reads.
- `H` binds it with the provider `?l.f := ⟦e⟧`, which reaches the rows that `H` makes (`CORE.md` 5.4, 7.8). So `e` is read in `H`, and missing data is asked of `H`, once.
- A result is never given: a request key for `f` of a row is a request error, a written row that sets `f` is a front-end error, and `show` lists it as no field of the rows.
- A spec that binds the rows of its own list (`uses part -> with factor: own` in `spec part`): the row copy has a second implicit `?held`, provided by itself as `?held := ?l.f`, which in a provider reads the binding of the holder above; its result is `f = ?held`, and its own provider `?l.f := ⟦own⟧` serves its rows.
- Front-end errors: a binding of a `-> key` field; a binding that reads, directly or through other members, the rows that it binds (a cycle). A row that a rule appends sets its own fields.
- A field whose type has an origin `one(π)` cannot be held this way (gap, section 11).

**Keyed lists.** `-> key k₁, …, kₙ` is the term `entry(y, y.k₁, …, y.kₙ)` on a row `y` (`CORE.md` 7.10), with a key field of a range type last: at most one key field is a range, and a second one is a front-end error that names it. Values of a key are written in `-> key` order; the front end moves the one for the range to the end.

- **Keys contain a value.** A keyed list parameter with a range key field `k` carries the predicate `(y. all(y, a. lt(lower(a.k), upper(a.k))), "the key contains no value")`, before the one for uniqueness: with a request row with a key such as `5...5` the list waits for its own key, refused with "the key contains no value". A literal row with one is a front-end error.
- **Uniqueness of request rows.** A keyed list parameter carries the predicate `(y. unique(y, a. entry(a, a.k₁, …, a.kₙ)), "duplicate key")`. With a range key field `k` its condition is `choose(true; all(y, b. lt(lower(b.k), upper(b.k))) ⇒ unique(y, a. entry(a, a.k₁, …, a.kₙ)))`: the checks of predicates are strict (`CORE.md` 7.8), so a veto of `entry` for a key without a value would win from the refusal above. With duplicate request rows the list waits for its own key, refused with "duplicate key"; a default with duplicates is `veto("duplicate key")`.
- **The index.** For a keyed list field `l` of a definition that some `find` reads, the definition has one more result `l#key = index(l, y. entry(y, y.k₁, …, y.kₙ))`, with a label that no other field has. It is not shown in a response. A list that is no field, such as `filter` of one, is made a result of the definition whose field or binder it reads innermost, when it reads only fields of one instance; otherwise it is indexed where it is read.
- **Literal rows** (source rows, `-> with` rows on a keyed list expression): duplicate and overlapping keys are front-end errors. Two rows conflict when every key field conflicts: equal scalars, or half-open ranges with a non-empty intersection. A row whose key is not all literals is not checked statically. Two literal ends are ordered without evaluation when both are measures in static units (by base magnitude), or both in one dynamic unit sized by one instance (by magnitude, since a positive scale preserves order), or two dates that both carry an offset or both lack one, or two times that both carry an offset or both lack one. When the check must order two ends that cannot be ordered this way, it is a front-end error: the rows may overlap for some scale or offset.
- **Options on keys.** A literal key on a field with options must be one of those options: a front-end error otherwise.
- **Lookup by key** `l -> find v₁, …, vₙ`: `lookup(⟦l#key⟧, ⟦v₁⟧, …, ⟦vₙ⟧)`, with `⟦l#key⟧` the read or the projection of the index where `⟦l⟧` is that of the list. The result is an instance, not a row of the own instance: a recursion over rows (`CORE.md` 5.5) that goes through a `find` by key is written with `find(⟦l⟧, y. K(y))`, with `K(y)` one condition per key field, `is(y.kᵢ, ⟦vᵢ⟧)` or `member(⟦vᵢ⟧, y.kᵢ)`.
- **Lookup by row number** `l -> find n` on a numbered list: `choose(last(top(⟦l⟧, n)); lt(count(⟦l⟧), n) ⇒ veto("no row with that number"); lt(n, 1) ⇒ veto("no row with that number"))`. A fractional `n` vetoes in `top`.

## 4. `uses`

| Construct | Lowering |
|---|---|
| `uses alias: spec`, `uses spec` | A result `alias = spec[alias]()`. Its open parameters have keys `alias.x`. A use with several versions is a selection, with one application name per version (section 7). |
| `-> with x: 42` | An argument `x = 42`: a sealed parameter. |
| `-> with x: src`, `-> with x: p.doubled` | An argument that reads a data item or a rule of the caller. When `p` is a use of the same spec and `doubled` reads `x`, directly or through other members, it is a cycle (below). |
| `-> with x: 12 usd`, or a range of two such literals, of a dynamic family, where `x` has origin `one(π)` in `alias`'s spec (`one(self)` when it declares the type, `one(currency)` when it names the family through its own `uses currency`) | A literal argument `κ`, sized through the new instance by the instance `π` evaluates to there (`CORE.md` 5.3). |
| `-> with pricing.tax_rate: x` (a path into a nested instance) | An application of a copy of the imported spec that passes the argument on, below. |
| `-> with x: i` with `i` an alias | A front-end error: a spec reference where a value is expected. Only data can be provided: a consumer never injects or replaces another spec's `uses` instance. |

**Path bindings.** `uses p: product -> with pricing.tax_rate: e` binds data of `pricing` as `product` uses it. It is an application of the definition `product⟨pricing.tax_rate⟩`: the members of `product`, one more parameter `x` of a label that no source name has, and in its application of `pricing` the argument `tax_rate = x`. The use applies it with `x = ⟦e⟧`, so `e` is read in the consumer.

- `x` has the declared type of `tax_rate`, without predicates: the predicates of `tax_rate` are checked where `pricing` reads it. The key `p.pricing.tax_rate` is sealed.
- A literal `e` for a field whose type has an origin `one(π)` is written as a literal argument of the inner application, with no parameter `x`; any other term but a veto term is the front-end error of section 2.
- A longer path `a.b.c` makes a copy of each definition along it, and each passes the argument to the next.
- All path bindings of one use make one copy. Uses with the same paths and the same literals share it. The copy has the fields and the application names of the definition, so it is not visible in a request or a response. It is listed after the definitions that it applies and before the spec that applies it, as the copies of section 3 are.
- Every selectable version of every use along the path is copied, or takes the argument, and must type (section 7): a version without the field, or whose field types do not meet in one type for `x`, is a front-end error that names the versions.
- Front-end errors: a path to data that the spec on the way binds itself, which is sealed; a path through a list.

**Arguments through another instance of the same spec.** The ranking has one node per parameter of a definition, not per instance (`CORE.md` 6.2). So where an argument `x: e` of a use of `n` reads, directly or through other members, a field of another instance of `n` that reads `x`, as in `uses a: tax` with `uses b: tax -> with income: a.net` where `net` reads `income`, the front end applies a copy of `n` for the use that is fed: another definition, with the members, fields and application names of `n`, so that no cycle is left. Copies are made along a chain of such uses, one per link, and are listed and declare units as the copies of section 3 do. An argument that reads, directly or through other members, a field of the very instance it binds is a cycle: the front end reports it and names its members (section 10).

**No globals.** Specs share data only through `uses` and `-> with`. `uses global x` is a front-end error.

## 5. Rules

| Construct | Lowering |
|---|---|
| `rule r: e` | A result `r : T = ⟦e⟧`, with `T` inferred (`CORE.md` 11). |
| `e₀ unless c₁ then e₁ … unless cₙ then eₙ` | `choose(⟦e₀⟧; ⟦c₁⟧ ⇒ ⟦e₁⟧; …; ⟦cₙ⟧ ⇒ ⟦eₙ⟧)`. The last true condition wins. Lemma has no other conditional. |
| `veto "message"` | `veto("message")`. |
| `veto` | `veto("veto")`. |

## 6. Expressions

### 6.1 Literals and units

| Construct | Lowering |
|---|---|
| Number, text, boolean, date and time literals | IR literals. |
| `25%`, `3%%`, `50 basis_point` | `ratio(1/4)`, `ratio(3/1000)`, `ratio(50/10000)`: a ratio unit is its literal factor (`percent` 100, `permille` 1000, a declared `-> unit basis_point: 10000`). Ratio units are literal only. |
| `9_000 eur` | `lit(9000, F, eur, ω̄)`, with `ω̄` by unit resolution below. |
| Range literal `lo...hi` | `range(⟦lo⟧, ⟦hi⟧)`. |
| `now` | `?now`. |

**Unit resolution.** A literal `n u` of a family `F` names an owner for every sizing family of `u`, and for `F` when `F` is dynamic and one is found (`ω̄`, `CORE.md` 5.2). A result that goes into a family names owners in the same way, for the families of its target unit that no operand has. The owner of one dynamic family `G` is found so:

1. A qualified unit (`Type.unit`, `alias.Type.unit`) of `G` names its owner path explicitly. So does a qualified factor of `G` in the declaration of a compound unit, as seen from the spec that declares it.
2. Inside a list operation whose element instance reaches an owner instance of `G` through the single path `y.p` (`p` possibly empty): `ω = y.p`. A row's units are always the row's own; the spec's own imported instance is written explicitly there.
3. Otherwise, when the current spec is an owner of `G`, and declares the units of `G` that are needed: `ω = self`.
4. Otherwise, when exactly one `uses` instance path `a` of the current spec reaches an owner instance of `G`: `ω = a`. Units are imported only through `uses`, never by instantiating list rows, so outside lists this is unambiguous.
5. Otherwise no owner is named for `G` when it sizes nothing of the unit, and it is a front-end error when it does. Two or more candidate paths in step 2 or 4 are a front-end error: the unit must be qualified.

**The units of a list's rows.** `l.Type.unit`, with `l` an instance list, names a unit of the rows. For a value of a row (`(lines -> first).amount as lines.money.gbp`) and inside a list operation over `l`, its owner is that row, which the value or the binder carries. A literal in it outside a list operation over `l` names no row, and is a front-end error.

A unit that reaches the spec through a use with several selectable versions (bare or qualified, in a literal, `as u`, a fresh result or a unit row) is named from the meet of the type that makes it visible (section 7): a unit that one of those versions lacks for that type is a front-end error that names the versions.

### 6.2 Arithmetic and dimensions

The IR computes and checks the dimension of every product, quotient and power (`CORE.md` 3.3, 6.3). The front end computes dimensions too, to choose the family that a result goes into and to report an error with its span.

**Carried owners.** `η̂` is the owner descriptor that keeps what the operands carry: for every family that some operand has, `from(j)` when every operand that has it has `one(π)` for one path `π`, `j` the first of them, and `several` otherwise. Where a result goes into a family `G`, `η̂` holds the families that `G` reaches, and `η̂ + ω̄` adds, by unit resolution, the owners of the families of the target unit that no operand has.

| Construct | Lowering |
|---|---|
| `a + b`, `a - b` on measures of one family `F` | `prim(add, [⟦a⟧, ⟦b⟧], meas(F, η̂))` (`sub`). Measures of different families, or of one family with no shared unit (section 7), are a front-end error. |
| `a + b`, `a - b` on scalars | `add`, `sub`. A number plus or minus a ratio is a front-end error. |
| `x * r`, `r * x`, `x / r` with one measure `x` of family `F` and `r` a number or a ratio | `meas(F, η̂)`. |
| A product or a quotient of two or more measures, a number divided by a measure, or a power of a measure | A chain of such operations is lowered to `prim` terms. A step whose dimension is empty ends `plain`, a number. Any other step but the last is an intermediate, `meas(d, η̂)`. The last step is `meas(G, η̂ + ω̄)`, with `G` the target family: from an explicit `as u`, else the single visible family of that dimension. No target, or two candidates without an explicit unit, is a front-end error. |
| A ratio divided by a measure | A front-end error, as it is untyped in the IR (`CORE.md` 6.3). |
| `x ^ n` on a measure | `n` must be an integer literal, negative allowed. Another exponent on a measure is a front-end error. |
| A measure as an exponent | A front-end error. |
| An intermediate of a dimension with no family | Allowed as an operand of `*`, `/`, `^`, `as` and `in`, and of `+`, `-`, `>`, `<`, `>=`, `<=` and `is` with another intermediate of the same dimension; a sum or a difference of two is `meas(d, η̂)`. Mixing dimensions is a front-end error, and so is returning, binding or listing it: a declared type needs a family. A chain whose dimension has a family goes into it before it meets a measure of that family. |
| `mod`, `abs`, `sqrt`, `sin`, …, `exp`, `^` on scalars | The primitives of `CORE.md` 8.2. On a measure of family `F`, `abs` takes `meas(F, η̂)`. |
| `>`, `<`, `>=`, `<=`, `is`, `is not` | `gt`, `lt`, `ge`, `le`, `is`; `is not` is `not(is(…))`. On measures, `plain`, of one family. |
| `and`, `or`, `not` | `and`, `or`, `not`. |
| `x -> round`, `-> floor`, `-> ceil` | `round(⟦x⟧)`; on a measure or a ratio without a step it is a front-end error that suggests a step. |
| `x -> round s` | `prim(round, [⟦x⟧, ⟦s⟧], ρ)`: on a measure of family `F`, `ρ = meas(F, η̂)`. The step must be a positive literal of `x`'s kind or family: a front-end error otherwise. |

### 6.3 Conversions

| Construct | Lowering |
|---|---|
| `x as u`, `u` a bare unit of `x`'s type (its unit set, section 2) that is usable (`CORE.md` 4.1) | `⟦x⟧`: a value carries no unit (`CORE.md` 3.1), and a response shows every unit, a unit whose scale has no value with that veto or what it waits for (section 9). The conversion reads no scale, so a scale of `u` that vetoes, waits or is not positive does not affect the rule. For any other bare unit `u` of `x`'s family, as one that an extension adds, or one for whose sizing family `x` has no owner, the lowering is `prim(mul, [⟦x⟧, 1], meas(F, η̂ + ω̄))` at a unit set that holds `u` (`CORE.md` 6.3). |
| `x as u` across dimensions (`5 eur as gram`) | A front-end error. There is no relabel: moving a number across families is written out, as in `(x as eur as number) * 1 kilogram`. |
| `x as u` across families of one dimension | `prim(mul, [⟦x⟧, 1], meas(G, η̂ + ω̄))` with `G` the family of `u` and `ω̄` by unit resolution. |
| `n as eur` with `n` a number | `prim(mul, [⟦n⟧, lit(1, F, eur, ω̄)], meas(F, η̂))`. |
| `x as eur as number` | `⟦x as eur⟧ in F.eur`. |
| `n as u` with `n` a number and `u` a ratio unit: percent, permille or a declared one | `to_ratio(⟦n⟧)`: the number keeps its value, so `0.25 as percent` is `25%`. |
| `r as u` with `r` a ratio and `u` a ratio unit | `⟦r⟧`: a response shows a ratio in every ratio unit (section 9). |
| `r as number`, `r as u as number` with `r` a ratio | `to_number(⟦r⟧)`: the proportion, so `25% as percent as number` is `0.25`. |
| `d as time` | `to_time(⟦d⟧)`; the identity on a time. |

**A bare unit needs one owner.** In every conversion `as u` to a measure unit with `u` bare, with or without `as number`, `u` is usable on the converted value (`CORE.md` 4.1): every sizing family of `u` has the origin `one(π)`. Otherwise it is a planning error, which the front end reports and which asks for a qualified unit. So `(price + fee) as usd`, where `price` and `fee` take `usd` from two instances, is rejected, also when `usd` is a unit of the type of the sum.

**A qualified unit takes the scale of what it names,** whatever owners the value has: `price as b.money.usd`, with `price` from `a`, is sized by `b`, and so is `(price + fee) as b.money.usd`. Where every sizing family of `u` has on `x` the origin `one(π)`, with `π` the path that the qualifier names, the lowering is that of a usable bare unit. Otherwise `x` is first written anew: `v = prim(mul, [⟦x⟧ in F.s, lit(1, F, s, ω̄)], meas(F, η̂))`, with `s` a static unit of `x`'s unit set, `F` its family, and `ω̄` the owners that the qualifier names for the families that `F` reaches (a conversion into another family names the rest); for an intermediate, `F` is the family of `u` and `s` a static unit of it. The conversion is then that of `v`. The qualifier of a list's rows (`l.Type.unit`, 6.1) names the row that the value is from, so it applies to a value of one row of `l` only.

**A value of a picked row.** `(lines -> first).amount as gbp` takes the row's scale: a value keeps its owner. An instance that is no path (`first`, `last`, `find`, a lookup, a choice) gives the owners of its fields the origin `several` (`CORE.md` 6.3), at which no dynamic unit can be read. So where `l` of `(e).l` has an origin `one(π)` and `e` is no path, the front end makes `⟦e⟧` a result of the definition, with a label that no source name has, and reads `l` through it: the result is a path. Where `e` reads a binder of a list operation, the conversion is made inside: `(e).l as u as number` is `first(map([⟦e⟧], z. z.l in F.u))`, and a conversion `as u` stays inside the same `map`. A value picked from a list of values, as by `lines -> max amount`, has origin `several`, and a conversion of it to a bare dynamic unit is a front-end error.

### 6.4 Dates, times and ranges

`shift(d, x)` stands for `prim(shift_duration, [d, x], plain)` when `x` is a measure of dimension `duration` and `prim(shift_calendar, [d, x], plain)` when it is of dimension `calendar`.

| Construct | Lowering |
|---|---|
| `d + x` | `shift(⟦d⟧, ⟦x⟧)`. |
| `d - x` | `shift(⟦d⟧, prim(mul, [-1, ⟦x⟧], meas(X, η̂)))`, with `X` the family of `x`, or its dimension. |
| `x in r` | `member(⟦x⟧, ⟦r⟧)`. A date tested against a time range is `member(to_time(⟦d⟧), ⟦r⟧)`. |
| `lower r`, `upper r` | `lower(⟦r⟧)`, `upper(⟦r⟧)`. |
| Span `r as u` of a range of measures of `F` | The difference `s = prim(sub, [upper(⟦r⟧), lower(⟦r⟧)], meas(F, η̂))`; then `r as u` is the conversion of `s` to `u` (6.3) and `r as u as number` is the magnitude of `s` in `u` (6.3). A bare `u` that is not usable for the range's origins is a front-end error. |
| Span `r as u` of a date range, `u` of a family `G` of dimension `duration` or `calendar` | The span `s = prim(span_duration, [⟦r⟧], meas(G, ω̄))` (`span_calendar` for `calendar`), with `ω̄` by unit resolution; then `r as u` is the conversion of `s` to `u` (6.3) and `r as u as number` is the magnitude of `s` in `u` (6.3). A span in a family of another dimension is a front-end error. |
| Span of a time range, `r as u` with `u` of a family `G` of dimension `duration` | `s = prim(span_duration, [⟦r⟧], meas(G, ω̄))`, then as above. A calendar unit is a front-end error. |
| Span of a number or a ratio range, `r as number`, `r as u` with `u` a ratio unit | `s = prim(sub, [upper(⟦r⟧), lower(⟦r⟧)])`; `r as number` of a number range is `s`, and of a ratio range as `u` is `s`. A number range `as u` of a duration unit is `s` converted as a number is (6.3). |
| A range where `+`, `-` or a comparison has a number, ratio or measure on the other side: `shift > 7 hour` | The span of the range takes its place: that in the family of the other side for a date or time range (`span_calendar` for a calendar amount), and `sub(upper, lower)` otherwise. |
| `x in past`, `x in future` | `lt(⟦x⟧, ?now)`, `gt(⟦x⟧, ?now)`. |
| `x in past N u`, `x in future N u` (inclusive) | `and(ge(⟦x⟧, shift(?now, ⟦-N u⟧)), le(⟦x⟧, ?now))`, respectively `and(ge(⟦x⟧, ?now), le(⟦x⟧, shift(?now, ⟦N u⟧)))`. |
| `past N u`, `future N u` as a range | `range(shift(?now, ⟦-N u⟧), ?now)`, `range(?now, shift(?now, ⟦N u⟧))`. |
| `x in calendar year` (`month`, `week`) | `member(⟦x⟧, calendar_year(?now))` (`calendar_month`, `calendar_week`). |
| `x in past calendar month`, `future` | `member(⟦x⟧, calendar_month(shift(?now, ⟦-1 month⟧)))`, with `1 month` for `future`; a year shifts by 12 months, a week by 7 days. |
| `x not in calendar …` | `not(…)`. |

### 6.5 Vetoes, members and lists

| Construct | Lowering |
|---|---|
| `x is veto`, `x is not veto` | `is_veto(⟦x⟧)`, `not(is_veto(⟦x⟧))`. Missing and invalid data are not vetoes: where `x` waits, these wait too. No rule sees the message of a veto. |
| A reference `age`, `employee.salary` | A parameter, a result, a projection or an element binder, after name resolution. |
| The implicit row value (`fares -> where >= 100 eur`) | The element binder of the list operator. |
| `(e).field` | `⟦e⟧.field`. |
| `text list`, `money list` in expression position | `[]` at that type. |
| `-> sum` | `sum(l, y. e, ζ)`: `ζ = k` for a scalar kind `k`; for a measure body of family `F`, `ζ = meas(F, η)`, where `η` gives each family of the body's origins the owner `π` when the origin is `one(π)` and `π` does not mention `y`, and `several` otherwise. A body that is an intermediate goes into a family first (6.2). Without an argument the body is the element itself, here and in the rows below. |
| `-> avg` | `choose(prim(div, [sum(l, y. e, ζ), count(l)], ρ); is(count(l), 0) ⇒ veto("the list is empty"))`, with `ζ` as for `-> sum`, and `ρ = plain` for `ζ = k` and `meas(F, η̂)` for a measure. |
| `-> min`, `-> max` | `first(sort(map(l, y. e), z. z, asc))`, respectively with `desc`. The sort is stable, so the first of equal least (greatest) values wins; an empty list gives `"the list is empty"` from `first`. |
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

**Every use is a selection of versions by a key.** Let `vᵢ = n@dᵢ[aᵢ](args)` be the application of version `i` with the arguments of the use. Its name `aᵢ` is the use's alias `a` when the use has one selectable version (below), and the label `a@dᵢ` (`a@-` for `n@-`) otherwise, which no surface name is. So application names are distinct (`CORE.md` 5.1): each version has keys of its own in the IR and judges its own data. The caller's key is `a.x`, and the request layer delivers it to the versions that can be read and have `x` (section 9).

| Use | Key | Lowering |
|---|---|---|
| unpinned `uses a: n` | the caller's `?effective` | `choose(v₀; ge(?effective, d₁) ⇒ v₁; …; ge(?effective, dₖ) ⇒ vₖ)`. The caller's `?effective` stays: a dependency computes with the caller's effective instant, the request's instant at the root and the pin date inside an instance made by a pin. |
| dynamic pin `uses a: n -> effective e` | `⟦e⟧` | `choose(v₀; ge(⟦e⟧, d₁) ⇒ v₁; …; ge(⟦e⟧, dₖ) ⇒ vₖ)`, every `vᵢ` applied `with ?effective := ⟦e⟧`. |
| literal pin `uses a: n 2025-06-01` | the pin date | One version, no selection: the version in force at the pin date, chosen statically, applied `with ?effective := 2025-06-01`, so that the pinned dependency's own unpinned uses follow the pin. |

`v₀` is the application `n@-[a₀](args)` of the version without a date when there is one, `a₀` its name, else `veto("no version in force")`. The last true condition wins, so the selection is the version with the greatest `dᵢ` at or before the key. A spec without dated versions has the one version `n@-`, and every use of it is the application `n@-[a](args)`.

The ranking has one node per implicit (`CORE.md` 6.2), with edges to the terms of every binding of it. So the key of a dynamic pin on a use that reads, directly or through other members, an unpinned use anywhere in the program is a cycle through `?effective`, even where evaluation would not loop. The front end reports it as a cycle and names its members (section 10).

The arguments of every candidate, and of the version applications of a calculation over time below, follow section 2.

**The domain of `?effective`.** The static domain of `?effective` in a definition `D` is the set of instants `?effective` can have in its terms: the union, over every way `D` is reached, of:

- `D`'s own period, when `D` is the root `f₀` (section 9), or a candidate of a dynamic pin: each has, binds, or is read only under, `?effective` within that period;
- the domain of the caller within `D`'s own period, when `D` is a candidate of an unpinned selection: it is selected only when the caller's `?effective` lies in that period;
- the pin date, when `D` is the version of a literal pin, which applies it `with ?effective` bound to that date;
- the dates `bᵢ` at which a calculation over time applies `D` (`b₀` included), when `D` is one of its versions;
- the domain of the caller, for every other way `D` is instantiated without a binding of `?effective`: an application (a source row included), or a request row of a list parameter of a definition `C`, whose caller is `C`.

The period of a version runs from its date to the next version's date; a definition without dated versions has every instant.

**Selectable versions.** The selectable versions of a use are the versions its key can select: for an unpinned use, the versions whose periods meet the static domain of `?effective` in the consumer, `n@-` included when the domain reaches before `d₁`; for a dynamic pin, every version; for a literal pin, its one version. The branch of every version that is not selectable, `v₀` included, keeps its condition and becomes `veto("no version in force")`: no instant of the domain reaches it, and the selection has the type `inst(V)` with `V` its selectable versions (`CORE.md` 6.3). A use with no selectable version is a front-end error. So is an unpinned use or the use of an unpinned instance list in a consumer whose domain of `?effective` holds an instant that no version covers: before `d₁` when there is no `n@-`. A consumer without a date of its own is no exception. So the `veto("no version in force")` of such a selection is never reached; a dynamic pin, whose key is data, still vetoes with it.

**Every selectable version must type.** The terms of the consumer over a use are typed against every selectable version: every argument of the use (`-> with`), at the parameter's type in each version; every field read through the use; and every type and unit named through it. A selectable version that does not type is a front-end error that names the versions; the use never vetoes for it. A dependent depends on exactly what it uses: the fields it reads and binds, the types of those fields, the units it names (in a literal, `as u`, a unit of a declaration), and the units of the data provided for its parameters. A version that lacks a unit the dependent names is a front-end error, as above; provided data in a unit that the type of a version lacks is invalid there: the parameter of that version waits for its key (section 9), since the unit is known only with the request. Fields it does not read, rules, units it does not name, help text and constraints may change between versions.

**Where versions meet.** A field read through a selection, a projection `e.l` with `e` of type `inst(V)` (`CORE.md` 6.3), has the meet of the types of `l` in the versions of `V`. The same meet types every other meeting point of types from different versions: the values of two uses of one spec at different versions that one construct combines (the branches of a choice, the elements of a list, the ends of a range, the operands of one family), and a field read through the elements of a calculation over time. The meet of two types:

- `boolean` and `scalar(k)` meet themselves: booleans, numbers, ratios, texts, dates and times are identified by their kind;
- `range(R₁)` and `range(R₂)`, and `list(T₁)` and `list(T₂)`, meet by their elements;
- `inst(D̄₁)` and `inst(D̄₂)` meet at `inst(D̄₁ ∪ D̄₂)`: their fields meet field by field, when they are read;
- `measure(F, U₁, O₁)` and `measure(F, U₂, O₂)` of one family meet at `measure(F, U₁ ∩ U₂, O)`, with the common origin for each family, `several` where they differ (`CORE.md` 4.2);
- no other two types meet.

The meet is the least common type of `CORE.md` 4.2, so the IR types the meeting point at it. A field whose types in the selectable versions do not meet is a front-end error that names the versions, and so is a meeting point of two measure types of one family that have no common type (`CORE.md` 4.2): a unit intersection without a static unit. Through a use with several selectable versions a unit is named only from the meet (6.1).

**Families of versioned specs.** Each version declares its own types. Which declarations form one IR family (`CORE.md` 3.3) is decided by place, not by name: the measure types that reach a meeting point through one field of one spec in different versions are of one lineage, whatever each version calls its type, and so are a type and its extensions. So are the factors of compound units: where declarations of one lineage in different versions have a compound unit of one name, the measure types of its factors, taken in order, are of one lineage. A type named through a use (`data price: f.money`) reaches the consumer through the field that declares it. A lineage is the least equivalence on measure type declarations that holds every such link of the program, and each lineage lowers to one family. Measure types that reach a meeting point through unrelated places are not linked by it, even when their units coincide: unless another link puts them in one lineage, they are of different families, and meeting them is the error for measures of different families (6.2). A lineage is how the front end lowers types to IR families, not a typing rule: the front end types each spec with its own declarations as distinct types, and the terms of a consumer against each selectable version with that version's declarations (every selectable version must type, above). Two distinct declarations of one version, neither an extension of the other, therefore never meet, also when the links of the program put them in one lineage: with `price` of type `money` and `cost` of type `points` in one selectable version, `a.price + a.cost` is a front-end error that names that version, whatever the other versions declare. The meet of section 7 applies only at a meeting point of types from different versions.

The units of a family are the units its declarations declare. The front end writes the family's declarations (`CORE.md` 5.1): one for every measure type of the lineage that is declared without a parent type, in each version of its definition, listing the units of that type and of every type that extends it, each with what is written there. A measure type makes available the units its declaration and its parents declare in its own version, and a read through a selection the units of the meet. A dynamic unit has as declarers the versions whose declarations size it, each with its own scale term; a value's dynamic scale is evaluated in its owner instance (`CORE.md` 3.3), so values of different instances meet at origin `several`, which blocks a conversion to a dynamic unit.

The IR rejects a family whose declarations disagree or are not connected (`CORE.md` 6.4). The front end reports it, naming the unit and the declarations:

- a unit name with two different scales in one lineage: two literal numbers, or two compounds;
- a unit name that is a literal or compound unit in one declaration of a lineage and a dynamic unit in another;
- two declarations that a meeting point links (in different versions) and that share no static unit: nothing ties their bases together, so their scales may measure from different bases;
- declarations of one lineage with different kinds (`-> trait`) or different dimensions: a family has one kind and one dimension.

A type and its extensions measure from one base: the extension keeps every unit of its parent, with its scale. A link between versions ties two bases together through a shared static unit, which has one scale in both. So all the scales of a family measure from one base: these are the conditions under which the shared units of a lineage give its base magnitudes one meaning.

**Constraints and help text.** Help text, `minimum`, `maximum`, options and `decimals` are not part of a type: a refinement never affects typing (`CORE.md` 4.4), and help text is not in the IR. They govern accepting data, and data is checked when it is bound, against the version in force. A parameter of a version keeps its own refinement, so data bound to it is checked by the version the key selects. A consumer parameter whose type is named through a use with several selectable versions takes, before its own predicates, the predicates of that type in every selectable version `vᵢ`, each `(y. c, m)` of `vᵢ` as `(y. choose(true; in_force(vᵢ) ⇒ c), m)`. `in_force(vᵢ)` is the condition that the selection takes the branch of `vᵢ`: `and(ge(key, dᵢ), not(ge(key, dᵢ₊₁)))`, without the first conjunct for `n@-` and without the second for `n@dₖ`. A field of `vᵢ` that `c` reads is read through the use, so it is a read through the selection.

**Rows.** An instance list `data l: n list` is a use of `n` (section 3) with alias `a = l`: unpinned, or pinned as the `uses` that imports `n` is. Every row of one list is an instance of the version that the use's key selects.

- When the use is unpinned and has one selectable version `v`, `l` is one parameter of type `list(inst([v]))`, lowered as in section 3. A self-list is always this case: it is read only in its own version, whose period holds the domain.
- Otherwise (a pin, or several selectable versions) the front end synthesizes a **row definition** `Row_l` with one parameter `src : inst(V)`, with `V` the selectable versions, and no result. The default term of `src` is the lowering of the use itself (the table above): the selection among `vᵢ = n@dᵢ[aᵢ]()`, or for a literal pin its one version applied `with ?effective` bound to the pin date. `l` is one parameter of type `list(inst([Row_l]))`. `src` has an instance type, so no request gives it (`CORE.md` 7.2): only the row's data is provided.
  - The key of an unpinned use is `Row_l`'s own `?effective`: a request row is made with the bindings of the definition that declares `l` (`CORE.md` 7.8), so it is the caller's.
  - For a dynamic pin `-> effective e` the front end also synthesizes an implicit `?key_l : scalar(date)` with root binding `instant`, and the definition that declares `l` binds it with the provider `with ?key_l := ⟦e⟧` (`CORE.md` 5.4), which reaches its request rows. The selection in `Row_l` is keyed on `?key_l`, and every `vᵢ` is applied `with ?effective := ?key_l`.
  - A source row `j` is `Row_l[sⱼ](src = Sⱼ)`, with `Sⱼ` the use's lowering whose applications `n@dᵢ[tⱼᵢ](…)` bind the row's fields as in section 3, and `sⱼ`, `tⱼᵢ` fresh labels, one per row and one per row and version. Its key is evaluated in the declaring definition's frame, which for a dynamic pin is `⟦e⟧`. A named-use row `ada` is `Row_l[sⱼ](src = ada)`, and `V` then also holds the versions `ada` can select.
  - Every read of a row is read through `src`: the front end writes `t.src` for every term `t` that yields an element of `l` (an element binder of a list operator over `l`, and `first`, `last` or `find` of `l`, through `filter`, `sort` and `top` of `l`), so a field read `y.f` becomes `y.src.f`, with the meet of the types of `f` in `V`.

**Coverage.** The boundaries `B(n)` are the dates of the versions of `n` and the dates `dᵢ` of every selection keyed on `?effective`, `choose(…; ge(?effective, dᵢ) ⇒ …)`, that occurs in a term of a version of `n`, or of a definition instantiated from such a definition without a binding of `?effective` (applied from one of its terms, or the element definition of one of its list parameters), transitively. These are the selections of unpinned uses and of the row definitions of unpinned instance lists. A pinned or dynamically pinned use binds `?effective`, so no selection below it contributes. The key of a selection has a static domain when it is a literal pin, or `?effective` with the domain of the consumer. An unpinned selection has no instant that no version covers, or the front end rejects it (above); an uncovered key of a dynamic pin, which is data, vetoes with `veto("no version in force")`, from `v₀`.

**Calculations over time.** A fold over the versions of `n` within a finite date range `p` lowers to a list `L` of applications of a synthesized definition `E_n`, with parameters `period : range(scalar(date))` and `version : inst(V(n))`. Every version of `n` is selectable for it. Every element binds `version`, and `E_n` is neither a root nor the element definition of a list parameter, so `version` needs no default term (`CORE.md` 6.4). Write `later(a, b)` for `choose(a; lt(a, b) ⇒ b)` and `earlier(a, b)` for `choose(a; lt(b, a) ⇒ b)`, and `n@(b)` for the version of `n` in force at `b`: the one with the greatest `dⱼ ≤ b`, and `n@-` when `b < d₁`.

The **coverage start** of `n` is the beginning of time when `n` has a version without a date, and `d₁` otherwise. Let `b₁ < … < bₘ` be the boundaries of `B(n)` at or after the coverage start. `n@(bᵢ)` exists for every `i`: without `n@-` every `bᵢ` is at or after `d₁`, and with it `n@-` is in force at every `bᵢ < d₁`. Element `i`, for `i = 1 … m`, with `bₘ₊₁` standing for `upper(p)`, and `pᵢ` and `aᵢ` labels of the element:

```
loᵢ = later(bᵢ, lower(p)),  hiᵢ = earlier(bᵢ₊₁, upper(p))
Lᵢ  = choose([]; lt(loᵢ, hiᵢ) ⇒ [E_n[pᵢ](period = range(loᵢ, hiᵢ),
                                       version = n@(bᵢ)[aᵢ](args) with ?effective := bᵢ)])
```

When `n` has a version `v₀` without a date, the period before `b₁` is `v₀`'s, and an initial element covers it, with `b₀` the date `0001-01-01`, the first representable date (`CORE.md` 3.4). Every selection below `v₀` keyed on `?effective` has its dates in `B(n)`, at or after `b₁`, so it selects at `b₀` as at every instant before `b₁`. A version date or selection date at or before `b₀` is a front-end error:

```
lo₀ = lower(p),  hi₀ = earlier(b₁, upper(p))       (hi₀ = upper(p) when m = 0)
L₀  = choose([]; lt(lo₀, hi₀) ⇒ [E_n[p₀](period = range(lo₀, hi₀),
                                       version = v₀[a₀](args) with ?effective := b₀)])
```

`L` is `L₀ ++ L₁ ++ … ++ Lₘ`, without `L₀` when every version has a date. Each `Lᵢ` holds an element only for a non-empty period, tested before the range is constructed, so no period is a reversed pair of clipped ends. Every element has its own application names; the caller's key `a.x` is one, and the request layer delivers it to the version of every element that has `x` (section 9). When every version has a date, the list is guarded, `L_p = choose(L; lt(lower(p), d₁) ⇒ veto("the versions do not cover the period"))`; when one has none, every instant is covered and `L_p = L`. Interest over a loan period with rates that change between versions of `rates`, with `principal : scalar(number)` a parameter of the reader, `annual_rate : scalar(ratio)` a field of every version of `rates`, and `duration` the program's static family of kind `duration`, in which `day` is a literal unit:

```
sum(L_p, v. principal * v.version.annual_rate
          * (prim(span_duration, [v.period], meas(duration, ∅)) in duration.day) / 365, number)
```

Each element contributes its own period and its own version's rate. `?now` stays the request's instant.

A version may import an earlier version of its own name: they are different definitions, so this is no cycle.

## 8. Front-end static errors

Besides the errors stated in sections 1 to 7, the front end reports:

- **Constant folding.** Every closed term (no parameter, result, binder or implicit inside it) is evaluated with the IR evaluator. A constant veto from a primitive (`1 / (2 - 2)`, a numeric limit) is a front-end error. A constant refinement violation (a literal default outside its `minimum`) is a front-end error. These are diagnostics on top of the IR: a constant veto is a valid IR outcome.
- **Declared types.** A result whose type cannot be inferred, for example one read only through its own self-list before its body determines it, needs a declared type.
- Every name it cannot resolve.

## 9. Outside the IR: requests and responses

**Requests.** The request layer reads a request with the program and the instant, and turns it into an IR request (`CORE.md` 7.2) that satisfies `ReqOK`. A request error is one of these, and nothing else:

1. a key that is not in the interface, or that may not be given: it is sealed;
2. the same key twice, names that canonicalize to the same identifier and two names of one cell included;
3. no version of the spec in force at the instant, or an instant that is no date;
4. more rows and elements of lists than the limit, each of the caller's counted once.

A request error is not an outcome: the request asks no question about this program, and nothing is evaluated. A request is valid by the program, the instant, its keys and its numbers of rows and elements, never by another value.

The limit of 4 is the caller's. The limit `N` that `plan` gets (`CORE.md` 6.6) is the caller's limit times the greatest number of parameters that one key of the caller is delivered to, below. So `intake` accepts what the request layer makes of a request without a request error.

**The interface** is the data of the spec at the instant of the request, whether a rule reads it or not: the keys that the instance sites of `CORE.md` 7.2 admit, in the names of the caller, but for the rows that a rule makes: these are sealed (section 3). It is what `lemma show` gives for that date. Of a use it has the data of one version, or of several:

| Use | The version |
|---|---|
| The root, an unpinned use | The one in force at the instant |
| A literal pin | Fixed |
| A dynamic pin, a calculation over time | Every version it can select; data of the others is listed as not used |

Below a pin the key of the pin takes the place of the instant for the unpinned uses there: the date of a literal pin, and for a dynamic pin or an element of a calculation over time every version that can be in force. The versions of an element spec of an instance list are those of its use (section 7, rows).

**Delivery.** In the IR a key belongs to one parameter of one application, and the applications of one use have distinct names (section 7). One key of the caller, `a.x`, is delivered to `x` of each application that it stands for and that has it: each version of the use that the interface has, each element of a calculation over time, and each copy of a lowered subterm. A version that the use cannot select at the instant is not read, and nothing is delivered to it. Each version judges its own: when versions behind one key disagree on its type, the version that reads it judges it, and a version that no rule reads does not matter.

**Values.** A key has one of these states, per parameter that it is delivered to:

| State | When | The parameter |
|---|---|---|
| Given | The value has the shape of the parameter (`CORE.md` 7.2), and its predicates hold | The value |
| Invalid | The value has not the shape, or a predicate is false for it and none vetoes | Waits for this key, with the message |
| Given, without a value | The value has the shape, and reading it or a predicate vetoes (a scale, an order of range ends, a calculation in a predicate) | That veto |
| Not given, with a default | The spec gives the data a value, or the list its rows | The default |
| Not given, a list without declared rows | | The empty list |
| Not given, otherwise | | Waits for this key |

A predicate that waits for other keys makes the parameter wait for these. A default is checked as a given value is, and a predicate that is false for it makes it a veto (section 2).

These values have not the shape, and are invalid at their key: a wrong kind; a unit outside the unit set of the type; a magnitude that is not a number; a unit that is not usable (`CORE.md` 4.1); a number that is not exact (a float), or beyond the limit of exact arithmetic; rows for a parameter that is not an instance list; a list for an instance list with an item that is no row. A value that has none of the forms of `CORE.md` 7.2, such as a float, is delivered as one that has the shape of no type: a magnitude in a unit that no family has. So is a list with such an item, and nothing is delivered below it.

There is no form for a value that is given as absent. A `null` key, and a `null` field of a row, is not given: it is missing, has its default, or is the empty list. A `null` item of a list is an item without a form: the list is invalid at its key, for value lists and instance lists alike.

A key below a row that is not given is not used: it is not delivered, and the answer lists it as not used. A row is given when the list that it is in has at least that number of rows.

The request layer gives the request's instant, one date, as a whole: the date the caller gives, or, when the caller gives none, the host's current time with its offset. It never composes one from parts of both. The instant is part of the question: it is always there and is never missing. An instant given without an offset is in UTC: a date without a time is that calendar day in UTC, and a time without an offset is of UTC. A date that the request or a spec writes without an offset is placed in the offset of this instant (`CORE.md` 3.4). At the root, `?now` and `?effective` both read this instant (`CORE.md` 7.2).

**More data.** A request of the caller has more data than another when what it is delivered as has (`CORE.md` 7.2), for the answer that the response is made of: the one for the places of what the response shows (below). So a key of the caller may differ only when every parameter that it is delivered to, and that this answer has, waits for it. What was shown as a value then stays that value, and what was a veto stays a veto (`CORE.md` 12, theorem 7). A key may be waited for by one parameter while another has its value, or its default: two versions with different constraints, for example. Another value there is another question. The response says it of such a key (below).

**The root.** A request names a spec `n`. When `n` has temporal versions, the request layer names as the root `f₀` the version in force at the request's instant: the one with the greatest `dᵢ` at or before it, or `n@-` before `d₁`. When no version is in force, it is a request error. The root is not lowered to a selection: `f₀` is one IR definition, and the request keys are those of its parameters. Inside `f₀`, `?effective` is therefore within `f₀`'s own period, the domain section 7 assigns to the root; definitions reached otherwise have the domains section 7 gives them.

**Ranges and keys.** A request range whose ends are given in reverse order is accepted; the IR stores it ordered. Whole-list replacement and dotted patches are translated into IR keys:

- When the request gives the list `staff` as rows, `staff.j.field` is the key `[…, staff, j, field]` of request row `j`. A whole list and a dotted key for it may be in one request; where both give one cell it is the same key twice.
- When it gives anything else for `staff`, which is invalid, nothing is delivered below it, and the key is not used.
- When it does not give `staff`, it is of row `j` of the default. For an inline source row it is the key `[…, sⱼ, field]` (section 3), sealed when the row binds the field. For a row that is a named use `ada` it is the key `ada.field`, sealed when that use binds the field; the two names together are the same key twice.
- When there is no row `j`, it is not used.
- For a list whose rows are instances of a row definition (section 7, rows), the row count is given for `staff`, and `staff.j.field` is delivered to the keys `[…, staff, j, staffᵢ, field]` of request row `j`, the parameters of the versions under their application names `staffᵢ` (section 7), and otherwise to the keys `[…, tⱼᵢ, field]` of source row `j`.

**Names of the caller.** A response shows keys and instance paths in the caller's names. An application `aᵢ` of a use or of an element of a calculation over time is its alias `a`; a source row `sⱼ` or `tⱼᵢ` is its list and its number, `staff.j`, and a row that a rule makes is the rule and its number, `catalog.j`; `src` is left out, and so is the application name under it, as `staff.j.staffᵢ` is `staff.j`. Where several versions are meant and differ, the version is shown beside the name.

**Responses.** A response shows the rules of the evaluated spec: the root results that are surface rules. Aliases of uses, `l#key` and other results that the front end makes are not shown. It shows, recursively, the elements of their list values, and the data and rules of their instance values; these are swept occurrences (`CORE.md` 10.4). For each it shows its value, its veto, or what it waits for:

- A rational `q` in decimal notation. When `q` has a finite decimal expansion (its reduced denominator is `2^a · 5^b`), every digit is shown, `max(a, b)` places. Otherwise `q` is shown rounded to 28 decimal places, the scale of approximate results (`CORE.md` 8.3). Trailing zeros after the point are dropped, and so is a point with no digits after it; a value shown as `0` has no sign. Display never changes a value.
- A measure `meas(q, F, W)` in every unit of the unit set of its declared type (the type of its result, field or list element): a static unit by its scale, any other by its scale for `W` (`CORE.md` 7.11). A unit with a sizing family for which the value has no owner is not shown. A unit whose scale has no value is shown with that veto, or with what it waits for.
- A ratio in every ratio unit in scope, percent first; units of one name from different scopes are shown by their qualified names.
- A row value with the instance path of the occurrence it was selected from.
- A veto with its message.
- What waits with the keys it waits for, each with what is wrong there: missing, not of the shape, or refused with the message of a predicate (`CORE.md` 3.2).

**Lengths.** The front end writes the lengths of the program (`CORE.md` 6.3), each the least that its premises allow, with `N` the limit it gives `plan`.

**Outlets.** The outlets of a response are the rules of the evaluated spec, in their instance frame, and, where the value of an outlet is a list, its elements. What they have in their traces (`CORE.md` 10.1) is what the response needs. The fields of a row that is shown, and the other units of a measure, are no outlets: showing them neither uses nor asks for data. From the answer for the places of the outlets (`CORE.md` 7.1), whose entries are the places of their traces, a response lists, as keys of the caller, with or without an explanation:

- what to ask the caller: the keys that the outlets wait for. Each key has one entry, with everything that is wrong there, by version where versions differ, and whether another parameter has used it or its default. The entries are in the order in which the traces of the outlets, rules in the order of the spec and elements in the order of their list, first have a site of the key (`CORE.md` 3.2);
- the defaults and the empty lists that it used: the data of the interface that is not given, and of which a trace has the place of a parameter in case 4 or 5 of `CORE.md` 7.8;
- the data that was given and not used: the keys for which no trace has the place of a request value at any of the parameters that they are delivered to, and those below rows that are not given.

So nothing is assumed silently. The last two are in the order of the interface: uses and data as declared, what is below a use or a row after it, and the rows of a list by number.

A response has the explanation of a result only when the request asks for it: it is its trace (`CORE.md` 10.1), as `explain` gives it (`CORE.md` 7.1), resugared into surface terms. The message of a veto is part of the explanation: with more data it may be another, and the result is still a veto.

## 10. Errors and their presentation

The IR checker returns every violated premise of its derivation, per term and per member (`CORE.md` 13). The front end attaches source spans, names the members of a cycle from the strongly connected components of the dependency graph, and reports every error of one run, ordered by span.

## 11. Gaps

| Gap | Needed |
|---|---|
| Data with a dynamic unit passed by reference (`-> with amount: total`) | The value keeps the rate of the instance it comes from (decided 2026-11-25). The IR types no such argument yet (`CORE.md` 6.3, Application): that rule has to change. |
| A binding for list rows of a field whose type has an origin `one(π)` | A way for a row to be given an owned value from its holder. |
