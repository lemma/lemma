# Lemma core IR

This document defines the core intermediate representation of Lemma: its values, types, terms, static semantics and dynamic semantics. The surface language is defined as sugar over this core (see `SUGAR.md`, phase 3 of `plan-unified-graph-poc.md`). The core is designed from the semantics, not from the surface syntax.

The core is meant to be mechanized in Lean 4 (phase 1b). Every rule below is written so that it can be stated as a definition or an inference rule there.

## 1. Commitments

1. **A spec is a function** from parameters to a record. The record holds the parameter values the instance received and the results it computes.
2. **Only parameters can be provided.** A result is never an argument. This holds by construction: application binds parameters only.
3. **The core is first-order.** Every application names its definition statically. Records and lists of records are first-class values. A definition is never a value.
4. **The core is total.** Every well-typed program terminates. The only recursion is structural recursion over finite input (section 5.6).
5. **Evaluation is deterministic.** The same program and the same request give the same outcome and the same demanded set.
6. **No identity beyond value.** Two applications of the same definition to equal arguments under equal implicit bindings are equal and may share one evaluation.
7. **Two independent time parameters, and no system clock.**
   - `?now` is a global value: the root binds it to the request's effective date, and a provider may override it for a scope (5.4). It never selects a version.
   - `?effective` is the version instant: it selects which temporal version of a definition applies. The root binds it to the request's effective date as well, and each element of a versions list binds it for its own instance (5.7). It never changes `?now`.
8. **Planning is the static semantics, evaluation is the dynamic semantics.** A program that passes the static semantics evaluates to an outcome for every request. Evaluation cannot fail (rules 3 and 6 of `AGENTS.md`).

## 2. Notation

- `ℚ` is the set of exact rationals.
- `x̄` is a finite sequence `x₁ … xₙ`, in order.
- `{ l₁ = e₁, …, lₙ = eₙ }` is a record with distinct labels.
- `[e₁, …, eₙ]` is a list.
- `?g` is an implicit parameter.
- `Γ ⊢ e : T` is the typing judgment. `ρ ⊢ e ⇓ o` is the evaluation judgment (section 7).
- Spans: every term carries a source span `s`. It is omitted from the rules below unless an error refers to it.

## 3. Values and outcomes

### 3.1 Values

```
v ::= true | false
    | num(q)                          q ∈ ℚ
    | ratio(q, u)                     q ∈ ℚ, u a ratio unit label with its literal factor (3.3)
    | meas(q, F, u, w)                q ∈ ℚ in the base unit of family F,
                                      u the unit the value is expressed in,
                                      w the instance whose scales size it, or none (3.3)
    | dimv(q, d)                      q ∈ ℚ, an intermediate of dimension d with no named family (4.2)
    | text(s)
    | date(d)                         a calendar day or an instant, with its offset from UTC (3.4)
    | time(t)                         a time of day, optionally with offset
    | range(v_lo, v_hi)               half-open, stored with v_lo ≤ v_hi (by base magnitude
                                      for measures); each end is a value of its own, so the
                                      ends of a measure range keep their own unit and owner
    | list(ō)                        ordered elements, each an outcome; keyed lists also carry their key fields
    | rec({ l̄ = ō })                 an instance: its parameters and results, each an outcome
```

A record or a list is a value even when some of its fields or elements are not: an instance whose rule vetoes is still an instance. Fields and elements are evaluated by need.

Range construction `lo...hi` compares the ends (base magnitudes for measures) and swaps them when `lo` is greater; a comparison without a value vetoes with `computation`. `lower r` and `upper r` return the stored ends as they were built, in their own units, except that an end of a range of origin `several` is shown as a `several` value is (6.3). `x in r` is half-open: `lower r ≤ x < upper r`. That `v_lo ≤ v_hi` is an invariant of construction and of request reading (7.2), not part of typing.

**Display.** A rational `q` is shown in decimal notation. When `q` has a finite decimal expansion (its reduced denominator is `2^a · 5^b`), every digit is shown, `max(a, b)` places, whatever their number: `2 ^ -100` shows all 100 places, and an integer shows all its digits. Otherwise `q` is shown rounded to 28 decimal places, the scale of approximate results (8.1); an exact half cannot occur, as a half has a finite expansion. Trailing zeros after the point are dropped, and so is a point with no digits after it; a value shown as `0` has no sign. So every place of a correctly rounded result is shown: `exp(2)` is `7.3890560989306502272304274606`, and `1/3` is `0.3333333333333333333333333333`. Display does not change a value: evaluation uses `q` itself.

### 3.2 Outcomes

Every term evaluates to an outcome:

```
o ::= val(v)
    | veto(r)
```

`r` is a veto reason. Its kind is one of:

- `missing(K)`: the outcome reads open parameters that have no value; `K` is their non-empty set of request keys;
- `computation(message)`: an operation had no value (division by zero from data, numeric limit, empty `min`, no matching `find`, a failed refinement on a computed value);
- `invalid_data(key, message)`: a provided value failed its parameter's refinement;
- `user(message)`: an explicit `veto`.

Every veto, including missing data, is caught by `is_veto` (7.7). A rule that catches a veto has handled it.

Whether more data could change an outcome is not part of the outcome. Two analyses give it:

- the **open keys** (10.2): the request keys whose provision may change the outcome, in either direction;
- the **asked keys** (10.3): the open keys whose provision may turn a veto into a value.

A rule reports its asked keys as missing data. A rule whose outcome is a value reports no missing data, even when its value depends on the absence of a key, as in `price * quantity unless price is veto then 0`.

### 3.3 Units, owners and origins

A measure family `F` has a set of unit labels and an owner definition. Each label `u` has a scale: the number of base units in one `u`. A scale is either a literal in `ℚ` (a literal unit) or a term of the owner definition, evaluated per instance (a dynamic unit). A family with a dynamic unit is dynamic; otherwise it is static.

A measure value `meas(q, F, u, w)` carries its owner `w`: the instance of `F`'s owner whose scales size it, or none for a static family. The scale of `u` is its literal, or the outcome of its scale term in `w`. Scales are demanded lazily: only a literal, a conversion or a reported unit column demands one. This is how "a value read from a row keeps that row's factors" holds: the row is the owner.

Which instance sizes a value is static. A measure type records it as the origin (`measure(F, o)`, 4.1, 6.3):

- `·`: `F` is static, and no instance is needed;
- `one(π)`: every value of the term is sized by the instance `π` evaluates to, where `π` is `self` (the instance evaluating the term) or a term of the current scope of an instance type of `F`'s owner;
- `several`: no single instance is known, for example a sum over rows that each carry their own scales.

Combining values of one origin keeps it; combining different origins gives `several`. Converting to a dynamic unit needs one sizing instance, so `as u` or `in u` with a dynamic `u` on a term of origin `several` is a static error (6.3). An accepted program never meets two values that disagree on a scale.

A ratio value carries its display unit together with that unit's literal factor. Ratio units are literal only. `percent` and `permille` are part of every ratio type. All ratio types are one type `ratio` for typing; a declared ratio type's units resolve labels at elaboration.

### 3.4 Dates and zones

A date is either a calendar day (`2025-03-01`) or an instant (`2025-03-01T10:00`). It may be written with an offset from UTC (`2025-03-01T00:00+01:00`, `Z`) or without one.

- **A date with an offset is anchored.** It is the same instant for every request.
- **A date without an offset takes the zone of the request's effective date**, or UTC when the effective date has none. This holds wherever the date comes from: a literal, a version date, a pin or a provided value. `?now` and `?effective` are the effective date in its own zone.

**Dates compare as instants**: a calendar day is the instant its day starts in its zone. Because every date without an offset is placed in the same zone, two of them on the same calendar day compare equal, and the comparison is a total preorder, which `sort`, `min` and `max` rely on (8).

A law whose version date must mean midnight in one place writes the offset: `2025-01-01T00:00+01:00`. Without one, `2025-01-01` means midnight where the request is made. The meaning is in the source, not in where the spec is evaluated.

An offset is fixed. A date that follows daylight saving time needs a named zone and a time-zone database (`SUGAR.md` gap G13).

## 4. Types

### 4.1 Base types

```
B ::= boolean | number | ratio | measure(F, o) | dim(d) | text | date | time
T ::= B
    | range(B)                   B ∈ { number, ratio, measure(F, o), date, time }; for a
                                 range of measures, o is the join of the ends' origins (6.3)
    | list(T)
    | keyed_list(T, k̄)          T a record type, k̄ its key labels
    | record({ l̄ : T̄ })
    | family(n)                  the record type shared by the versions of spec name n (5.7)
```

Function types exist only for definitions (section 5.1). There is no function type among `T`.

### 4.2 Dimensions

A measure family has a dimension, an element of the free abelian group over base dimensions. Compound units (`eur/hour`) have the product dimension of their factors. Arithmetic on measures is typed by dimension:

- `+`, `-`, comparisons and ranges require one family;
- `*` and `/` combine dimensions (a number and a ratio have the empty dimension). The result is a number for the empty dimension, the one named family visible in the definition with that dimension, or otherwise `dim(d)`, an intermediate;
- `^` on a measure requires an integer literal exponent, negative allowed, and multiplies the dimension by it; it is typed as a product;
- `as u` and `in u` require `u`'s family to have the operand's dimension. A different dimension is a static error: there is no relabel. Moving a number across families is written out, as in `(x in eur) * 1 kg`;
- `dim(d)` is allowed only as an operand of `*`, `/`, `^`, `as` and `in`. It cannot be added, compared, returned, bound or listed.

A family's base is the product of its factors' bases, so base magnitudes agree across families of one dimension, and `as` keeps the base magnitude.

Kinds of arithmetic with ratios: a ratio is a proportion applied to something, and the something keeps its kind.

- In a product, the result has the kind of the operand that is not a ratio: `price * 20%` is a measure, `12 * 20%` and `20% * 12` are numbers, `50% * 20%` is a ratio.
- In a quotient, the result has the numerator's kind: `annual_rate / 12` is a ratio, `100 / 50%` a number, `price / 80%` a measure, `20% / 50%` a ratio. A ratio divided by a measure is a static error.
- In a power, the base keeps its kind, and the exponent is a number or a ratio: `2 ^ 50%` is a number (the square root of 2), `rate ^ 2` and `rate ^ 50%` are ratios. A power of a measure needs an integer literal exponent (above), so `price ^ 50%` is a static error.
- A number plus or minus a ratio is a static error: it is ambiguous (`n * (100% + r)` or `n + n * r`).

### 4.3 Refinements

A refinement restricts a base type with predicates: `minimum`, `maximum`, `option`, `decimals`, range `lower` / `upper` and span `minimum` / `maximum`, and key uniqueness for keyed lists. A refinement predicate may contain terms, for example a dynamic unit inside a `minimum`. Refinements are therefore checked by evaluation (section 7.8). Only the base type and the dimension are static.

`refine(φ, T)` is the type `T` restricted by predicate set `φ`. Its static type is `T`.

## 5. Terms

### 5.1 Programs and definitions

```
program ::= def̄
def     ::= def f (p̄) [ ?ḡ ] = body

p ::= x : refine(φ, T)                  a parameter without default
    | x : refine(φ, T) := e             a parameter with a default term

body ::= letrec { l₁ = e₁, …, lₙ = eₙ } with ?provides
```

- `f` is a definition name, unique in the program.
- `?ḡ` is the set of implicit parameters `f` reads, directly or through applications. It is computed by the static semantics (section 6.4), never written.
- A parameter's default term may read other parameters and results of the same definition. A list-typed parameter without a default has the default `[]`, because a list is never missing.
- `letrec` defines the results. A result may read parameters and other results by name. The dependency relation must be well-founded (section 6.2).
- `with ?provides` is a set of provider bindings `?g := e` scoped over the body (section 5.5).

The record an application returns contains every parameter value and every result: `rec({ x̄ = v̄, l̄ = w̄ })`.

### 5.2 Terms

```
e ::= c                                   literal
    | x                                   parameter or result of the enclosing definition
    | e.l                                 projection
    | f(x₁ = e₁, …, xₖ = eₖ)              application, binding some parameters of f
    | ?g                                  implicit read
    | op(ē)                               primitive operation (section 8)
    | e as u                              conversion
    | choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ)     default e₀, branches in source order
    | veto(m)                             user veto
    | is_veto(e)                          veto probe
    | refine(φ, e)                        check a refinement on a value
    | [e₁, …, eₙ]                         list literal
    | e₁ ++ e₂                            list append
    | map(e, y. e')                       per element
    | fold_k(e, y. e')                    k ∈ { sum, avg, product, min, max, count, any, all }
    | filter(e, y. e')
    | sort(e, y. e', asc | desc)          stable
    | top(e, n)  | first(e) | last(e)
    | find(e, ē_k)                        by key, or by row number on a numbered list
    | versions(n)                         the temporal versions of spec name n, as a list (5.7)
    | within(e, e_period)                 a versions list clipped to a period (5.7)
```

`y. e'` binds `y` to one element in `e'`. Inside `e'`, the enclosing scope stays visible. Name resolution between element and enclosing names is resolved before the core, so core terms contain no ambiguous names.

### 5.3 Application

`f(x₁ = e₁, …, xₖ = eₖ)` binds parameters `x₁ … xₖ` of `f`. The parameters it leaves unbound are open: they receive their default, or they are lifted to the request (section 7.2). A bound parameter is sealed: no request key reaches it.

Every application carries a name `n`, the path segment of its instance: the instance's path is the path of the frame that evaluates the application, followed by `n`. The frame of an element of a list operator with binder `y` has the path of its enclosing frame, followed by `y` and the element's 1-based position. The name is part of the term, so two applications with different names are different terms, and their open parameters have different keys.

`rows(x)` turns a list parameter `x` of instance type into its instances: one per request row, with paths `x.1`, `x.2`, …, or the parameter's default when the request has no rows for it.

The arguments are terms of the caller's scope. An argument that reads, directly or indirectly, the instance it constructs is a cycle (6.2).

### 5.4 Implicit parameters

`?g` reads the nearest binding of `g` in the dynamic scope of applications:

- the root binds every implicit parameter of the root definition (section 7.2);
- a definition whose body has `with ?g := e` binds `g` for its own body and for every application made from it, at any depth, including in list elements;
- an application passes the caller's implicit bindings to the callee, after the callee's own `with` bindings are applied.

Because definitions are first-order and named, the set of implicit parameters a definition reads is computed statically.

`?now` is provided like any other implicit parameter: overriding it for a dependency changes what `now` reads there and nothing else. `?effective` is bound only by the root and by the elements of a versions list (5.7); it is not a global a spec can provide.

### 5.5 Globals

A global instance of a definition `x`, owned by repository `R`, is the implicit parameter `?global(R, x)`. Its type is the record type of `x`.

- At the root it is bound to `x()` with every parameter open. Its open parameters are lifted under the keys `global.x.f`, or `R global.x.f` for another repository.
- A provider is `with ?global(R, x) := x(f = e, …)`. The parameters the provider does not bind are bound to the corresponding fields of the outer binding: `x(f = e, …, h = (?global(R, x)).h, …)`, where `?global(R, x)` on the right reads the binding outside the provider.

### 5.6 Recursion

A definition `f` reaches itself only through `rows(x)` of one of its own list parameters `x` whose elements are instances of `f` (5.3): a result of `f` may read the fields of the elements of `rows(x)`, which are instances of `f` one level down the request. This is structural recursion over input data. It terminates because a request has finitely many keys: an element's path is its parent's followed by `x` and a position, and an instance has rows only where the request gives them. Every other cycle among definitions is a static error (6.2).

### 5.7 Versions

A spec name `n` has temporal versions: definitions `n@d₁ … n@dₖ`, ordered by their effective-from dates `d₁ < … < dₖ`. A version without a date (origin) starts at the beginning of time.

**Boundaries.** `B(n)` is the set of effective-from dates of the versions of `n` and of every spec name reachable from them through unpinned uses, transitively. Names reached only through a pinned or a dynamically pinned use do not contribute: their version does not depend on `n`'s version instant. Every boundary is a literal, so `B(n)` is static.

**The list.** `versions(n)` is the list, in date order, of one element per pair of consecutive boundaries `bᵢ < bᵢ₊₁` in `B(n)`, the last one open-ended:

```
{ period = bᵢ ... bᵢ₊₁, version = n@d(bᵢ)(…) with ?effective := bᵢ }
```

- `n@d(bᵢ)` is the version of `n` active at `bᵢ`. Periods before the first version of `n` are not in the list.
- Within a period, the version of `n` and of every unpinned dependency below it stays the same, because the period is split at all their boundaries. Binding `?effective` to the period's start therefore selects the right version everywhere below it.
- If an unpinned dependency has no version active in some period of the list, that is a static error: the coverage check.
- The element instances share the path of the term that produces the list, so their open parameters have the same request keys in every version. Bindings written on the use apply to every element's instance.

**Selection.** A use of `n` is a `find` on the range key `period`, which matches by containment (7.10):

| Use | Core term |
|---|---|
| unpinned `uses n` | `find(versions(n), ?effective).version` |
| pinned `uses n d` | `find(versions(n), d).version` |
| dynamic pin `uses n -> effective e` | `find(versions(n), e).version` |

No match vetoes. When the key's possible values are known statically (a literal pin, or `?effective` within the consumer's own period), a key that can match nothing is a static error instead.

**Periods.** `within(e, p)`, with `e` a versions list and `p` a date range, keeps the elements whose period intersects `p`, each with its period clipped to the intersection, in date order. If the clipped periods do not cover `p` completely, the result is `veto(computation("the versions do not cover the period"))`. A calculation over time never silently leaves a gap out.

**Typing.** An element of `versions(n)` has the type `record({ period : range(date), version : family(n) })`. A field `l` is in `family(n)` if every version of `n` has `l` with one type, and `family(n)` gives it that type. A projection on a field whose type differs between versions, or that some version lacks, is a type error that names those versions. For a selection whose key has a static domain, only the versions in that domain count, so an unpinned import may read a field that changed in a version outside the consumer's period.

## 6. Static semantics

The static semantics is the planning phase. It either accepts a program or returns errors, each with a span. It never evaluates a term that depends on a request.

### 6.1 Scope

Every name resolves to a parameter, a result, an element binder, or a definition. Unresolved names are errors.

### 6.2 The one cycle check

Build the dependency graph whose nodes are, per definition, its parameters and its results, and the implicit parameters. Its edges are the reads inside each member's terms (defaults, predicate bounds, result bodies, providers): a name reads its member, a projection `e.l` reads field `l` of every definition `e` may be an instance of, an argument of an application is read by the parameter it binds, and a binding of an implicit by the implicit. The graph must be acyclic except for two kinds of edges, each well-founded for its own reason:

1. **Recursion over rows** (5.6). A read of a field of an element of `rows(x)`, where `x` is a parameter of the reading definition. The element is an instance one level down the request, so a chain of such reads is as long as the request is deep.
2. **Pass-through of a global** (5.5). In a provider `with ?global(R, x) := x(…, h = e, …)`, the argument `e` may read fields of the outer binding `?global(R, x)` of the same rank as `h` or lower. The outer binding is the provider's binding one level up, so a chain of such reads ends at the root binding. This needs every binding of `?global(R, x)` to be an application of `x`, which 5.5 guarantees.

Separately, the definitions must form an acyclic graph whose edges go from a definition to every definition it applies or whose rows it reads, except the rows of its own parameters (5.6).

A cycle is an error that names the cycle's members. The check is a ranking: a number per member such that every edge goes to a lower rank, and the two kinds above to a rank no higher (`core/lean/LemmaCore/Termination.lean`, `Ranked`).

This is the only cycle check. Reference cycles between data, rule cycles, cycles through rows, scales and keys are all cycles in this graph.

### 6.3 Typing

Typing is the usual judgment over the terms of 5.2, with these specific rules:

- `choose`: every condition is `boolean`. The default and every branch have the same type. For record types, they must be the same definition's record type.
- `is_veto(e)`: `boolean`, for any type of `e`.
- `refine(φ, e)`: the type of `e`; the predicates of `φ` must apply to that base type.
- list operators: the element type determines the type of the per-element term. `fold_sum` requires number, ratio or measure; `fold_product` requires number or ratio; `fold_min` and `fold_max` require an ordered type, and so does the key of `sort`: number, ratio, measure, date or time, the types comparison is defined on (8). A key of any other type (boolean, text, a range, a list, a record) is a static error; `find` on a keyed list takes one term per key field, with the key's type, or a containing value for a range key.
- `as u`: section 4.2.
- record projection `e.l` requires `l` in the record type.

**Origins of measure terms** (3.3). `D` is the current definition.

- A literal `n u` with owner term `t`: `one(t)`. Without an owner: `·` for a static family, `one(self)` when `D` owns the family, and otherwise a static error. A literal that is a direct argument of an application of the family's owner is sized by the instance it binds: its origin is the parameter's.
- A parameter of a static family: `·`. Of a family `D` owns: `one(self)`. Of a dynamic family owned by another definition: the declaration names the origin, the `uses` instance its type was named through.
- A result: its body's origin. An element binder: its list's element origin.
- A projection `e.l` lifts the field's origin into the caller: `self` becomes `e`, a field `x` of the callee becomes `e.x`, and an origin that reads an implicit parameter becomes `several`.
- `+`, `-`, `choose`, list literals and `append`: the join of the operands' origins (equal origins keep it, different ones give `several`). Scaling by a number or a ratio, `abs` and rounding keep the operand's origin.
- Ranges of measures: construction `lo...hi` has the join of its ends' origins, and its type is `range(measure(F, o))` with that join `o`. `lower r`, `upper r` and the span `r as u` (`r in u`) have the range's origin. `x in r` is a boolean and has no origin. An end of a range of origin `several`, like a choice between values of different origins, `min` and `max`, has no owner and is shown in a literal unit (7.10).
- A product or power into a named family `G`, a span of a date range, and an empty sum: the scope origin of `G` in `D` (`one(self)` when `D` owns `G`, `one(x)` for the one `uses` instance `x` that owns it, `·` for a static family, otherwise `several`).
- A list operator whose body's origin mentions its binder gives `several` outside it. `filter`, `sort`, `top`, `first`, `last` and `find` keep the element origin.
- Origins are equal when they are the same term.

Static checks: `as u` or `in u` with a dynamic `u` on origin `several`; an argument or a default of a dynamic-family parameter whose origin differs from the parameter's (a literal in the binding is sized by the bound instance, so it always fits, and so is a range of two literals; a range with any other end is an argument like any other and must have the parameter's origin); a term of origin `several` in a family that has no literal unit.

### 6.4 Implicit parameter sets

`?ḡ(f)` is the least set containing:

- every `?g` read in `f`'s scope (results, defaults, refinements) and every implicit of a definition applied there, minus the implicits that `f` provides;
- every `?g` read by `f`'s provider bindings and every implicit of a definition applied there. A provider binding is evaluated in the outer scope (5.4), so it needs the outer binding even of the implicit it provides, as a provider that passes its unbound fields through from outside does.

It is computed by a fixed point over the definition graph, which is acyclic apart from structural self-application.

### 6.5 Static checks that are not typing

- **Constant folding.** A term with no parameter, result or implicit inside it is evaluated statically. A constant `veto` from a primitive (for example `1 / 0`, or a numeric limit) is a static error. A constant refinement violation (a literal default outside its `minimum`) is a static error.
- **Literal keys.** In a keyed list literal, duplicate keys and overlapping range keys are static errors. Two rows conflict when every key field conflicts: equal scalars, equal ranges, or half-open ranges with a non-empty intersection. A row whose key is not all literals is not checked. The check compares literal ends without evaluation: two ends of a measure compare when both units have a literal scale (by base magnitude), or when both are in one dynamic unit sized by one instance (by magnitude, since a positive scale preserves order); two dates or two times compare when both carry an offset or neither does (3.4). When the check has to compare two ends that do not compare this way, it is a static error: the rows may overlap for some scale or zone.
- **Options on keys.** A literal key on a field with options must be one of those options.

### 6.6 Errors

An error carries the span of the term at fault and, for a cycle, the spans of every member. The static semantics reports every error it can find in one run, ordered by span.

## 7. Dynamic semantics

### 7.1 Environments

Evaluation runs in an environment `ρ` that maps parameters, results and element binders to outcomes, and implicit parameters to their bindings. Results are evaluated by need: a result is evaluated at its first read and memoized per instance.

### 7.2 The root and the request

A request names a root definition `f₀`, an instant `t`, and a map from keys to values.

- `?now` and `?effective` are both bound to `date(t)`, placed in the request's zone (3.4).
- Each `?global(R, x)` in `?ḡ(f₀)` is bound as in 5.5.
- Every open parameter reachable from the root is identified by its path: `x` for a parameter of the root, `a.x` for a parameter of the instance applied as `a`, `l.2.x` for a parameter of the second element of list `l`, `global.x.f` for a global.
- An open parameter whose key is in the request receives `refine(φ, value)` (7.8). An open parameter with a default receives the default when its key is absent. An open parameter without a default and without a key receives `veto(missing({key}))`.
- A provided measure is written as a magnitude in one of its family's units and sized by the parameter's origin (6.3). A provided range of measures is two such ends, both sized by that one instance, which is evaluated once. A provided range of any kind whose lower end is greater than its upper end is stored with its ends swapped, as range construction stores it (3.1).

Checking the request itself (duplicate keys, sealed keys, malformed values, list patches) happens before evaluation. It produces request errors, which are not part of the core.

### 7.3 Demand order

The order in which a term demands its subterms is part of the semantics. It determines the demanded set (section 10) and which veto is reported. Every construct below demands left to right unless stated otherwise.

### 7.4 Strict operators

For a primitive `op(e₁, …, eₙ)` that needs every operand (arithmetic, comparison, conversion, range construction):

1. Demand `e₁ … eₙ` in order. Stop at the first operand whose outcome is a veto with a reason other than `missing`; the result is that veto.
2. If some operands are `veto(missing(Kᵢ))` and none vetoed otherwise, the result is `veto(missing(⋃ Kᵢ))`.
3. Otherwise apply the primitive to the values. The primitive returns `val(v)` or `veto(computation(…))`.

A missing operand does not stop the walk: a later veto with another reason takes precedence, because no data for the missing keys could produce a value. An operand after such a veto is not demanded. Its open keys may still be inspected (10.2).

### 7.5 `and` and `or`

`and(e₁, …, eₙ)`:

1. Demand operands in order. Stop at the first `val(false)`; the result is `val(false)`.
2. If every operand is `val(true)`, the result is `val(true)`.
3. Otherwise the first operand in source order that is not `val(true)` decides: the result is its veto.

`or` is the dual, with `true` absorbing.

A `false` operand decides `and` whatever the other operands are, so a missing or vetoed sibling never appears in the result. Without an absorbing operand, the open keys include those of every operand (10.2), whatever decided the outcome.

### 7.6 `choose`

`choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ)` scans the branches from last to first, because the last matching branch wins:

1. For `i = n` down to `1`, demand `cᵢ`:
   - `val(true)`: the result is the outcome of `eᵢ`. Stop.
   - `val(false)`: continue with `i - 1`.
   - `veto(r)`: the result is `veto(r)`. Stop.
2. If every condition is `false`, the result is the outcome of `e₀`.

A branch body is demanded for the outcome only when its condition is `true`. When a condition has open keys, the open keys of the `choose` also include those of its branch body and of the scan below it (10.2), so a body can be inspected for open keys without being part of the outcome.

### 7.7 Veto and the veto probe

- `veto(m)` evaluates to `veto(user(m))`.
- `is_veto(e)`: if `e` is `val(v)`, `val(false)`; if `veto(r)`, for every reason kind including `missing`, `val(true)`. The probe never vetoes. Its open keys are those of `e` (10.2): providing a missing key may change the probe's answer.

### 7.8 Refinement

`refine(φ, e)`: demand `e`. If it is a value, evaluate each predicate of `φ` in order. The result is `val(v)` if all hold. A predicate that fails gives `veto(invalid_data(key, …))` for a provided parameter, and `veto(computation(…))` for a computed value bound into a refined parameter. A predicate that vetoes propagates as in 7.4.

### 7.9 Application

`f(x₁ = e₁, …)` evaluates to `val(rec(…))` immediately. The record's fields are evaluated by need. Arguments are evaluated in the caller's environment, by need.

Two applications of `f` with equal argument outcomes and equal implicit bindings are the same instance, so their fields are evaluated once. This sharing is an optimization the semantics allows. It never changes an outcome or a demanded set.

A projection `e.l` demands `e`, then the field `l`. A veto propagates.

### 7.10 List operators

- `map(e, y. e')`: the list of outcomes of `e'` per element. Each element is evaluated by need.
- `fold_k(e, y. e')`: demand the elements' terms in list order, combining vetoes as a strict operator does (7.4): a veto with a reason other than `missing` stops the fold, and missing elements accumulate into `veto(missing(⋃ K))`. On an empty list, `sum` is 0, `count` is 0, `any` is `false`, `all` is `true`; `avg`, `product`, `min` and `max` give `veto(computation(…))`. An empty sum of measures of family `F` is the zero term `0 u_F`, the literal in `F`'s fallback unit (the unit with literal factor 1, else the first unit with a literal factor, else the first unit), with the fold's origin as its owner: its outcome, open keys and asked keys are the empty sum's, so a dynamic fallback unit whose scale vetoes makes the empty sum veto. The checker computes the zero term; it is not written in the source.
- A sum, a difference, an average, a minimum, a maximum, a choice, or an end `lower r` / `upper r` of a range of origin `several` has no owner, and is shown in a literal unit: the unit of its first operand (for a minimum, a maximum, a choice or an end, of the value picked) if that unit is literal, else `F`'s first literal unit. A `min` or `max` over rows that each carry their own scales is therefore a value without an owner, like their `sum` and `avg`; the checker rejects it when `F` has no literal unit (6.3).
- `count` never demands the per-element term and never vetoes because of an element.
- `any` and `all` absorb like `or` and `and` (7.5).
- `filter` and `sort` demand every element's term in list order. A veto in any element vetoes the result with the first such veto. `sort` is stable.
- `first`, `last` and `top n` demand only the selected elements. They veto on an empty list (`first`, `last`) or a negative or fractional `n` (`top`).
- `find(e, y. c)`: the first element whose condition `c` is true. It is `choose` from the first element (7.6): demand `c` for the elements in order; at a settled `val(true)` the result is that element, at a settled `val(false)` continue, at a settled veto the result is that veto, and at a condition that is not settled the open and asked keys are those of `choose`. A condition that vetoes, missing data included, vetoes the result: a later element is not the first match while an earlier condition is unknown. No match gives `veto(computation(…))`. A lookup by key is `find` with the key comparison as the condition.

### 7.11 Conversion

`e as u` on `meas(q, F, u₀, w)`: for a literal `u`, the result is `meas(q, F, u, w)`. For a dynamic `u`, demand `u`'s scale in `w` (typing guarantees `w`); if it is `val(s)` with `s > 0`, the result is `meas(q, F, u, w)`. A scale that is `0` or less gives `veto(computation(…))`. A scale that vetoes propagates. `e in u` gives `num(q / s)`. A literal `n u` with owner `w` is `meas(n · s, F, u, w)` with `s` demanded the same way. `e as u` on `dimv(q, d)` gives `meas(q, G, u, w)` for `u` of family `G`, with `w` from `G`'s scope origin.

Shifting a date by a duration or a calendar period reads only the base magnitude: the base unit of a `duration` family is the second, of a `calendar` family the month.

The span of a range, `r as u` and `r in u`:

- On a range of measures of family `F`, with `u` of `F`: `(upper r - lower r) as u`. The difference keeps the owner of a range of one origin; for origin `several` it has no owner and a literal unit, so `u` must be literal (6.3). The width is computed before `u`'s scale is demanded.
- On a date range, with `u` of a `duration` or `calendar` family `G`: the span as a base magnitude (exact seconds for a duration, whole months for a calendar), a fresh value of `G` owned by the scope origin of `G` (6.3), then converted to `u` as above. A dynamic `u` demands its scale in that owner.
- A span in a family of another dimension is a static error.

## 8. Primitive interface

The core is defined and proven relative to these primitives. Each is a total function from values to `val(v)` or `veto(computation(…))`, and each is deterministic. A primitive returns a boolean or a scalar, never a list or an instance: a list built by a primitive could hold a thunk that evaluates the primitive again (`PrimFlat` in `core/lean/LemmaCore/Termination.lean`).

- **Rational arithmetic:** `+`, `-`, `*`, `/`, `mod` (floored), integer `^`. Exact in ℚ. Division by zero and results beyond the 32,768-bit limit veto.
- **Approximate functions:** `sqrt`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `log`, `exp`, and `^` with a non-integer exponent. Each takes a number and gives a number (`^` also takes a ratio base or exponent and gives the base's kind, 4.2): the exact value when it is rational, else the value correctly rounded to 28 decimal places, or a veto (8.1).
- **Rounding:** `round`, `floor`, `ceil`, with or without a step. Exact in ℚ.
- **Comparison and equality:** on every ordered base type; equality on every base type. Comparison is a total preorder on the values it compares (`Prim.Ordered` in `core/lean/LemmaCore/Basic.lean`).
- **Calendar and datetime:** date plus and minus durations and calendar periods (with month-end clamping), spans of date ranges in a unit, `as time` (`to_time`: a date's clock time with its offset, `00:00` for a calendar day; a date tested against a time range is `to_time(d) in r`), calendar windows relative to an instant (`past`, `future`, calendar year, month, week). Results beyond the representable range veto.
- **Ranges:** construction, `in`, `lower`, `upper`, span in a unit.

Each primitive states the algebraic properties the proofs may rely on, for example commutativity of `+` on ℚ. The Rust implementations in `engine/src/computation/` are verified or tested against those properties separately.

### 8.1 Approximate functions

The approximate functions are functions on ℚ defined by this section. The definition fixes every digit of every result, so no library, platform or version can change one.

**Value.** For a function `f`, an operand `x` and, for `^`, an exponent `y`, let `f(x)` be the exact real value. The result is

1. `f(x)` itself when it is rational: `4 ^ (1/2)` is `2`, `(1/9) ^ (1/2)` is `1/3`, `(-8) ^ (1/3)` is `-2`;
2. otherwise `N / 10^28`, where `N` is the integer nearest to `f(x) · 10^28`. An exact half would go away from zero, as `round` does, but it cannot occur: a half is rational and `f(x)` is not.

So an irrational result has exactly 28 decimal places: `sqrt(2)` is `1.4142135623730950488016887242`. The scale is fixed, not the number of significant digits: a large result keeps 28 decimal places, and a small one may round to `0` (`exp(-70)` is `0`).

**Domain.** Angles are in radians; `log` is the natural logarithm.

| Function | Defined for | Rational values |
|---|---|---|
| `sqrt(x)` | `x ≥ 0` | it is `x ^ (1/2)` |
| `exp(x)` | every `x` | `exp(0) = 1` |
| `log(x)` | `x > 0` | `log(1) = 0` |
| `sin(x)`, `cos(x)`, `tan(x)` | every `x` (`cos(x)` is not `0` at a rational `x`) | `sin(0) = 0`, `cos(0) = 1`, `tan(0) = 0` |
| `asin(x)`, `acos(x)` | `-1 ≤ x ≤ 1`; results in `[-π/2, π/2]` and `[0, π]` | `asin(0) = 0`, `acos(1) = 0` |
| `atan(x)` | every `x`; results in `(-π/2, π/2)` | `atan(0) = 0` |
| `x ^ y` with `y = p/q` in lowest terms, `q > 1` | `x > 0`; `x = 0` with `y > 0` (the result is `0`); `x < 0` with `q` odd, where the value is the real root `(-1)^p · \|x\|^y` | exactly when the numerator and the denominator of `\|x\|` are `q`-th powers |

`^` with an integer exponent is rational arithmetic, never approximate. The rational values listed for the transcendental functions are their only rational values at rational operands (Lindemann-Weierstrass), so every other operand falls under case 2.

**Veto.** The result is `veto(computation(…))` exactly when

- the operand is outside the domain above (`0 ^ y` with `y < 0` is a division by zero), or
- the result, exact or rounded, has a numerator or a denominator of more than 32,768 bits, the limit of rational arithmetic.

Operands are values, so they are within the limit already. Nothing else vetoes: an operand is never converted to a narrower format first, so an approximate function vetoes only where its own result is beyond the limit of exact arithmetic. `sqrt`, `log`, `sin`, `cos`, `asin`, `acos` and `atan` have a value at every operand in their domain. `exp(x)` has a value up to about `x = 22,648`, and vetoes from `x = 32,768 · ln 2 ≈ 22,713.05` on, where `exp(x)` itself is beyond `2^32768`. In between, `N` has more than 32,768 bits, and whether the numerator of `N / 10^28` in lowest terms has too depends on the factors 2 and 5 it shares with `10^28`: `exp(22,649)` has a value, `exp(22,650)` vetoes. The core decides it by computing `N`.

**Computation.** The core computes the result with integer arithmetic only. For a precision `w` it computes an enclosure, integers `m` and `r` with `f(x)` in `[(m - r) / 2^w, (m + r) / 2^w]`, by interval arithmetic on integers scaled by `2^w` that adds every truncation and every series remainder to `r`. If both ends of the enclosure give the same `N`, that `N` is the result; otherwise `w` grows and the enclosure is computed again. This ends at every operand: under case 2, `f(x)` is irrational, so it lies strictly inside one rounding interval, and the enclosure shrinks to `f(x)` as `w` grows. The enclosures are:

- `ln 2 = 2 · atanh(1/3)` and `π = 16 · atan(1/5) - 4 · atan(1/239)`, with `atanh(z) = Σ z^(2j+1) / (2j+1)` and `atan(z) = Σ (-1)^j · z^(2j+1) / (2j+1)`.
- `exp(x)`: `n` an integer nearest `x / ln 2`, `r = x - n · ln 2`, the Taylor series of `exp(r / 2^k)`, squared `k` times, times `2^n`.
- `log(x)`: `x = 2^k · m` with `k` the bit length of the numerator minus that of the denominator, so `1/2 < m < 2`, and `log(x) = k · ln 2 + 2 · atanh((m - 1) / (m + 1))`.
- `sin(x)`, `cos(x)`: `q` an integer nearest `x / (π/2)`, `r = x - q · π/2`, the Taylor series of `sin(r)` and `cos(r)`, and the quadrant `q mod 4`. `tan(x) = sin(x) / cos(x)`.
- `atan(x)`: `atan(-x) = -atan(x)`, `atan(x) = π/2 - atan(1/x)` for `x > 1`, `atan(x) = π/4 + atan((x - 1) / (x + 1))` for `1/2 < x ≤ 1`, and the series for `|x| ≤ 1/2`.
- `asin(x) = atan(x / sqrt(1 - x²))` when `x² ≤ 1/2`, else `sign(x) · (π/2 - atan(sqrt(1 - x²) / |x|))`, with the integer square root for `sqrt(1 - x²)`. `acos(x) = π/2 - asin(x)`.
- `x ^ (p/q)` for `x > 0`: when `q ≤ 64` and `|p| · (b(n) + b(d)) + 94 · q ≤ 131,072`, where `b(n)` and `b(d)` are the bit lengths of the numerator and the denominator of `x` (an estimate of the bits of `x^p · 10^(28q)`, as `10^28 < 2^94`), exactly by integer roots: `N` is `k` or `k + 1` for `k = ⌊(x^p · 10^(28q))^(1/q)⌋`, by comparing `(k + 1/2)^q` with `x^p · 10^(28q)`. Otherwise `exp(y · log(x))`. A negative `x` with odd `q` uses `|x|` and the sign `(-1)^p`.

Because the value rule defines the result, any algorithm that gives the same `N` conforms; this one fixes how the core computes it (`core/src/approx.rs`).

## 9. Time

- `now` in the surface is `?now`.
- Calculations over time are list operations over versions. Interest on a loan over a period with rates that change between versions of `rates`:

```
fold_sum(within(versions(rates), loan_period),
         v. principal * v.version.annual_rate * (span(v.period) in day) / 365)
```

  Each element contributes its own period and its own version's rate. If the versions of `rates` do not cover `loan_period`, the calculation vetoes. `?now` is not involved: the dates of each period are values in the element.
- There is no separate operator for time. Version selection, coverage and calculations over periods are `find`, totality and folds over `versions(n)`.

## 10. Demanded set, missing sets and change points

### 10.1 Demanded set

The demanded set of a request is the set of term occurrences, per instance and element, that evaluation demands under the order of section 7, together with their outcomes. For `choose`, that includes every condition evaluated, the selected body, and the default when it is reached. For lists, it includes the element terms each operator demands.

The explanation of a result is exactly its demanded set, presented in surface terms by resugaring. Nothing outside the demanded set is part of the explanation.

### 10.2 Open keys

The open keys `open(e)` of a term are the request keys whose provision may change its outcome, in either direction. A term is **settled** when `open(e)` is empty: no fuller request changes its outcome (theorem 7).

`open(e)` is computed compositionally, alongside evaluation:

- an open parameter without a value: its own key; a provided parameter, a parameter with its default, and a literal: empty;
- a strict operator (7.4) over independent operands: let `eⱼ` be the first operand that vetoes with a reason other than `missing`. If `eⱼ` exists and is settled, the union of the open keys of `e₁ … eⱼ₋₁`: they can still turn into a veto that is reported instead. Otherwise the union of all operands' open keys;
- `and` / `or` (7.5): empty if a settled absorbing operand is present; otherwise the union of its operands' open keys;
- `choose` (7.6), following the scan from the last branch:
  - at a condition `cᵢ` that is settled and `val(true)`: `open(eᵢ)`;
  - at a condition that is settled and `val(false)`: continue the scan;
  - at a condition that is a settled veto: empty;
  - at a condition that is not settled: the union of `open(cᵢ)`, `open(eᵢ)` and the open keys of the scan continued below `i`;
  - when every condition is settled and `val(false)`: `open(e₀)`;
- `is_veto(e)`: `open(e)`;
- a refinement: as a strict operator over the value and its predicates;
- a term whose second part depends on the value of its first part: a projection (record, then field), a conversion or measure literal (value or owner, then scale), and a list operator (list, then the element terms it demands): the union of the first part's and the second part's open keys.

For a term whose value is a record or a list, the open keys cover which record or list it is. Its fields and elements are terms with open keys of their own.

Computing `open(e)` may inspect terms that the outcome does not demand, such as the body of a branch whose condition is not settled. Those inspections are not part of the demanded set (10.1).

`open(e)` is an over-approximation: a key in it does not guarantee that some value for it changes the outcome, because a primitive may veto for every input (for example `a / b` with `b = 0` provided). Its emptiness is exact, stated as theorem 7.

### 10.3 Asked keys

The asked keys `ask(e) ⊆ open(e)` are the open keys whose provision may turn a vetoed outcome into a value. They are what a response reports as a rule's missing data, and what an interview asks for next. A term **can yield** when its outcome is a value or `ask(e)` is not empty.

- if the outcome of `e` is a value, `ask(e)` is empty;
- an open parameter without a value: its own key;
- a strict operator: empty if some operand is a settled veto with a reason other than `missing`; otherwise the union, over its operands, of the asked keys of an operand that vetoes and the open keys of an operand that is a value, because a value that changes may make the primitive succeed;
- `and` / `or`: empty if a settled absorbing operand is present; otherwise the union of its operands' open keys, because providing any of them may produce the absorbing value;
- `choose`, following the scan from the last branch:
  - at a condition that is settled: as for `open`, with `ask` in place of `open`;
  - at a condition `cᵢ` that is not settled: empty if neither `eᵢ` nor the continuation below `i` can yield; otherwise the union of `open(cᵢ)`, of `ask(eᵢ)` if `eᵢ` can yield, and of the continuation's asked keys if it can yield;
- `is_veto(e)`: empty, because the probe is always a value;
- a refinement: as a strict operator;
- a term whose second part depends on its first part (see 10.2): the asked keys of the first part if it vetoes; otherwise the union of the first part's open keys and the second part's asked keys.

Like `open`, `ask` over-approximates, and its emptiness is exact for a veto (theorem 7).

### 10.4 Change points

This is a query for tooling, such as showing where a spec's results change over a period. The language itself gets its periods from `versions(n)` (5.7).

Only `?effective` varies over a period: `?now` keeps the value it has in scope.

The change points of a term inside a period are the instants where its outcome may change because it reads `?effective`. They come from the comparisons of `?effective` with a value `d` that does not depend on time: a comparison changes at `d` (`>=`, `<`), or right after `d` (`>`, `<=`), or both (`is`, `is not`). Right after `d` is `d` plus the smallest datetime step, one microsecond.

The period is split by a sweep. Evaluate at the start `t` of the period, collect the boundaries of every comparison with `?effective` that evaluation computed, and end the segment at the earliest boundary after `t`. Repeat from there. Within a segment every comparison with `?effective` keeps its value, so evaluation takes the same path everywhere in it, and the outcome at its start is its outcome. A comparison that evaluation did not compute at `t` sits behind a condition that keeps its value for the whole segment, so it cannot become relevant before the segment ends. The sweep terminates: boundaries are values of evaluated terms, and a request has finitely many.

A term that reads `?effective` other than in such a comparison (as a value, in date arithmetic, or compared with a value that itself depends on time) changes continuously and has no finite change points. A segmentation of such a term is refused.

A data-driven boundary needs no special case: `?effective >= start` with `start` provided splits at the provided date.

## 11. Rules to confirm against the engine

These rules are part of the definition above. Phase 4 compares them with the current engine. A difference is either a core change, recorded with its reason, or an engine bug, raised before continuing.

1. `and` and `or` when a vetoing operand precedes a missing one: the outcome is the veto, and the open keys include the missing operand (7.5, 10.2).
2. A rule whose outcome is a value reports no missing data, even when its open keys are not empty (3.2, 10.3). A vetoed rule reports exactly its asked keys.
7. The outcome of `and` / `or` without an absorbing operand: whether the engine reports only the first deciding operand (7.5), or a missing-data veto that names the keys of every missing operand.
8. Reason precedence in strict operators: a veto with a reason other than `missing` takes precedence over missing operands before it (7.4).
9. The empty sum of measures is the zero term in the family's fallback unit (7.10), as the engine gives it.
3. Which conditions and bodies the engine's explanation includes for `choose` and for `and` / `or` (10.1).
4. Measure values from different instances are not merged: the type records the origin, and a conversion to a dynamic unit of origin `several` is a static error (3.3, 6.3). The engine evaluates such conversions and vetoes when the scales disagree.
5. Which instance path the response reports for a row value when two rows are equal values (7.9). Values have no identity, so the path comes from the demanded set: the element position the operator selected.
6. Whether a missing set ever keeps a key that cannot yield a value (10.2).
10. Approximate functions (8.1): the core's results are correctly rounded; the engine's come from `rust_decimal` and may differ in the last places. The engine also vetoes where the core has a value: an operand beyond `Decimal` range, and a negative base with an odd root degree (`(-9) ^ (1/3)`). The engine's output conversion from ℚ to `Decimal` also drops the last place or two and truncates instead of rounding (`10/3` is reported as `3.333333333333333333333333333`, `sqrt(2)` as `1.414213562373095048801688724`). `lemma-compare` compares exactly: an engine number agrees with a core value only when it is that value, or, when no `Decimal` holds the core value, the `Decimal` nearest to it.

## 12. Theorems

Stated over the core, relative to the primitive interface of section 8. Phase 1b proves them in Lean 4, in `core/lean` (see `core/lean/LemmaCore.lean` for which are proven and for which constructs).

1. **Type soundness.** If the static semantics accepts a program, then for every request, every term of type `T` evaluates to `val(v)` with `v` of type `T`, or to `veto(r)`. Evaluation never gets stuck.
2. **Termination.** Evaluation of every accepted program terminates for every request. This follows from the acyclic dependency graph (6.2), first-order application (1.3) and structural recursion over finite input (5.6).
3. **Determinism.** For every program and request, the outcome of every term and the demanded set are unique.
4. **Veto provenance.** Every `veto(r)` outcome originates from an unprovided parameter (`missing`), a `veto` term, a primitive's veto, or a refinement failure. `r` is unchanged on the way, except that missing-data reasons merge by the union of their keys (7.4).
5. **Explanation faithfulness.** Every outcome recorded in the demanded set equals the outcome evaluation produced for that term occurrence.
6. **Dimension soundness.** No evaluation of an accepted program adds, subtracts, compares, builds a range of, tests membership in a range of, or converts measure values of different dimensions. The two ends of every range of measures are of one family, and so are a value and the range it is tested against.
   - **Origin soundness.** If a term has type `measure(F, one(π))` and evaluates to `val(meas(q, F, u, w))`, then `π` evaluates to `val(w)`; a value in a dynamic unit always has an owner. So a conversion to a dynamic unit always finds its scale, and no evaluation meets a scale disagreement.
7. **Stability and intake.** Under a request, consider any extension that adds values for keys that were unprovided and had no default.
   - If `open(e)` is empty, `e` has the same outcome under every such extension.
   - If `e` vetoes and `ask(e)` is empty, `e` vetoes under every such extension. A vetoed rule that reports no missing data never needs more data.
8. **Sharing is invisible.** Evaluating with sharing of equal applications (7.9) gives the same outcomes and the same demanded set as evaluating without it.
