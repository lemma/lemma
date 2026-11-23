# Lemma IR

This document defines the intermediate representation (IR) of Lemma: its values, types, terms, static semantics and dynamic semantics, and the theorems that hold of them. It is the authority for the Lean specification and for every implementation of the IR. Every rule is stated so that it can be transcribed into Lean as a definition or an inference rule.

The IR is designed from the semantics, not from the surface syntax. The surface language is lowered into it by a front end; `SUGAR.md` gives that lowering and the static errors the front end reports. This document stands alone: nothing in it depends on how a term was written in the surface.

## 1. Commitments

1. **A definition is a function** from parameters to an instance. The instance holds the values of its parameters and the results it computes.
2. **Only parameters can be provided.** A result is never an argument and never a request value. This holds by construction: an application binds parameters only, and a request reaches open parameters only.
3. **The IR is first-order.** Every application names its definition statically. Instances and lists are values. A definition is never a value.
4. **The IR is total.** Every accepted program evaluates every request to an outcome. The only recursion is structural recursion over the rows of a request (5.5).
5. **Evaluation is deterministic.** The same program and the same request give the same outcome, open keys, asked keys and demanded set for every term.
6. **No identity beyond value.** An instance value is its definition, its path, its arguments with the frame they are evaluated in, and its implicit bindings. Evaluation is a function of the frame and the term, so evaluating a term twice in one frame gives the same analysis.
7. **Two time parameters, no system clock.** `?now` and `?effective` are ordinary implicit parameters (5.4). The root binds both to the request's instant. `?now` is the current date of a calculation. `?effective` is the instant whose temporal versions apply; the front end lowers version selection onto it (`SUGAR.md` 7). Neither binding changes the other.
8. **Acceptance is static, evaluation cannot fail.** The static semantics (6) decides acceptance without evaluating any term. An accepted program evaluates, for every well-formed request (7.2), to a value or a veto. An impossible state during evaluation is a bug in the implementation (rules 2, 3 and 6 of `AGENTS.md`).

## 2. Notation

- `ℚ` is the set of exact rationals.
- `x̄` is a finite sequence `x₁ … xₙ`, in order. `[e₁, …, eₙ]` is a list.
- `?g` is an implicit parameter. `y. e` binds the element binder `y` in `e`.
- `Γ ⊢ e : T` is the typing judgment (6.3). `Φ ⊢ e ⇓ o` is the evaluation judgment: term `e` in frame `Φ` has outcome `o` (7). `open(Φ, e)` and `ask(Φ, e)` are its open and asked keys (10). The frame is omitted where it is clear.
- Labels are the names of parameters, results, binders and applications. They are drawn from a table of the program; two labels are equal when they are the same entry.

## 3. Values and outcomes

### 3.1 Values

```
v ::= bool(b)                    b ∈ { true, false }
    | num(q)                     q ∈ ℚ
    | ratio(q)                   q ∈ ℚ, a proportion: 25% is ratio(1/4)
    | text(s)
    | date(d)                    a calendar day or an instant, with its offset from UTC (3.4)
    | time(t)                    a time of day, with its offset from UTC (3.4)
    | meas(q, F, w)              q ∈ ℚ in the base unit of family F; w the owner instance
                                 whose scales size the value, or none (3.3)
    | range(v_lo, v_hi)          two values of one ordered kind or of one family, the
                                 range from v_lo inclusive to v_hi exclusive
    | list(ℓ̄)                    ordered elements, each a thunk (7.1)
    | inst(i)                    an instance (7.1)
```

`num`, `ratio`, `text`, `date` and `time` are the **scalars**. A scalar's kind is `number`, `ratio`, `text`, `date` or `time`.

A value carries no display unit. A ratio is a rational; a measure is a base magnitude with its owner. Which units a response shows a value in is not part of the IR (`SUGAR.md` 9).

The **base** of a value is what the primitives and the orderings read: `base(meas(q, F, w)) = num(q)`, and `base(v) = v` for every other value.

A range is built only by range construction (7.12) and by reading a request value (7.2). Both store the ends with `base(v_lo) ≤ base(v_hi)`. That invariant is a lemma about those two rules, not part of typing.

A list or an instance is a value even when some of its elements or fields are not: an instance whose result vetoes is still an instance. Elements and fields are evaluated by need.

Every `meas(q, F, w)` satisfies: `w` is none, or an instance of the owner definition of `F`; and `w` is none when `F` is static (3.3).

### 3.2 Outcomes and reasons

Every term evaluates to an outcome:

```
o ::= val(v) | veto(r)
r ::= missing(K)                 K a non-empty set of request keys
    | computation(m)
    | invalid_data(k, m)         k a request key
    | user(m)
```

`m` is a message, a text. Every veto has exactly one of these reasons, and each reason has a fixed set of sources:

- `missing(K)`: an open parameter that the request does not provide and that has no default (7.8). `K` is the set of the keys of such parameters that the outcome depends on; strict operators merge them (7.4).
- `computation(m)`, from exactly these sites, each with its message:
  - a primitive returns `computation(m)` (8), with the primitive's message;
  - a unit scale that is not greater than zero (7.11): "the scale of the unit is not positive";
  - two range ends, a value and a range, or two sort or `min` / `max` keys that have no ordering (3.4, 7.10, 7.12): "the values have no ordering";
  - `avg`, `product`, `min`, `max`, `first` or `last` of an empty list (7.10): "the list is empty";
  - `top` with a count that is not a whole number of at least zero (7.10): "the count is not a whole number";
  - `find` with no matching element (7.10): "no element matches";
  - a refinement predicate that is false for a value bound by an argument or a default (7.8): the predicate's message;
  - the term `veto_computation(m)` (7.7): its message `m`.
- `invalid_data(k, m)`: a refinement predicate that is false for the value the request provides at key `k` (7.8), with the predicate's message.
- `user(m)`: the term `veto_user(m)` (7.7).

A well-formed request (7.2) is a hypothesis of the theorems, not a veto: a request that does not fit the program is rejected before evaluation and has no outcome.

Every veto, missing data included, is caught by `is_veto` (7.7). A term that catches a veto has handled it.

Whether more data could change an outcome is not part of the outcome. Two analyses give it (10):

- the **open keys**: the request keys, unprovided and without a default, whose provision may change the outcome;
- the **asked keys**: the open keys whose provision may turn a veto into a value.

A term whose outcome is a value has no asked keys, even when its value depends on the absence of a key: `choose(price * quantity; is_veto(price) ⇒ 0)` with `price` unprovided is a value with open keys `{price}` and no asked keys.

### 3.3 Families, owners and origins

A **measure family** `F` has an owner definition `owner(F)`, a kind `kind(F) ∈ { plain, duration, calendar }`, and a list of units. Each unit `u` has a scale: the number of base units in one `u`. A scale is a literal in `ℚ` greater than zero (a literal unit), or a term of the owner definition, evaluated per instance of it (a dynamic unit). A family with a dynamic unit is **dynamic**; otherwise it is **static**. The base unit of a `duration` family is the second, and of a `calendar` family the month.

A measure value `meas(q, F, w)` carries its owner `w`: the instance of `owner(F)` whose scales size the value. The scale of a dynamic unit `u` for the value is the outcome of `u`'s scale term in `w`. Scales are demanded lazily: only a measure literal, a conversion and the sizing of a request value demand one (7.11). A value read from an instance keeps that instance as its owner, so a value read from a row keeps that row's scales.

Which instance sizes the values of a term is static. A measure type records it as the **origin** (`measure(F, o)`, 4.1):

```
o ::= ·                          no instance is needed: the value has no owner
    | one(π)                     every value is sized by the instance π evaluates to
    | several                    no static claim on the owner
π ::= self | r.l₁…lₙ             n ≥ 0; r a parameter, a result or an element binder
                                 of the current scope, each lᵢ a field label
```

- `·`: the family is static, or the value is a base magnitude with no owner (an ownerless literal in a literal unit, an ownerless fresh result). Its magnitude does not depend on any scale.
- `one(π)`: the value's owner is the instance the path `π` evaluates to in the term's frame. `self` is the instance of the frame.
- `several`: the values may have different owners, or none. A value of origin `several` keeps the owner it has: a selection (`choose`, `find`, `first`, `last`, `min`, `max`, `lower`, `upper`, a list literal, `++`, `map`) returns the selected value unchanged. Only a computation across origins (`prim` with `loose`, `sum` or `avg` with `loose`) produces a value without an owner.

Two origins are equal when they are the same path: the same root and the same labels. A conversion to a dynamic unit needs one known owner, so it is typed only at origin `one(π)` (6.3). Both `·` and `several` block it. An accepted program never demands a scale in an instance that is not the value's owner.

### 3.4 Dates, times and offsets

A date is a calendar day (`2025-03-01`) or an instant (`2025-03-01T10:00`). A time is a time of day (`09:00`). Each may be written with an offset from UTC (`+01:00`, `Z`) or without one.

- **The request's instant always carries an offset** (7.2).
- **A date or a time written without an offset is placed in the request's offset.** This holds wherever it comes from: a literal, a provided value or a term of the front end's lowering. A date or time written with an offset keeps it.
- Instants have a resolution of one microsecond.
- The representable dates are those of the years 0001 to 9999. A primitive whose result is outside them vetoes with `computation`.

**Dates are ordered as instants.** A calendar day is the instant its day starts in its offset. The order on dates is a total preorder. **Times are ordered when their offsets are equal**; two times with different offsets have no ordering, and a construct that needs their order vetoes with `computation` ("the values have no ordering").

An offset is fixed. A date that follows daylight saving time needs a named zone (`SUGAR.md` gap G13).

## 4. Types

### 4.1 Types

```
k ::= number | ratio | text | date | time                 scalar kinds
R ::= scalar(k) | measure(F, o)                            k ∈ { number, ratio, date, time }
T ::= boolean | scalar(k) | measure(F, o) | range(R) | list(T) | inst(D̄)
```

- `measure(F, o)` is a measure of family `F` with origin `o` (3.3).
- `range(R)` is a range whose ends have type `R`. A range of a measure family carries one origin for both ends.
- `inst(D̄)` is an instance of one of the definitions `D̄`, a non-empty set. A selection among applications of different definitions (for example of the temporal versions of a spec) has the type `inst` of all of them.
- There is no function type and no record type: a field is read by projection on an instance type (6.3).

The **ordered types** are `scalar(number)`, `scalar(ratio)`, `scalar(date)`, `scalar(time)` and `measure(F, o)`. A measure is ordered by its base magnitude.

### 4.2 Subsumption and join

Origins are ordered by `o ≼ o` and `o ≼ several`. In particular `·` and `one(π)` are not related: a value of origin `·` has no owner, and a value of origin `one(π)` has the owner `π` evaluates to.

Subsumption `T ≼ T'` is the least relation with:

- `T ≼ T`;
- `measure(F, o) ≼ measure(F, o')` when `o ≼ o'`, and `range(measure(F, o)) ≼ range(measure(F, o'))` likewise;
- `list(T) ≼ list(T')` when `T ≼ T'`;
- `inst(D̄) ≼ inst(D̄')` when `D̄ ⊆ D̄'`.

The **join** `T ⊔ T'` is the least upper bound under `≼` when it exists. For origins, `o ⊔ o = o`, and `o ⊔ o' = several` for `o ≠ o'`.

### 4.3 Well-formed types

A type is well formed in the scope of a definition `D` when:

- every `measure(F, o)` names a family `F` of the program;
- a static family has only origin `·`;
- `one(self)` occurs only when `D = owner(F)`;
- `one(π)` with `π ≠ self` occurs only when `π` is a path of the scope with type `inst([owner(F)])` (6.3).

The declared type of every parameter, result and implicit parameter is well formed, under lists and ranges too.

### 4.4 Refinements

A parameter carries a refinement: an ordered list of predicates `(y. c, m)`, with `c` a boolean term over the binder `y`, which stands for the parameter's value, and `m` the predicate's message. A predicate holds when `c` evaluates to `val(bool(true))`. Refinements are checked when the parameter is read (7.8). They never affect typing: the static type of a refined parameter is its declared type.

### 4.5 What types do not carry

Dimensions are not part of the IR. A product, quotient or power of measures is either a plain base magnitude (a number) or a fresh measure of a family the term names (6.3). Intermediate results of a multi-operation calculation are plain base magnitudes. Choosing the target family, checking dimensions and choosing a family's base so that base magnitudes agree across families of one dimension are front-end obligations (`SUGAR.md` 6). The IR rejects only a family that is not in the program.

## 5. Programs and terms

### 5.1 Programs

```
program  ::= (def̄, families, implicits)
def      ::= def D (p̄; r̄) with ?g₁ := e₁, …, ?gₘ := eₘ
p        ::= x : T [:= e] refine φ                   parameter, optional default term
r        ::= l : T = e                               result
family   ::= F : owner D, kind κ, units u₁ = s₁, …, uₙ = sₙ      sᵢ ∈ ℚ or a term of D
implicit ::= ?g : T, root binding b                  b ::= instant | e
```

- Definition names are unique, and so are the labels of the parameters and results of one definition.
- A parameter's default term and its predicates may read the definition's parameters and results.
- A list-typed parameter without a default term has the default term `[]`.
- A result's body may read the definition's parameters and results. The dependency relation must be well founded (6.2).
- The provider bindings `?gⱼ := eⱼ` of a definition are distinct implicits. They bind for the definition's own terms and for every application made from them (5.4).
- An implicit parameter has a declared type and a root binding: `instant`, the request's instant (for `?now` and `?effective`), or a term evaluated at the root (7.2).

### 5.2 Terms

```
ω ::= none | π                                 owner of a literal or a fresh result
ρ ::= plain | keep(j) | loose(F) | fresh(G, ω) result of a primitive (7.11)
ζ ::= k | own(F, ω) | loose(F)                 result of a sum or an average, k ∈ { number, ratio }
κ ::= n u | n₁ u₁ … n₂ u₂                      a literal argument sized by the new instance

e ::= c                                        scalar or boolean literal
    | lit(n, F, u, ω)                          measure literal: magnitude n ∈ ℚ in unit u of F
    | x | r | y                                parameter, result or element binder
    | ?g                                       implicit read
    | e.l                                      projection
    | f[n](x̄ = ē; z̄ = κ̄) with ?ḡ := ē'          application named n
    | prim(o, ē, ρ)                            primitive o (8) on the bases of the operands
    | e as u  |  e in u                        conversion to unit u of e's family
    | range(e₁, e₂) | lower(e) | upper(e) | member(e, e')
    | and(ē) | or(ē)
    | choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ)            default e₀, branches in order, the last true wins
    | veto_user(m) | veto_computation(m)
    | is_veto(e)
    | [e₁, …, eₙ] | e₁ ++ e₂
    | map(e, y. e') | filter(e, y. c) | sort(e, y. e', asc | desc) | find(e, y. c)
    | any(e, y. c) | all(e, y. c)
    | sum(e, y. e', ζ) | avg(e, y. e', ζ) | product(e, y. e') | min(e, y. e') | max(e, y. e')
    | top(e, e') | first(e) | last(e) | count(e)
```

`o(ē)` abbreviates `prim(o, ē, plain)`. In `prim(o, ē, keep(j))`, `j` is the position of an operand (from 1). Name resolution is complete before the IR: every name is a parameter, a result or a binder of the scope, or a label.

### 5.3 Application and instances

`f[n](x̄ = ē; z̄ = κ̄) with ?ḡ := ē'` makes an instance of `f`:

- It binds the parameters `x̄` to the terms `ē` of the caller's scope, and the parameters `z̄` to the literals `κ̄`, which are sized by the new instance itself (7.8). A bound parameter is **sealed**: no request key reaches it.
- The parameters it leaves unbound are **open**: each receives its request value, its default, or a missing-data veto (7.8).
- The bindings `?ḡ := ē'` are terms of the caller's scope, evaluated in the caller's frame. They bind for the new instance and everything below it, and `f`'s own providers bind inside them (5.4).
- Its instance's **path** is the path of the frame that evaluates the application, followed by `n`. The frame of an element of a list operator with binder `y` has the path of its enclosing frame, followed by `y` and the element's position from 1. The request key of an open parameter `x` of an instance is the instance's path followed by `x`. Two applications with different names make instances with different paths, so their open parameters have different keys.

An argument that reads, directly or through other members, the parameter it binds is a cycle (6.2).

### 5.4 Implicit parameters and providers

`?g` reads the nearest binding of `g` in the dynamic scope:

- the root binds every implicit parameter of the program (7.2);
- an application's bindings `with ?g := e` bind `g` for the instance it makes and everything below it, at any depth, including list elements and request rows;
- a definition's provider `with ?g := e` binds `g` for the definition's own terms and everything below them. It is evaluated in the instance's frame with the bindings the instance received, so it may read the instance's parameters and results and the outer binding of `g`;
- inside an instance, the definition's providers are nearer than the application's bindings, and those are nearer than the caller's.

### 5.5 Recursion over rows

A parameter `x` of a definition `D` whose type is `list(inst([D]))`, that has no default term and that no application of the program binds, is a **row parameter**. Its value is the list of the request rows for its key (7.8): instances of `D` one level down the request. A result of `D` may read fields of the elements of `x`. This is the only recursion: it terminates because a request has finitely many keys, and a row instance has rows only where the request gives them.

## 6. Static semantics

The static semantics accepts or rejects a program. It evaluates no term.

### 6.1 Scope

Every name in a term is a parameter or a result of the enclosing definition, an element binder in scope, an implicit parameter, a field label, a definition, a family or a unit of a family. Every index is in range: an application binds distinct parameters of its definition, its providers bind distinct implicits, a definition's providers bind distinct implicits, and `keep(j)` names an operand.

### 6.2 The ranking

The dependency graph has a node per parameter and per result of every definition, a node per implicit parameter, and a node per dynamic unit of every family. Its edges are the reads of each node's terms:

- of a parameter: its default term, its predicates, the path of its declared origin when its type contains `measure(F, one(π))`, and every dynamic unit of every family in its type (a request value is sized with them, 7.8);
- of a result: its body;
- of an implicit `?g`: its root binding term and every provider term that binds `g`, in a definition or in an application;
- of a dynamic unit: its scale term.

A term reads: the node of a parameter or result it names; the node of `?g` for `?g`; for `e.l`, the node of field `l` of every definition `e`'s type allows; for `lit(n, F, u, ω)`, `e as u` and `e in u` with `u` dynamic, the node of `u`; and whatever its subterms read. An application's arguments and providers are not read by the term that contains the application, because an application demands nothing (7.9): the edges of an argument `xᵢ = eᵢ` of an application of `f` go from `f`'s parameter `xᵢ` to the reads of `eᵢ`, and those of a provider binding `?g := e'` from `?g` to the reads of `e'`. A literal argument `κ` of `f` reads the dynamic units of its family, from the parameter it binds.

The program is **ranked** when there is a rank per node such that every edge goes to a lower rank, with two exceptions, each well-founded for its own reason:

1. **Recursion over rows** (5.5). A read of field `l` of an element of a row parameter of `D`, by a term of `D`, may go to a node of rank equal to the reader's. The element is an instance one level down the request.
2. **Pass-through of an implicit.** In a provider `?g := f[n](…, h = e, …)` where the root binding of `g` and every provider binding of `g` are applications of `f`, `e` may read fields of `?g` of rank no higher than `h`. That `?g` is the outer binding, one provider level up, and the chain of such reads ends at the root binding.

Separately, the definitions have heights: every application in the terms of a definition `D` is of a definition of lower height, and so is the element definition `d` of every parameter of `D` of type `list(inst([d]))`, except `d = D` for a row parameter (5.5).

This is the only cycle check. Reference cycles between data, between rules, through rows, scales, origins and providers are all cycles of this graph.

### 6.3 Typing

`Γ` is the current definition `D` and the types of the element binders in scope. The rules, one per term:

**Subsumption.** If `Γ ⊢ e : T` and `T ≼ T'`, then `Γ ⊢ e : T'`.

**Literal.** `c : boolean` or `c : scalar(k)` for its kind.

**Measure literal.** `lit(n, F, u, ω) : measure(F, o)` when `u` is a unit of `F` and:

- `ω = none`, `u` is a literal unit, and `o = ·`;
- `ω = self`, `F` is dynamic, `D = owner(F)`, and `o = one(self)`;
- `ω = π`, `F` is dynamic, `Γ ⊢ π : inst([owner(F)])`, and `o = one(π)`.

**Parameter, result, binder.** A parameter or a result has its declared type. An element binder has the element type of its list.

**Implicit read.** `?g` has its declared type. A declared implicit type of a measure family has origin `·` for a static family and `several` for a dynamic one, under lists and ranges too.

**Projection.** `e.l : T` when `Γ ⊢ e : inst(D̄)`, `l` is a field of every `D' ∈ D̄`, and `lift_e(T_{D'.l}) ≼ T` for each, where `T_{D'.l}` is the declared type of `l` in `D'`. `lift_e` maps each origin of a callee type into the caller: `·` and `several` stay; `one(self)` becomes `one(e)` and `one(p.l̄)` becomes `one(e.p.l̄)` when `e` is a path; both become `several` when `e` is not a path.

**Application.** `f[n](x̄ = ē; z̄ = κ̄) with ?ḡ := ē' : inst([f])` when:

- `x̄` and `z̄` are distinct parameters of `f`;
- each argument `eᵢ` has type `θ(T_{xᵢ})`, where `θ` maps the callee's origins into the caller: `·` and `several` stay, and `one(p.l̄)` becomes `one(a.l̄)` when `p` is bound in `x̄` to an argument `a` that is a path. When `θ(T_{xᵢ})` is not defined (an origin `one(self)`, or a path through a parameter that is open or bound to a term that is not a path), `eᵢ` must be a veto term;
- each `κⱼ` is a literal `n u`, or a range `n₁ u₁ … n₂ u₂`, of units of a family `F` with `owner(F) = f`, and `T_{zⱼ}` is `measure(F, one(self))`, respectively `range(measure(F, one(self)))`;
- each `e'ₖ : T_{gₖ}`.

**Primitive.** `prim(o, ē, ρ)` with `Γ ⊢ eᵢ : tᵢ`:

| `o` | operands `t̄` | `ρ` | type |
|---|---|---|---|
| any | no measure, and `o : t̄ → t` in the operator table (8.2) | `plain` | `t` |
| `add`, `sub` | every `tᵢ = measure(F, oᵢ)`, `oⱼ = o ≠ several`, every `oᵢ ∈ { o, · }` | `keep(j)` | `measure(F, o)` |
| `add`, `sub` | every `tᵢ = measure(F, oᵢ)` | `loose(F)` | `measure(F, several)` |
| `lt`, `le`, `gt`, `ge`, `is` | every `tᵢ = measure(F, oᵢ)` | `plain` | `boolean` |
| `mul` | `tⱼ = measure(F, o)`, `o ≠ several`, every other `tᵢ ∈ { number, ratio }` | `keep(j)` | `measure(F, o)` |
| `div` | `t₁ = measure(F, o)`, `o ≠ several`, `t₂ ∈ { number, ratio }` | `keep(1)` | `measure(F, o)` |
| `mul`, `div` | as the two rows above, with any `o` | `loose(F)` | `measure(F, several)` |
| `abs`, `round`, `floor`, `ceil` | `t₁ = measure(F, o)`, `o ≠ several`, and an optional step `t₂ = measure(F, o₂)` with `o₂ ∈ { o, · }` | `keep(1)` | `measure(F, o)` |
| `abs`, `round`, `floor`, `ceil` | `t₁ = measure(F, o₁)`, optional step `t₂ = measure(F, o₂)` | `loose(F)` | `measure(F, several)` |
| `mul`, `div`, `pow` | every `tᵢ` a measure, a number or a ratio | `plain` | `scalar(number)` |
| `mul`, `div`, `pow` | every `tᵢ` a measure, a number or a ratio | `fresh(G, ω)` | `measure(G, orig(ω))` |
| `shift_duration`, `shift_calendar` | `t₁ = scalar(date)`, `t₂ = measure(F, o)` with `kind(F)` `duration`, respectively `calendar` | `plain` | `scalar(date)` |
| `span_duration`, `span_calendar` | `t₁ = range(scalar(date))` | `fresh(G, ω)`, `kind(G)` `duration`, respectively `calendar` | `measure(G, orig(ω))` |

No other combination is typed: in particular no `plain`, `keep`, `loose` or `fresh` result applies to a range of measures, and no `keep` or `loose` result applies to two measure factors. `orig(ω)` is the origin of an owner: `orig(none) = ·`; `orig(self) = one(self)`, when `G` is dynamic and `D = owner(G)`; `orig(π) = one(π)`, when `G` is dynamic and `Γ ⊢ π : inst([owner(G)])`. For a static `G`, `ω = none`.

**Conversion.** `e as u : measure(F, o)` and `e in u : scalar(number)` when `Γ ⊢ e : measure(F, o)` and `u` is a unit of `F`; when `u` is dynamic, `o = one(π)` for some `π`.

**Ranges.** `range(e₁, e₂) : range(R)` when `Γ ⊢ e₁ : R` and `Γ ⊢ e₂ : R` (so the ends of a measure range have one origin, by subsumption their join). `lower(e) : R` and `upper(e) : R` when `Γ ⊢ e : range(R)`. `member(e, e') : boolean` when `Γ ⊢ e : R₁` and `Γ ⊢ e' : range(R₂)` with `R₁` and `R₂` the same scalar kind or measures of one family.

**Junctions.** `and(ē) : boolean` and `or(ē) : boolean` when every `eᵢ : boolean`.

**Choice.** `choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ) : T` when every `cᵢ : boolean` and every `eᵢ : T`, `e₀` included.

**Veto.** `veto_user(m) : T` and `veto_computation(m) : T` for every well-formed `T`.

**Veto probe.** `is_veto(e) : boolean` when `Γ ⊢ e : T` for some `T`.

**Lists.** `[e₁, …, eₙ] : list(T)` when every `eᵢ : T` (any `T` for `n = 0`). `e₁ ++ e₂ : list(T)` when both are `list(T)`.

**List operators.** Let `Γ ⊢ e : list(T)` and `Γ, y : T` the scope of the body. `esc_y` replaces every origin that mentions `y` by `several`.

- `map(e, y. e') : list(esc_y(T'))` when `Γ, y : T ⊢ e' : T'`.
- `filter(e, y. c) : list(T)`, `any(e, y. c) : boolean`, `all(e, y. c) : boolean` and `find(e, y. c) : T`, when `Γ, y : T ⊢ c : boolean`.
- `sort(e, y. e', d) : list(T)` when `Γ, y : T ⊢ e' : T'` with `T'` ordered.
- `min(e, y. e') : esc_y(T')` and `max(e, y. e') : esc_y(T')` when `Γ, y : T ⊢ e' : T'` with `T'` ordered.
- `sum(e, y. e', ζ)` and `avg(e, y. e', ζ)` when `Γ, y : T ⊢ e' : T'` and: `ζ = k` with `T' = scalar(k)`, type `scalar(k)`; `ζ = own(F, ω)` with `T' = measure(F, orig(ω))` and `orig(ω)` not mentioning `y`, type `measure(F, orig(ω))`; `ζ = loose(F)` with `T' = measure(F, o')`, type `measure(F, several)`.
- `product(e, y. e') : scalar(k)` when `Γ, y : T ⊢ e' : scalar(k)` with `k ∈ { number, ratio }`.
- `top(e, e') : list(T)` when `Γ ⊢ e' : scalar(number)`. `first(e) : T`, `last(e) : T`, `count(e) : scalar(number)`.

**Paths.** A path `π` is typed as the term it spells: `self : inst([D])`, `r` as a parameter, result or binder, and `π.l` as a projection.

### 6.4 Program well-formedness

A program is well typed when:

1. every declared type is well formed (4.3);
2. every family names an owner definition, every literal scale is greater than zero, and every scale term is typed `scalar(number)` in the scope of the owner;
3. every default term has its parameter's declared type, every predicate condition is typed `boolean` with `y` of the parameter's declared type, and every result body has its result's declared type;
4. every provider term of a definition has the declared type of its implicit, typed in the definition's scope;
5. every root binding term has the declared type of its implicit, typed in an empty scope: it reads no parameter, result or binder; the root binding `instant` belongs only to an implicit of type `scalar(date)`;
6. scopes and indices are as 6.1 requires.

### 6.5 Acceptance

A program is **accepted** when it is well typed (6.4) and ranked (6.2). Acceptance does not depend on any request: the ranking holds for requests of every depth.

The checker returns, for a rejected program, every violated premise, per term and per member. A cycle is reported with its members. Source spans and the presentation of errors belong to the front end (`SUGAR.md` 10).

## 7. Dynamic semantics

### 7.1 Frames, instances and thunks

- A **thunk** is a ready outcome, or a term with the frame it is evaluated in. Forcing a thunk gives the outcome of its term in its frame.
- An **instance** `inst(f, p, A, E)` has a definition `f`, a path `p`, its bound parameters `A` (each a thunk, or a literal `κ`), and the implicit bindings `E` it received: its application's bindings, as thunks in the caller's frame, before the caller's bindings.
- A **frame** `Φ = (i, E, B, p)` has an instance `i`, implicit bindings `E`, element bindings `B` and a path `p`. The **instance frame** of `i = inst(f, p, A, E)` is `(i, E_f ++ E, [], p)`, where `E_f` binds each provider `?g := e` of `f` to the thunk of `e` in the frame `(i, E, [], p)`.
- Lookups take the nearest binding: the first in `E`, the last in `B`.

Evaluation is a function of the frame and the term. Results are evaluated by need; an implementation may keep one outcome per frame and term.

### 7.2 The request and the root

A request names a root definition `f₀`, an instant `t` with an offset, and a finite map from keys to request values. A request value is one of: a boolean; a scalar; a magnitude `n` in a unit `u`; a range of two such values; a list of such values; or a row count `n`.

**Well-formed request (`ReqOK`).** The keys are distinct, the instant has an offset, and every key at an open parameter of an instance that evaluation can create carries a value of that parameter's shape:

- `boolean`: a boolean; `scalar(k)`: a scalar of kind `k`;
- `measure(F, o)`: a number `n` in a unit `u` of `F`, with `u` a literal unit when `o` is `·` or `several`;
- `range(R)`: two values of the shape of `R`, in either order;
- `list(T)` with `T` not an instance type: a list of values of the shape of `T`;
- `list(inst([d]))`: a row count;
- `inst(D̄)`: nothing: an instance is never provided.

A key that reaches no open parameter is not read. The front end validates requests (`SUGAR.md` 9). The theorems of section 12 assume `ReqOK`.

**The root.** The root instance is `inst(f₀, [], [], E₀)`, where `E₀` binds every implicit parameter: `instant` to the ready outcome `val(date(t))`, and a term `e` to the thunk of `e` in the root's provider frame `(inst(f₀, [], [], E₀), E₀, [], [])`. An application in a root binding term therefore has the path `[n]`, and the keys of its open parameters start with `n`. The root's results are evaluated in its instance frame.

### 7.3 Demand order

The order in which a term demands its subterms is part of the semantics: it determines which veto is reported and the demanded set (10.1). Every construct demands left to right unless its rule says otherwise. Every rule below maps the outcomes of the demanded subterms to the term's outcome; where a subterm vetoes and the rule does not say otherwise, the term has that veto.

### 7.4 Strict operators

A strict operator over operands `e₁ … eₙ` with a function `f` from their values to an outcome:

1. Demand `e₁ … eₙ` in order. Stop at the first operand whose outcome is a veto with a reason other than `missing`; the result is that veto.
2. Otherwise, if some operands are `veto(missing(Kᵢ))`, the result is `veto(missing(⋃ Kᵢ))`.
3. Otherwise the result is `f` of the values.

A missing operand does not stop the walk: a later veto with another reason takes precedence, because no data for the missing keys could produce a value. An operand after the stopping veto is not demanded.

Strict are: `prim`, `range`, `lower`, `upper`, `member`, `++`, `top`, and the element walks of `filter`, `sort`, `sum`, `avg`, `product`, `min`, `max` and of a refinement (7.8).

### 7.5 `and` and `or`

`and(e₁, …, eₙ)`:

1. Demand operands in order until the first `val(bool(false))`.
2. If some operand is `val(bool(false))`, the result is `val(bool(false))`.
3. Otherwise, if every operand is `val(bool(true))`, the result is `val(bool(true))`.
4. Otherwise the first operand in order that is not `val(bool(true))` decides: the result is its veto.

`or` is the dual, with `true` absorbing. `any(e, y. c)` is `or` and `all(e, y. c)` is `and` over the conditions of the elements, in list order.

### 7.6 `choose`

`choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ)` scans the branches from last to first, because the last true branch wins:

1. For `i = n` down to `1`, demand `cᵢ`:
   - `val(bool(true))`: the result is the outcome of `eᵢ`;
   - `val(bool(false))`: continue with `i - 1`;
   - `veto(r)`: the result is `veto(r)`.
2. If every condition is `val(bool(false))`, the result is the outcome of `e₀`.

The outcome is the selected term's outcome unchanged.

### 7.7 Veto and the veto probe

- `veto_user(m)` evaluates to `veto(user(m))`, and `veto_computation(m)` to `veto(computation(m))`.
- `is_veto(e)`: `val(bool(false))` if `e` is a value; `val(bool(true))` if `e` vetoes, for every reason including `missing`. The probe never vetoes.

### 7.8 Reading a parameter

A parameter `x : T := e_d refine φ` of `f`, read in instance `i = inst(f, p, A, E)` with instance frame `Φᵢ` and key `k = p ++ [x]`:

1. **Bound by an argument thunk** in `A`: force it; then refine with failure kind `computation`.
2. **Bound by a literal `κ`** in `A`: `n u` is the measure literal of 7.11 with owner `i`, `meas(n · s, F, i)` with `s` the scale of `u` for `i`; `n₁ u₁ … n₂ u₂` is the range construction (7.12) of two such literals. Then refine with failure kind `computation`.
3. **Unbound, provided** by the request at `k`: read the request value as the shape of `T` (below); then refine with failure kind `invalid_data(k, ·)`.
4. **Unbound, not provided, with a default term** (`[]` for a list type without one): evaluate `e_d` in `Φᵢ`; then refine with failure kind `computation`.
5. **Unbound, not provided, without a default**: `veto(missing({k}))`.

**Reading a request value** of shape `T`:

- a boolean or a scalar: the value, with a date or time without an offset placed in the request's offset (3.4);
- a magnitude `n u` for `measure(F, o)`: the owner `w` is none for `o ∈ { ·, several }`, `i` for `one(self)`, and the outcome of `π` in `Φᵢ` for `one(π)`, demanded once for the whole value; if `π` vetoes, that is the outcome. The value is `meas(n · s, F, w)` with `s` the scale of `u` in `w` (7.11);
- a range: both ends read with one owner, then ordered as range construction orders them (7.12);
- a list: each element read as the element shape, with one owner for all of them; the value is a list of ready thunks;
- a row count `n` for `list(inst([d]))`: `list(ℓ₁ … ℓₙ)` with `ℓⱼ` the ready value `inst(d, k ++ [j], [], E(Φᵢ))`, where `E(Φᵢ)` are the implicit bindings of `Φᵢ`.

**Refinement** of an outcome `o_v` by `φ = (y. c₁, m₁) … (y. cₙ, mₙ)` with failure kind `κ`: if `o_v` is a veto, the result is `o_v`. If `o_v = val(v)`, walk the predicates as a strict operator (7.4) whose operands are the checks `checkᵢ`: `cᵢ` evaluated in `Φᵢ` with `y` bound to the ready `val(v)`, where `val(bool(false))` becomes `veto(κ(mᵢ))`. The first non-missing veto stops the walk, missing vetoes accumulate, and when every check is `val(bool(true))` the result is `val(v)`.

### 7.9 Reads, projection and application

- A literal `c` evaluates to its value; a date or time without an offset is placed in the request's offset.
- A result `r` of the frame's instance `i`: the outcome of its body in the instance frame `Φᵢ`.
- An element binder `y`: force its thunk in `B`.
- `?g`: force the nearest binding of `g` in `E`.
- `e.l`: demand `e`. If it is `val(inst(j))`, the result is field `l` of `j`: a parameter read in `j` (7.8) or a result body in `j`'s instance frame.
- `f[n](x̄ = ē; z̄ = κ̄) with ?ḡ := ē'` in `Φ = (i, E, B, p)`: `val(inst(f, p ++ [n], A, E'))` at once, where `A` binds each `xᵢ` to the thunk of `eᵢ` in `Φ` and each `zⱼ` to `κⱼ`, and `E'` binds each `gₖ` to the thunk of `e'ₖ` in `Φ`, followed by `E`. Nothing is demanded.

### 7.10 Lists

- `[e₁, …, eₙ]` evaluates to `val(list(ℓ̄))` with `ℓᵢ` the thunk of `eᵢ` in the current frame. `e₁ ++ e₂` is strict and concatenates.

Every other list operator first demands its list `e`. If it is `val(list(ℓ₁ … ℓₙ))`, the element frame `Φⱼ` is the current frame with `y` bound to `ℓⱼ` and its path followed by `y` and `j`:

- `map(e, y. e')`: `val(list(ℓ'₁ … ℓ'ₙ))` with `ℓ'ⱼ` the thunk of `e'` in `Φⱼ`. No element is demanded.
- `filter(e, y. c)`: strict over the conditions `c` in `Φ₁ … Φₙ`; the result keeps the thunks `ℓⱼ` whose condition is true, in order.
- `sort(e, y. e', d)`: strict over the keys `e'` in `Φ₁ … Φₙ`; the result is the thunks ordered by the bases of their keys, ascending or descending, stable. Keys without an ordering give `computation("the values have no ordering")`.
- `find(e, y. c)`: for `j = 1 … n`, demand `c` in `Φⱼ`: `val(bool(true))` gives the outcome of forcing `ℓⱼ`; `val(bool(false))` continues; a veto is the result. When no element remains, `veto(computation("no element matches"))`.
- `any` and `all`: 7.5.
- `count(e)`: `val(num(n))`.
- `first(e)` and `last(e)`: force `ℓ₁`, respectively `ℓₙ`; `computation("the list is empty")` when `n = 0`.
- `top(e, e')`: strict over `e` and `e'`. If `e'` is `num(c)` with `c` a whole number of at least zero, the first `min(c, n)` thunks; otherwise `computation("the count is not a whole number")`.
- `sum(e, y. e', ζ)`: for `n = 0`, the zero of `ζ`: `num(0)` or `ratio(0)` for `ζ = k`; `meas(0, F, w)` for `ζ = own(F, ω)`, with `w` the owner of `ω` (7.11), demanding no scale; `meas(0, F, none)` for `ζ = loose(F)`. For `n > 0`: strict over the bodies `e'` in `Φ₁ … Φₙ`, then the primitive `add` over the bases in order; for `ζ = own(F, ω)` the result is `meas(q, F, w₁)` with `w₁` the owner of the first body value, for `ζ = loose(F)` it is `meas(q, F, none)`.
- `avg(e, y. e', ζ)`: `computation("the list is empty")` for `n = 0`; otherwise the sum as above divided by `n` with the primitive `div`, wrapped as the sum is.
- `product(e, y. e')`: `computation("the list is empty")` for `n = 0`; otherwise strict over the bodies, then the primitive `mul` in order.
- `min(e, y. e')` and `max(e, y. e')`: `computation("the list is empty")` for `n = 0`; otherwise strict over the bodies, then the body value with the least, respectively greatest, base, the first on ties, unchanged. Bodies without an ordering give `computation("the values have no ordering")`.

A primitive veto inside a fold (`add`, `div` or `mul` beyond the limit of exact arithmetic) is that primitive's veto.

### 7.11 Measures

**Owner of `ω`** in frame `Φ = (i, …)`: none for `none`; `i` for `self`; for a path `π`, demand `π`: its value `inst(w)` gives `w`, and a veto is the outcome of the whole term.

**Scale of unit `u` of `F` for owner `w`.** A literal unit: its literal `s`. A dynamic unit: the outcome of its scale term in the instance frame of `w`. A scale outcome `val(num(s))` with `s ≤ 0` gives `veto(computation("the scale of the unit is not positive"))`; a vetoing scale propagates.

- `lit(n, F, u, ω)`: the owner `w` of `ω`, then the scale `s` of `u` for `w`; the result is `meas(n · s, F, w)`, with the product by the primitive `mul`.
- `e as u`: demand `e`; for `val(meas(q, F, w))`, the scale `s` of `u` for `w`; the result is `meas(q, F, w)`. A literal `u` demands nothing more.
- `e in u`: as `e as u`; the result is `num(q / s)`, with the quotient by the primitive `div`.
- `prim(o, ē, ρ)`: for `ρ = fresh(G, ω)`, first the owner `w` of `ω`. Then strict over `ē`, applying the primitive `o` to the bases of the values. A primitive result `num(q)` is wrapped by `ρ`: `plain` returns the primitive's result; `keep(j)` gives `meas(q, F, wⱼ)` with `F` and `wⱼ` the family and owner of operand `j`; `loose(F)` gives `meas(q, F, none)`; `fresh(G, ω)` gives `meas(q, G, w)`.

`shift_duration(d, m)` adds the base magnitude of `m` in seconds to `d`, and `shift_calendar(d, m)` adds it in months (8.4). A shift backwards is a shift by a negative magnitude.

### 7.12 Ranges

- `range(e₁, e₂)`: strict over both. With values `v₁` and `v₂`: if `base(v₁)` is greater than `base(v₂)`, `range(v₂, v₁)`; if it is less or equal, `range(v₁, v₂)`; if they have no ordering, `computation("the values have no ordering")`. The ends are stored unchanged, owner included.
- `lower(e)` and `upper(e)`: strict over `e`; the stored end unchanged.
- `member(e, e')`: strict over both. With `x` and `range(lo, hi)`: `val(bool(base(lo) ≤ base(x) and base(x) < base(hi)))`; `computation("the values have no ordering")` when an ordering is missing.

## 8. Primitives

### 8.1 Interface and contract

The IR is defined and proven relative to a primitive interface:

- `apply(o, v̄)`: the primitive `o` on the base values `v̄`, giving `val(v)` or `computation(m)`;
- the ordering of two base values of one ordered kind, defined on numbers, ratios, dates, and times of equal offsets;
- equality on booleans and on scalars of one kind;
- placing a date or time without an offset in an offset;
- `zero(k)` for `k ∈ { number, ratio }`.

The **primitive contract** has two parts:

- **soundness**: every primitive applied to operands of the types the operator table (8.2) admits returns `val(v)` with `v` of the stated type, or `computation(m)`; the ordering is a total preorder on each ordered kind where it is defined; `add(zero(k), v) = val(v)` for `v` of kind `k`; the approximate functions equal the definition of 8.3;
- **flatness**: a primitive returns a boolean, a scalar, or a range of two scalars. It never returns a list, an instance or a measure, so a value a primitive builds holds no thunk.

### 8.2 Operator table

Operands are base values: a measure operand is read as `number` (7.11).

| `o` | operands | result |
|---|---|---|
| `add`, `sub`, `mod` | `(number, number)`, `(ratio, ratio)` | the operands' kind |
| `mul` | `(number, number)`, `(number, ratio)`, `(ratio, number)` | `number` |
| `mul` | `(ratio, ratio)` | `ratio` |
| `div` | `(number, number)`, `(number, ratio)` | `number` |
| `div` | `(ratio, number)`, `(ratio, ratio)` | `ratio` |
| `pow` | `(number, number)`, `(number, ratio)` | `number` |
| `pow` | `(ratio, number)`, `(ratio, ratio)` | `ratio` |
| `abs`, `round`, `floor`, `ceil` | `(k)` or `(k, k)` with a step, `k ∈ { number, ratio }` | `k` |
| `sqrt`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `log`, `exp` | `(number)` | `number` |
| `lt`, `le`, `gt`, `ge` | `(k, k)`, `k` ordered | `boolean` |
| `is` | `(boolean, boolean)`, `(k, k)` for every kind `k` | `boolean` |
| `not` | `(boolean)` | `boolean` |
| `to_number` | `(ratio)` | `number` |
| `to_ratio` | `(number)` | `ratio` |
| `to_time` | `(date)` | `time` |
| `text_length` | `(text)` | `number` |
| `shift_duration`, `shift_calendar` | `(date, number)` | `date` |
| `span_duration`, `span_calendar` | `(range(date))` | `number` |
| `calendar_year`, `calendar_month`, `calendar_week` | `(date)` | `range(date)` |

A product keeps the kind of the factor that is not a ratio, a quotient the kind of its numerator, and a power the kind of its base. A number plus or minus a ratio has no entry: it is ambiguous (`n * (100% + r)` or `n + n * r`). `shift_*` and `span_*` take measure operands only as the primitive table of 6.3 types them.

- **Rational arithmetic.** `add`, `sub`, `mul`, `div`, `mod` (floored) and `pow` with an integer exponent are exact in ℚ. A division by zero vetoes with `computation("division by zero")`. A result whose numerator or denominator has more than 32,768 bits vetoes with `computation("beyond the limit of exact arithmetic")`.
- **Rounding.** `round`, `floor` and `ceil` round to an integer, or with a step `s > 0` to a whole multiple of `s`; `round` takes an exact half away from zero. A step that is not greater than zero vetoes with `computation("the step is not positive")`. Exact in ℚ.
- **Approximate functions.** `sqrt` to `exp`, and `pow` with an exponent that is not an integer: 8.3.
- **Ordering and equality.** `lt`, `le`, `gt`, `ge` and `is` follow the ordering and the equality of 8.1. Two times with different offsets give `computation("the values have no ordering")` for an ordering operator; `is` on them is `false`.
- **Dates and times.** 8.4.

### 8.3 Approximate functions

The approximate functions are functions on ℚ defined by this section. The definition fixes every digit of every result.

**Value.** For a function `f`, an operand `x` and, for `pow`, an exponent `y`, let `f(x)` be the exact real value. The result is

1. `f(x)` itself when it is rational: `4 ^ (1/2)` is `2`, `(1/9) ^ (1/2)` is `1/3`, `(-8) ^ (1/3)` is `-2`;
2. otherwise `N / 10^28`, where `N` is the integer nearest to `f(x) · 10^28`. An exact half cannot occur, as a half is rational and `f(x)` is not.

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

The rational values listed for the transcendental functions are their only rational values at rational operands, so every other operand falls under case 2.

**Veto.** The result is `computation("outside the domain of the function")` when the operand is outside the domain above (`0 ^ y` with `y < 0` is `computation("division by zero")`), and `computation("beyond the limit of exact arithmetic")` when the result, exact or rounded, has a numerator or a denominator of more than 32,768 bits. Nothing else vetoes.

### 8.4 Dates and times

- `shift_duration(d, n)`: `d` moved by `n` seconds. A calendar day moved by a duration is the instant `n` seconds after the start of the day, in its offset.
- `shift_calendar(d, n)`: `d` moved by `n` months, with the day clamped to the last day of the target month; an instant keeps its time of day and offset. `n` must be a whole number, else `computation("the months are not a whole number")`.
- `span_duration(range(a, b))`: the seconds from `a` to `b`, exact. `span_calendar(range(a, b))`: the whole months from `a` to `b`, the greatest `n` with `shift_calendar(a, n) ≤ b`.
- `to_time(d)`: the time of day of `d` with its offset, `00:00` for a calendar day.
- `calendar_year(d)`, `calendar_month(d)`, `calendar_week(d)`: the calendar year, month or week containing `d`, in `d`'s offset, as the range from its first day to the first day of the next. Weeks are ISO 8601 weeks, starting on Monday.
- A result outside the representable dates (3.4) vetoes with `computation("the date is out of range")`.

## 9. Time

- `?now` is the current date of a calculation. The root binds it to the request's instant, and a provider may bind it for a scope (5.4).
- `?effective` is the version instant. The root binds it to the request's instant as well. The front end lowers the selection of a temporal version into a `choose` on comparisons of `?effective`, or of a pin, with the versions' dates, and binds `?effective` with an application provider where a pin requires it (`SUGAR.md` 7).
- A calculation over time is a fold over a list of applications of the versions, one per period, each with its own period and version, lowered by the front end (`SUGAR.md` 7). A period that the versions do not cover vetoes with `computation`. The IR has no separate operator for time.

## 10. Demanded set, open keys, asked keys and change points

### 10.1 Demanded set

`demanded(Φ, e)` is the sequence of term occurrences, each a frame and a term with its outcome, that evaluation demands under the order of section 7: the occurrence `(Φ, e)` followed by the demanded sets of the occurrences its construct demands, in order:

- a literal, a veto term, an application, a list literal and `map`: nothing further;
- a measure literal: the owner path, then the scale term in the owner's frame for a dynamic unit;
- a parameter: the argument thunk, the literal's scale, the request value's owner path and scale, or the default term; then, when that is a value, the predicate conditions the strict walk demands;
- a result, an element binder or an implicit read: the bound term in its frame, for a thunk that is not ready;
- a projection: the record, then the field;
- a strict operator (`prim`, `range`, `lower`, `upper`, `member`, `++`, `top`): the operands up to and including the first veto that is not `missing`; for `fresh(G, π)`, the owner path first;
- `e as u` and `e in u`: the operand, then, when it is a value, the scale;
- `and`, `or`: the operands up to and including the first absorbing value;
- `choose`: the conditions scanned from the last up to the first that is true or vetoes, then the selected body, or the default when every condition is false;
- `is_veto(e)`: `e`;
- a list operator: the list; then, when it is a value: for `filter`, `sort`, `sum`, `avg`, `product`, `min` and `max` the element terms up to and including the first veto that is not `missing`; for `any` and `all` up to the first absorbing value; for `find` the conditions up to the first true or veto, then the selected element; for `first` and `last` the selected element; for an empty `sum` with `own(F, π)` the owner path; for `count` nothing.

The open-key analysis may inspect occurrences that are not demanded, such as the body of a branch whose condition is not settled (10.2). Those inspections are not part of the demanded set.

The explanation of a result is exactly its demanded set, presented in surface terms by the front end. Nothing outside the demanded set is part of the explanation.

### 10.2 Analyses

An **analysis** of a term in a frame is a triple `(o, K, A)`: the outcome `o`, the open keys `K`, and the asked keys `A ⊆ K`. `A` is empty when `o` is a value. Write `mk(o, K, A)` for the analysis with `A` replaced by `∅` when `o` is a value.

- The **open keys** over-approximate the unprovided keys without a default whose provision may change the outcome. A term is **settled** when `K = ∅`: then no extension of the request with such keys changes its outcome (theorem 7).
- The **asked keys** over-approximate the open keys whose provision may turn a veto into a value. A term **can yield** when its outcome is a value or `A ≠ ∅`. `askOrOpen(a)` is `K` for a value and `A` for a veto. An analysis is **settled definitive** when it is settled and its outcome is a veto with a reason other than `missing`.

Both are over-approximations. `is_veto(a / b)` with `b = 0` provided has open keys `{a}`, yet it is `val(bool(true))` for every `a`; `a / b` with `b = 0` provided asks for `a`, yet no `a` yields a value. Their emptiness is what theorem 7 guarantees.

The combinators, used by the rules of 10.3:

- `settled(v) = (val(v), ∅, ∅)`; `fixed(r) = (veto(r), ∅, ∅)`.
- `strict(a₁ … aₙ, f) = mk(o, K, A)`: `o` by 7.4; `K = K₁ ∪ … ∪ K_{j-1}` with `aⱼ` the first settled definitive operand, or `K₁ ∪ … ∪ Kₙ` when there is none; `A = ∅` when some operand is settled definitive, else `askOrOpen(a₁) ∪ … ∪ askOrOpen(aₙ)`.
- `dependent(a, b)`, where `b` is computed from the value of `a`, and `b = a` when `a` vetoes: `mk(o_b, K_a ∪ K_b, A)` with `A = K_a ∪ A_b` when `a` is a value and `A = A_a` otherwise.
- `junction(β, a₁ … aₙ) = mk(o, K, K)`: `o` by 7.5 with `β` absorbing; `K = ∅` when some operand is settled with outcome `val(bool(β))`, else `K₁ ∪ … ∪ Kₙ`.
- `branch(c, b, d)`, for one condition `c` with body `b` and continuation `d`: when `c` is settled, `b` for `val(bool(true))`, `d` for `val(bool(false))`, `fixed(r)` for `veto(r)`; otherwise `mk(o, K_c ∪ K_b ∪ K_d, A)` with `o` by 7.6 and `A = K_c ∪ (A_b if b can yield) ∪ (A_d if d can yield)` when `b` or `d` can yield, else `∅`.
- `probe(a) = (val(bool(o_a is a veto)), K_a, ∅)`.

### 10.3 The analysis of every term

- A literal, an application, a list literal: `settled` of its value.
- `lit(n, F, u, ω)`: for `ω = π`, `dependent(π, scale)`, else the scale's analysis; `scale` is `strict` over the scale term's analysis in the owner's frame for a dynamic unit, `settled` for a literal unit, with the outcome of 7.11.
- A parameter, by the case of 7.8:
  1. an argument: `refine` of the argument thunk's analysis;
  2. a literal `κ`: `refine` of the literal's analysis in the instance;
  3. a request value: `refine` of its reading: `settled` for a boolean, a scalar or a row count; `dependent(π, strict(scales))` for a measure, range or list with owner path `π`, and `strict(scales)` otherwise;
  4. a default: `refine` of the default term's analysis;
  5. missing: `mk(veto(missing({k})), {k}, {k})`.

  `refine(a)` is `a` when `a` vetoes or `φ` is empty, and otherwise `dependent(a, strict(check₁ … checkₙ, ↦ val(v)))`, where `checkᵢ` is the analysis of `cᵢ`, except that a condition with outcome `val(bool(false))` and open keys `Kᵢ` becomes `(veto(κ(mᵢ)), Kᵢ, Kᵢ)`.
- A result, an element binder, an implicit read: the analysis of the bound term in its frame; `settled` of the outcome of a ready thunk.
- `e.l`: `dependent(e, field)`, the field's analysis in the instance's frame.
- `prim(o, ē, ρ)`: `strict(ē, f)`; for `fresh(G, π)`, `dependent(π, strict(ē, f))`.
- `e as u`, `e in u`: `dependent(e, scale)`.
- `range`, `lower`, `upper`, `member`, `++`, `top`: `strict` over the operands.
- `and(ē)`: `junction(false, ē)`; `or(ē)`: `junction(true, ē)`.
- `choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ)`: `branch(cₙ, eₙ, branch(cₙ₋₁, eₙ₋₁, … branch(c₁, e₁, e₀)))`.
- `veto_user(m)`, `veto_computation(m)`: `fixed` of its reason.
- `is_veto(e)`: `probe(e)`.
- A list operator: `dependent(e, rest)` with the list `e` and `rest` by operator, over the element frames:
  - `map`, `count`: `settled` of the value;
  - `filter`, `sort`, and `sum`, `avg`, `product`, `min`, `max` on a non-empty list: `strict` over the element terms;
  - `any`: `junction(true, …)`; `all`: `junction(false, …)`;
  - `find`: `branch(c₁, ℓ₁, branch(c₂, ℓ₂, … branch(cₙ, ℓₙ, fixed(computation("no element matches")))))`, with `ℓⱼ` the analysis of forcing the element;
  - `first`, `last`: the analysis of forcing the element, or `fixed(computation("the list is empty"))`;
  - an empty `sum`: the owner path's analysis with the zero as its value for `own(F, π)`, else `settled` of the zero; an empty `avg`, `product`, `min` or `max`: `fixed(computation("the list is empty"))`.

The open and asked keys of a term whose value is an instance or a list cover which instance or list it is. Its fields and elements are terms with analyses of their own.

A vetoed term reports its asked keys as missing data. They may differ from the keys of its `missing(K)` reason, and may be empty while `K` is not: for `choose(veto_user("a"); c ⇒ veto_user("b"))` with `c` unprovided, the outcome is `veto(missing({c}))` with open keys `{c}` and no asked keys, because no value of `c` yields a value.

### 10.4 Change points

The change points of an evaluation are the instants where its outcomes may change when only the root binding of `?effective` varies. For this query the root binds `?effective` to an instant `s` and `?now` to the request's instant; every other binding is the request's.

A term is **effective-independent** when its evaluation, inspections included, reads no binding of `?effective` that is the root binding. Two kinds of occurrence read the root binding of `?effective` in a way that changes only at known instants:

- a comparison `prim(o, [a, b], plain)` with `o ∈ { lt, le, gt, ge, is }`, one operand the read `?effective` of the root binding and the other effective-independent with value `d`: it changes at `d` for `ge` and `lt` with `?effective` on the left, right after `d` for `gt` and `le`, at both for `is`, and symmetrically with `?effective` on the right. Right after `d` is `d` plus one microsecond;
- a membership `member(?effective, r)` with `r` effective-independent with value `range(lo, hi)`: it changes at `lo` and at `hi`.

These instants are the **boundaries** of the occurrence. Every other read of the root binding of `?effective` is **continuous**.

The **sweep** over a period `[t₀, t₁)`: evaluate every root result at `s = t₀`, collecting the boundaries of every occurrence evaluated, demanded or inspected; if a continuous read was evaluated, the segmentation is refused. Otherwise the segment ends at `e`, the earliest boundary greater than `s`, or `t₁` when there is none. Repeat from `e` until `t₁`. A version selection lowered by the front end is a `choose` on comparisons of `?effective` (`SUGAR.md` 7), so it gives boundaries at the versions' dates. A boundary that comes from data needs no special case: `?effective >= start` with `start` provided splits at the provided date.

## 11. The front-end boundary

The IR is a checked format: the front end writes every annotation, and the static semantics only checks them. The front end decides:

- the declared types of every parameter, result and implicit parameter, origins included, inferring them in dependency order with the IR's own typing steps (a result read through its own row parameter takes its declared type);
- the owner `ω` of every measure literal and fresh result, the descriptor `ρ` of every primitive, `ζ` of every sum and average, and the literal arguments `κ` of every application;
- the application names, and so the request keys;
- the lowering of every surface construct, the static checks that are not part of the IR (dimensions, keyed lists, constant folding, versions coverage), request validation, and the presentation of errors, values and units (`SUGAR.md`).

A front-end check never replaces an IR rule: a program the front end emits is accepted or rejected by the IR alone, and the IR's checker accepts exactly the programs that section 6 accepts.

## 12. Theorems

Stated for an accepted program (6.5), a well-formed request (`ReqOK`, 7.2), and primitives that satisfy the primitive contract (8.1). The outcome of a term is the outcome of the fuel-indexed evaluation at the termination bound (theorem 2).

1. **Type soundness.** Every term of type `T` evaluates, in every frame evaluation creates, to `val(v)` with `v` of type `T`, or to `veto(r)` with `r` one of the four reasons of 3.2. Evaluation never gets stuck. Value typing includes the origin: `meas(q, F, w) : measure(F, o)` requires `w` none for `o = ·`, `w` the instance `π` evaluates to in the term's frame for `o = one(π)`, and for every origin `w` none or an instance of `owner(F)`, and none for a static `F`. Its corollaries:
   - a value of origin `one(π)` is owned by `π`'s instance; a value of origin `·` has no owner;
   - every scale evaluation demands (7.11) is evaluated in an instance of the family's owner, and a conversion reads its scale in the value's own owner, so a conversion to a dynamic unit always finds its scale;
   - every measure operand value of a `keep` result has the result's owner or no owner.
2. **Termination.** For every request there is a bound `B`, depending on the program and the request, such that evaluation with fuel `n ≥ B` gives the same analysis as with `B`, and never runs out of fuel at `B`. This follows from the ranking (6.2), the heights of definitions, first-order application (1.3) and the finiteness of the request (5.5).
3. **Determinism.** Evaluation and `demanded` are functions of the program, the request, the frame and the term.
4. **Veto provenance.** For every veto outcome `veto(r)` of a term, the demanded set of the term holds source occurrences, each one of the sites of 3.2 with the same reason, and `r` equals the source's reason, except that `missing` carries the union of the sources' keys. Every `missing(K)` has `K` non-empty, and every key in `K` is unprovided and belongs to a parameter without a default.
5. **Explanation faithfulness.** Every outcome attached to an occurrence of `demanded(Φ, e)` is the outcome evaluation gives that occurrence.
6. **Dimension soundness.** No evaluation adds, subtracts, orders, equates, ranges over, tests membership of, sums, averages, sorts, picks the least or greatest of, or converts measure values of different families. The two ends of every range of measures are of one family, and so are a value and the range it is tested against.
7. **Stability and intake.** Let `σ'` extend `σ` with values for keys that `σ` does not provide and whose parameters have no default (a list-typed parameter has the default `[]`), with `σ'` well formed.
   - If `open(Φ, e)` is empty under `σ`, `e` has the same outcome under `σ'`.
   - If `e` vetoes under `σ` and `ask(Φ, e)` is empty, `e` vetoes under `σ'`. A vetoed result that reports no missing data never needs more data.
8. **Sharing** is not a theorem of the IR. An instance value includes its path, and evaluation is a function of the frame and the term (1.6), so keeping one outcome per frame and term cannot change an outcome, open keys, asked keys or a demanded set. That an implementation's memoization is invisible is part of its proof against the evaluation of section 7.
9. **Change points.** If the evaluation of the root results at `?effective := s` reads no continuous `?effective` (10.4), and `e` is the earliest boundary greater than `s`, then for every `t` with `s ≤ t < e`, evaluation at `?effective := t` gives every root result the same outcome, open keys, asked keys and demanded set as at `s`.

## 13. Where it is implemented and proven

- `core/lean`: the Lean specification of this document (`LemmaCore`): its syntax, typing, ranking, evaluation, analyses and `demanded`, and theorems 1 to 7 and 9.
- `core/ir`: the Rust implementation of the IR (`lemma-ir`): the checker and the evaluator, written in the subset that Aeneas translates.
- `core/verified`: the proofs (`LemmaVerified`) that the Aeneas translation of `core/ir` refines `core/lean`: the checker accepts exactly the accepted programs, the evaluator equals the evaluation of section 7 and its explanation equals `demanded`, and its primitives satisfy the primitive contract of 8.1. The remaining assumptions are listed in `Axioms.lean`.
