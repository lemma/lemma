# Lemma IR

This document defines the intermediate representation (IR) of Lemma: its values, types, terms, static semantics and dynamic semantics, and the theorems that hold of them. It is the authority for the implementation of the IR and for the laws proven of it. Every rule is stated so that it can be transcribed into Lean as a law about the implementation.

The IR is designed from the semantics, not from the surface syntax. The surface language is lowered into it by a front end; `SUGAR.md` gives that lowering and the static errors the front end reports. This document stands alone: nothing in it depends on how a term was written in the surface.

## 1. Commitments

1. **A definition is a function** from parameters to an instance. The instance holds the values of its parameters and the results it computes.
2. **Only parameters can be provided.** A result is never an argument and never a request value. This holds by construction: an application binds parameters only, and a request reaches open parameters only.
3. **The IR is first-order.** Every application names its definition statically. Instances and lists are values. A definition is never a value.
4. **The IR is total.** Every accepted program evaluates every accepted request (7.2) to an answer, within the bound its plan carries (6.6). Two recursions are admitted, each well founded for its own reason: recursion over the rows of a request (5.5), and the pass-through of an implicit parameter over provider depth (6.2). There is no other recursion.
5. **Evaluation is deterministic.** The same program and the same request give the same outcome, open keys, asked keys and demanded set for every term.
6. **No identity beyond value.** An instance value is its definition, its path, its arguments with the frame they are evaluated in, and its implicit bindings. Evaluation is a function of the program, the request, the frame and the term. A frame is named by how it was made (7.1), so that it can be listed and referred to; two frames with the same contents give every term the same outcome and keys.
7. **One instant, no system clock.** A request has one instant, with its offset (7.2): data of the request, supplied whole. `?now` and `?effective` are implicit parameters (5.4) whose root binding is that instant (6.4). A provider may bind `?effective` for a scope; `?now` is fixed (5.1), so it is the request's instant everywhere.
8. **Acceptance is static, evaluation cannot fail.** The static semantics (6) decides acceptance without evaluating any term. An accepted program evaluates, for every accepted request (7.2), every term it reaches to a value or a veto. A state that no rule covers is a failure of the evaluating function, not a result, and theorem 1 excludes it.

## 2. Notation

- `ℚ` is the set of exact rationals.
- `x̄` is a finite sequence `x₁ … xₙ`, in order. `[e₁, …, eₙ]` is a list.
- `?g` is an implicit parameter. `y. e` binds the element binder `y` in `e`.
- `Γ ⊢ e : T` is the typing judgment (6.3). `P, σ, Φ ⊢ e ⇓ out` is the evaluation judgment: in program `P` under request `σ`, term `e` in frame `Φ` has outcome `out` (7.1). `open(Φ, e)` and `ask(Φ, e)` are its open and asked keys (10). The program, the request and the frame are omitted where they are clear.
- Labels are the names of parameters, results, binders and applications. They are drawn from a table of the program; two labels are equal when they are the same entry.
- Metavariables: `out` is an outcome, `o` an origin, `op` a primitive operator, `m` a message, `κ` a literal argument, `kd` a family kind, `fk` a refinement failure kind, `vk` a veto kind and `dir` a sort direction.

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
    | list(ℓ̄)                    ordered elements, each a thunk (7.1); none of them a list
    | inst(i)                    an instance (7.1)
    | index((i, k̄)̄)              entries: instances, each with a key
```

A **key** is a sequence of parts. A part is a boolean, a text, a scalar, or a range of two scalars: the base of a value below, and of each end of a range. An index holds keys, not the fields they were made of, so no part has an owner.

`s` is a finite sequence of Unicode code points, surrogates excluded: no literal and no request value holds another.

`num`, `ratio`, `text`, `date` and `time` are the **scalars**. A scalar's kind is `number`, `ratio`, `text`, `date` or `time`.

A value carries no display unit. A ratio is a rational; a measure is a base magnitude with its owner. Which units a response shows a value in is not part of the IR (`SUGAR.md` 9).

The **base** of a value is what the primitives and the orderings read: `base(meas(q, F, w)) = num(q)`, and `base(v) = v` for every other value.

A range is built only by range construction (7.12), by reading a request value (7.8), and by a primitive that returns a range (8.2). All three store the ends with `base(v_lo) ≤ base(v_hi)`: the first two by their rules, the third by the primitive contract (8.1). That invariant is a lemma about these three sources (section 12, range order), not part of typing.

A list or an instance is a value even when some of its elements or fields are not: an instance whose result vetoes is still an instance. Elements and fields are evaluated by need.

Every `meas(q, F, w)` satisfies: `w` is none, or an instance of an owner of `F`; and `w` is none when `F` is static (3.3).

### 3.2 Outcomes and reasons

Every term evaluates to an outcome:

```
out ::= val(v) | veto(r)
r   ::= missing(K)               K a non-empty set of request keys
      | computation(m)
      | invalid_data(k, m)       k a request key
      | user(m)
```

`m` is a message, a text. Every veto has exactly one of these reasons, and each reason has a fixed set of sources:

- `missing(K)`: the place of the request value of an open, required parameter (5.1) that the request does not provide (7.8). `K` is the set of the keys of such parameters that the outcome depends on; strict operators merge them (7.4).
- `computation(m)`, from exactly these sites, each an occurrence of the form named, with its message:
  - a primitive returns `computation(m)` (8), with the primitive's message: an occurrence of `prim`, of `lit` and of `e in u` (the product and the quotient by a scale, 7.11), of `sum` and `product` (their folds, 7.10), or the place of a request value, which it sizes (7.8);
  - a unit scale that is not greater than zero (7.11), "the scale of the unit is not positive": an occurrence of `lit`, `e in u`, or the place of a request value;
  - two values that have no ordering (3.4), "the values have no ordering": an occurrence of `range`, `member`, `sort`, `unique`, `index` or `lookup` (7.10, 7.12), or the place of a request value that is a range (7.8);
  - "the list is empty": an occurrence of `product`, `first` or `last` of an empty list (7.10);
  - "the count is not a whole number": an occurrence of `top` with a count that is not a whole number of at least zero (7.10);
  - "no element matches": an occurrence of `find` with no matching element, or of `lookup` with no matching entry (7.10);
  - "the key contains no value": an occurrence of `entry` with a range that contains no value (7.10);
  - "duplicate key": an occurrence of `index` with entries that are not distinct (7.10);
  - the predicate's message: an occurrence of a parameter read whose refinement predicate is false for a value bound by an argument, a literal argument, a default term or the empty-list reading (7.8);
  - its message `m`: an occurrence of the term `veto(computation, m, T)` (7.7).
- `invalid_data(k, m)`: an occurrence of a parameter read whose refinement predicate is false for the value the request provides at key `k` (7.8), with the predicate's message.
- `user(m)`: an occurrence of the term `veto(user, m, T)` (7.7).

An accepted request (7.2) is a hypothesis of the theorems, not a veto: a request that does not fit the program or its limits is rejected before evaluation.

Every veto, missing data included, is caught by `is_veto` (7.7). A term that catches a veto has handled it.

Whether more data could change an outcome is not part of the outcome. The analysis of 10.3 computes two sets of keys beside it:

- the **open keys**, which over-approximate the unprovided request keys of required parameters whose provision may change the outcome;
- the **asked keys**, which over-approximate the open keys whose provision may turn a veto into a value.

Their emptiness is what theorem 7 guarantees: no open key means no such provision changes the outcome, and no asked key on a veto means none turns it into a value.

A term whose outcome is a value has no asked keys, even when its value depends on the absence of a key: `choose(price * quantity; is_veto(price) ⇒ 0)` with `price` unprovided is a value with open keys `{price}` and no asked keys.

### 3.3 Families, owners and origins

A **measure family** `F` has a kind `kind(F) ∈ { plain, duration, calendar }` and a list of units with distinct names. Each unit `u` has a scale: the number of base units in one `u`. A **literal unit** has one scale, a literal in `ℚ` greater than zero. A **dynamic unit** has a non-empty set of **declarers**, definitions that each give it a scale term, evaluated per instance of that declarer. The **owners** of `F`, `owners(F)`, are the declarers of its dynamic units. A family with a dynamic unit is **dynamic**; otherwise it is **static**. The base unit of a `duration` family is the second, and of a `calendar` family the month.

A family is what the front end forms from the lineage of one surface declaration across versions and extensions (section 11, `SUGAR.md` 7). The IR takes every unit of a family as interconvertible through the family's base. That all its scales measure from one base is a static condition on the program, which the front end checks: a unit name has one literal scale in every declaration of the lineage, or is dynamic in all of them, and two declarations linked across versions share a literal unit. A dynamic scale is evaluated per instance: in the value's owner, with the scale term of the owner's definition.

A measure value `meas(q, F, w)` carries its owner `w`: the instance of an owner of `F` whose scales size the value. The scale of a dynamic unit `u` for the value is the outcome, in `w`, of the scale term that the definition of `w` gives `u`. Scales are demanded lazily: only a measure literal, `e in u` and the sizing of a request value demand one (7.8, 7.11). A value read from an instance keeps the owner it has there, so a value read from a row keeps that row's scales.

Which instance sizes the values of a term is static. A measure type records it as the **origin** (`measure(F, U, o)`, 4.1), beside the set `U` of the units the type makes available:

```
o ::= ·                          no instance is needed: the value has no owner
    | one(π : D̄)                 every value is sized by the instance π evaluates to,
                                 an instance of one of the definitions D̄
    | several                    no static claim on the owner
π ::= self | r | π.l⟨D̄⟩          r a parameter, a result or an element binder of the
                                 current scope, l a field label with its definition set D̄
```

A path is spelled by a term: `r` is a read and each `.l⟨D̄⟩` is a projection (5.2), and `self` is a term too. In a type a path is written as its root and its labels, so that two paths are compared without a term. `one(π)` is written for `one(π : D̄)` where `D̄` does not matter.

- `·`: the family is static, or the value is a base magnitude with no owner (an ownerless literal in a literal unit, an ownerless fresh result). Its magnitude does not depend on any scale.
- `one(π : D̄)`: the value's owner is the instance the path `π` evaluates to in the term's frame, an instance of one of the definitions `D̄`. `self` is the instance of the frame.
- `several`: the values may have different owners, or none. A value of origin `several` keeps the owner it has: a selection (`choose`, `find`, `first`, `last`, `lower`, `upper`, a list literal, `++`, `map`, `filter`, `sort`, `top`) returns the selected value unchanged. A value of origin `several` has no owner only when it comes from a computation across origins (`prim` with `loose`, `sum` with `loose`), from a request value read at origin `several` (7.8), or from a value of origin `·` typed at `several` by subsumption (4.2).

Two origins are equal when they are the same path: the same root and the same labels. The definition sets do not take part in this equality; `one(π : D̄) ≼ one(π : D̄')` when `D̄ ⊆ D̄'`. `e in u` with `u` dynamic needs one known owner, so it is typed only at origin `one(π)` (6.3). Both `·` and `several` block it. An accepted program never demands a scale in an instance that is not the value's owner.

### 3.4 Dates, times and offsets

A date is a calendar day (`2025-03-01`) or an instant (`2025-03-01T10:00`). A time is a time of day (`09:00`). Each may be written with an offset from UTC (`+01:00`, `Z`) or without one.

- **The request's instant carries an offset, the request's offset** (7.2). An instant that a request gives without one is in UTC (`SUGAR.md` 9).
- **A date or a time written without an offset is placed in the request's offset.** This holds wherever it comes from: a literal, a provided value or a term of the front end's lowering. A date or time written with an offset keeps it.
- Instants have a resolution of one microsecond.
- An offset is a whole number of minutes, less than 24 hours either way.
- The representable dates are those of the years 0001 to 9999. A primitive whose result is outside them vetoes with `computation`.

**Dates are ordered as instants.** A calendar day is the instant its day starts in its offset. The order on dates is a total preorder. **Two dates are equal when each is at or before the other**: equality on dates is equality of instants, so a calendar day equals the instant its day starts, and two instants with different offsets are equal when they are the same instant.

**Times are ordered when their offsets are equal**; two times with different offsets have no ordering, and a construct that needs their order vetoes with `computation` ("the values have no ordering"). Two times are equal when their offsets are equal and their times of day are equal; two times with different offsets are not equal.

**A date keeps the form it is written in.** A calendar day is ordered as 00:00 of that day and stays a day, also when it is moved by months; moved by a duration it is an instant (8.4). An instant keeps its time and its offset.

An offset is fixed. A date that follows daylight saving time needs a named zone (`SUGAR.md` gap G13).

## 4. Types

### 4.1 Types

```
k ::= number | ratio | text | date | time                 scalar kinds
R ::= scalar(k) | measure(F, U, o)                         k ∈ { number, ratio, date, time }
E ::= boolean | scalar(k) | measure(F, U, o) | range(R) | inst(D̄) | row(D) | index(D̄, P̄, n)
T ::= E | list(E, n)                                       n a natural number
P ::= h | range(h)                                         h ::= boolean | k | F, the type of a part of a key
```

- `measure(F, U, o)` is a measure of family `F` with origin `o` (3.3) that makes the units `U` available, a non-empty set of units of `F`: a value of the type is written (7.11), read with `e in u` (7.11) and requested (7.2) in the units of `U`, a dynamic unit of `U` only at origin `one(π)`.
- `range(R)` is a range whose ends have type `R`. A range of a measure family carries one unit set and one origin for both ends.
- `inst(D̄)` is an instance of one of the definitions `D̄`, a non-empty set. A selection among applications of different definitions (for example of the temporal versions of a spec) has the type `inst` of all of them, and a field read through it has a common type of the field's types in them (6.3, projection).
- `list(E, n)` is a list of at most `n` elements of type `E`. An element is not a list. The length is part of the type, and the bound (6.6) starts from it: the front end writes it, for a list that a request gives from the limit on its rows and elements.
- `row(D)` is a row of the instance of the scope's frame: an instance of `D` that a row parameter of that instance (5.5) holds. It is the type that admits recursion over rows (6.2).
- `index(D̄, P̄, n)` is an index of at most `n` entries: instances of the definitions `D̄`, by keys whose parts have the types `P̄`. `F` stands for the bases of measures of family `F`, of any owner: keys of one family match by their base magnitudes.
- There is no function type and no record type: a field is read by projection on an instance type (6.3).

The **ordered types** are `scalar(number)`, `scalar(ratio)`, `scalar(date)`, `scalar(time)` and `measure(F, U, o)`. A measure is ordered by its base magnitude.

### 4.2 Subsumption

Origins are ordered by `o ≼ o` and `o ≼ several`. In particular `·` and `one(π)` are not related: a value of origin `·` has no owner, and a value of origin `one(π)` has the owner `π` evaluates to. A `·` operand still fits a `keep` at origin `one(π)` (6.3): it needs no instance, so it cannot disagree with `π`'s scales. That is a premise of the `keep` rows, not a subsumption. It meets the result at a shared literal unit, as a value without a known owner does everywhere.

Unit sets are ordered by inclusion, reversed: a type that makes more units available is more specific, and subsumption forgets units. A typing judgment holds only for a well-formed type (6.3), so a type reached by subsumption has a non-empty unit set, holding a literal unit at `·` or `several` (4.3); a common type below is a well-formed one.

Subsumption `T ≼ T'` is the least relation with:

- `T ≼ T`;
- `measure(F, U, o) ≼ measure(F, U', o')` when `U' ⊆ U` and `o ≼ o'`, and `range(measure(F, U, o)) ≼ range(measure(F, U', o'))` likewise;
- `list(E, n) ≼ list(E', n')` when `E ≼ E'` and `n ≤ n'`;
- `inst(D̄) ≼ inst(D̄')` when `D̄ ⊆ D̄'`, and `row(D) ≼ inst(D̄)` when `D ∈ D̄`;
- `index(D̄, P̄, n) ≼ index(D̄', P̄, n')` when `D̄ ⊆ D̄'` and `n ≤ n'`.

A construct that needs one type for several terms (the branches of a `choose`, the elements of a list literal, the operands of `++`, the ends of a range) types them at a common type by subsumption: terms of different origins meet at `several`, and measure types of one family meet at their shared units. `measure(F, U₁, o₁)` and `measure(F, U₂, o₂)` have a common type exactly when `U₁ ∩ U₂` is not empty and, when `o` is `·` or `several`, holds a literal unit, and the least one is `measure(F, U₁ ∩ U₂, o)`, with `o` their origin when `o₁ = o₂` and `several` otherwise. Measure types with no shared unit, or at `·` or `several` with no shared literal unit, have no common type, and neither have measure types of different families: a construct that needs one type for them is not typed. A `·` term and a `one(π)` term therefore meet at `several`, never at `one(π)`, and soundness requires it: a value at `one(π)` has the owner `π` evaluates to (7.13), a `·` value has none, and `e in u` with a dynamic `u` at `one(π)` reads the scale in that owner.

### 4.3 Well-formed types

A type is well formed in a scope `Γ` (6.3) when:

- every `measure(F, U, o)` names a family `F` of the program and a non-empty set `U` of units of `F`, and `U` holds a literal unit when `o` is `·` or `several`: a value without a known owner is written, read and requested only in a literal unit (3.3, 7.2);
- every `inst(D̄)` names a non-empty set `D̄` of definitions of the program;
- `row(D)` occurs only when `D` is the definition of `Γ`;
- every `index(D̄, P̄, n)` names a non-empty set `D̄` of definitions and families of the program, and only the last of `P̄` is a range: entries with one key but for a range are then in one order;
- `one(π : D̄)` occurs in `measure(F, U, o)` only at a dynamic family `F`, only when the root of `π` is a field or a binder of the scope, or `self` in the scope of a definition, and only for a non-empty set `D̄` of owners of `F` each of which declares every dynamic unit of `U`. That the instance of `π` is of one of `D̄` is checked where a value gets its owner (6.3).

The declared type of every parameter, result and implicit parameter is well formed, under lists and ranges too. That of a parameter has no `row(D)` except as the type `list(row(D), n)` of a row parameter (5.5). The declared type of an implicit parameter has, under lists and ranges too, no `row(D)` and no origin `one(π)`: it is read in frames of every instance.

### 4.4 Refinements

A parameter carries a refinement: an ordered list of predicates `(y. c, m)`, with `c` a boolean term over the binder `y`, which stands for the parameter's value, and `m` the predicate's message. A predicate holds when `c` evaluates to `val(bool(true))`. Refinements are checked when the parameter is read (7.8). They never affect typing: the static type of a refined parameter is its declared type.

### 4.5 What types do not carry

Dimensions are not part of the IR. A product, quotient or power of measures is either a plain base magnitude (a number) or a fresh measure of a family the term names (6.3). Intermediate results of a multi-operation calculation are plain base magnitudes. Choosing the target family, checking dimensions and choosing a family's base so that base magnitudes agree across families of one dimension are front-end obligations (`SUGAR.md` 6). The IR rejects only a family that is not in the program.

## 5. Programs and terms

### 5.1 Programs

```
program  ::= (def̄, families, implicits, f₀)            f₀ the root definition
def      ::= def D (p̄; r̄) with ?g₁ := e₁, …, ?gₘ := eₘ
p        ::= x : T [:= e] refine φ                   parameter, optional default term
r        ::= l : T = e                               result
family   ::= F : kind kd, units u₁ = s₁, …, uₙ = sₙ             distinct names uᵢ
s        ::= q | D₁ ↦ e₁, …, Dₘ ↦ eₘ                       q ∈ ℚ a literal scale; or m ≥ 1 declarers
                                                            Dⱼ, each with a scale term eⱼ of Dⱼ
implicit ::= ?g : T, root binding e
```

- Definition names are unique, and so are the labels of the parameters and results of one definition.
- Definitions are listed so that an application is of a definition listed before the one it occurs in (6.2).
- A request value is read by its parameter only (7.8): no other term has its place as a part.
- The names of the applications in the terms of one definition are distinct, and so are those of the applications in the root binding terms, which also differ from those in the terms of `f₀`. Definitions share no terms.
- A parameter's default term and its predicates may read the definition's parameters and results.
- A parameter is **required** when it has no default term and its type is not a list type. An open parameter that is not required never vetoes with `missing`: without a request value it reads its default term, or the empty list when it has a list type and no default term (7.8). The empty list is not a default term.
- A result's body may read the definition's parameters and results. The dependency relation must be well founded (6.2).
- The provider bindings `?gⱼ := eⱼ` of a definition are distinct implicits. They bind for the definition's own terms and for every application made from them (5.4).
- An implicit parameter has a declared type and a root binding, a term evaluated at the root (7.2). That of `?now` and of `?effective` is the term `instant`. It may be **fixed**: then no provider binds it (6.1), and every read of it is of its root binding. `?now` is fixed.

### 5.2 Terms

```
ω   ::= none | π                                owner of a literal or a fresh result
ρ   ::= plain | keep(j) | fresh(G, ω)           result of a primitive (7.11); loose(F) is fresh(F, none)
ζ   ::= k | own(F, ω) | loose(F)                result of a sum, k ∈ { number, ratio }
κ   ::= lit | range(lit₁, lit₂)                  a literal argument: a term of the definition applied
vk  ::= user | computation                      kind of a veto term
dir ::= asc | desc                              direction of a sort

e ::= c                                         scalar or boolean literal
    | lit(n, F, u, ω)                           measure literal: magnitude n ∈ ℚ in unit u of F
    | self                                      the instance of the frame
    | x | r | y                                 parameter, result or element binder
    | ?g                                        implicit read
    | instant                                   the request's instant
    | e.l⟨D̄⟩ : T                                projection of field l; D̄ the definitions
                                                the operand may be an instance of
    | f[n](x̄ = ē; z̄ = κ̄) with ?ḡ := ē'           application named n
    | prim(op, ē, ρ)                            primitive op (8) on the bases of the operands
    | e in u                                    magnitude in unit u
    | range(e₁, e₂) | lower(e) | upper(e) | member(e, e')
    | and(ē) | or(ē)
    | choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ) : T         default e₀, branches in order, the last true wins
    | veto(vk, m, T)                                T the type it stands for
    | is_veto(e)
    | [e₁, …, eₙ] | e₁ ++ e₂
    | map(e, y. e') | filter(e, y. c) | sort(e, y. e', dir) | find(e, y. c)
    | any(e, y. c) | all(e, y. c)
    | sum(e, y. e', ζ) | product(e, y. e')
    | top(e, e') | first(e) | last(e)
    | entry(e, ē) | unique(e, y. e') | index(e, y. e') | lookup(e, ē)
```

`op(ē)` abbreviates `prim(op, ē, plain)`. In `prim(op, ē, keep(j))`, `j` is the position of an operand (from 1). Name resolution is complete before the IR: every name is a parameter, a result or a binder of the scope, or a label. `e.l` stands for `e.l⟨D̄⟩` where the set `D̄` does not matter; the front end writes `D̄` on every projection (11). The count, the least, the greatest and the average of a list are not IR terms: the front end lowers the count to `sum(e, y. 1, number)` and the others to `sort`, `first`, `sum` and `choose` (`SUGAR.md` 6.5). A conversion `e as u` within one family is not an IR term either: a value carries no unit (3.1), so the front end lowers it to the operand (`SUGAR.md` 6.3).

`find` has a term `y` of its body's scope, the read of its binder: the element it gives is the outcome of that term in the frame of the element. `own(F, none)` and `loose(F)` evaluate alike; they differ in the type of the sum.

`member(e, e')` stays an IR term although `and(ge(e, lower(e')), lt(e, upper(e')))` has its outcome: it demands each operand once, and as a strict operator (10.3) its asked keys are those of its operands, where a junction asks for all its open keys.

### 5.3 Application and instances

`f[n](x̄ = ē; z̄ = κ̄) with ?ḡ := ē'` makes an instance of `f`:

- It binds the parameters `x̄` to the terms `ē` of the caller's scope, and the parameters `z̄` to the literal arguments `κ̄`, measure literals that are terms of `f`'s own scope: they are evaluated in the new instance's frame, so the instance that sizes them is one the new instance knows. A bound parameter is **sealed**: no request key reaches it.
- The parameters it leaves unbound are **open**: each receives its request value, its default term, the empty list, or a missing-data veto (7.8).
- The bindings `?ḡ := ē'` are terms of the caller's scope, evaluated in the caller's frame. They bind for the new instance and everything below it, and `f`'s own providers bind inside them (5.4).
- Its instance's **path** is the path of the instance of the frame that evaluates the application, followed by `n`. A path is a sequence of segments, each a label or a position; a label is never equal to a position. No application occurs in the body of a list operator (6.1), so every application is evaluated in the frame of an instance or in the root's provider frame. The request key of an open parameter `x` of an instance is the instance's path followed by `x`. Two applications with different names make instances with different paths, so their open parameters have different keys.

An argument that reads, directly or through other members, the parameter it binds is a cycle (6.2), except in the pass-through form of 6.2. The ranking has one node per parameter of a definition, not per instance, so this holds also when the read goes through another instance of the same definition.

### 5.4 Implicit parameters and providers

`?g` reads the nearest binding of `g` in the dynamic scope:

- the root binds every implicit parameter of the program (7.2);
- an application's bindings `with ?g := e` bind `g` for the instance it makes and everything below it, at any depth, including list elements and request rows;
- a definition's provider `with ?g := e` binds `g` for the definition's own terms and everything below them. It is evaluated in the instance's frame with the bindings the instance received, so it may read the instance's parameters and results. A read of `?g` inside it reads the outer binding of `g`. One that the provider term itself reads is a cycle; in an argument of an application there, the ranking decides (6.2), which admits the pass-through form;
- inside an instance, the definition's providers are nearer than the application's bindings, and those are nearer than the caller's.

### 5.5 Recursion over rows

A parameter `x` of a definition `D` whose declared type is `list(row(D), n)` is a **row parameter**. It has no default term and no application binds it (6.3). Its value is the list of the request rows for its key, or the empty list when the request gives none (7.8): instances of `D` one level down the request. A result of `D` may read fields of the elements of `x`, its own included. This is one of the two recursions of 1.4: it terminates because a request has finitely many rows, and a row instance has rows only where the request gives them.

## 6. Static semantics

The static semantics accepts or rejects a program. It evaluates no term.

### 6.1 Scope

Every name in a term is a parameter or a result of the enclosing definition, an element binder in scope, an implicit parameter, a field label, a definition, a family or a unit of a family. Every index is in range: an application binds distinct parameters of its definition, its providers bind distinct implicits, and a definition's providers bind distinct implicits; none of them binds a fixed implicit (5.1). Premises of scope are too: `keep(j)` names an operand; `self` and the list operators with a body occur only in the scope of a definition, and `instant` only in the root scope; a literal argument is a measure literal or a range of two, of the scope of the definition applied; an application in the terms of a definition is of one listed before it. Within a definition, the binders of list operators have pairwise distinct labels, and each differs from the binders of its predicates. A binder needs no distinctness from the labels of the parameters and results: a parameter read, a result read and a binder read are different terms (5.2), and so are the roots of paths. So no binder shadows another, and no origin typed against one binder is read against another. No application occurs in the body of a list operator (the `e'` or `c` of `y. e'` or `y. c`); its list operand may hold applications.

### 6.2 The ranking

The ranking is stated over the program alone: the reads of a projection are fixed by the definition set it carries (5.2), so they do not depend on a typing derivation.

The dependency graph has a node per parameter and per result of every definition, a node per implicit parameter, and a node per dynamic unit of every family. Its edges are the reads of each node's terms:

- of a parameter: its default term, its predicates, the path of its declared origin when its type contains `measure(F, U, one(π))`, and every dynamic unit of every unit set at an origin `one(π)` in its type (a request value and a literal argument are sized with them only there, 7.2, 7.8);
- of a result: its body;
- of an implicit `?g`: its root binding term and every provider term that binds `g`, in a definition or in an application;
- of a dynamic unit: its scale terms, one per declarer.

A term reads: the node of a parameter or result it names; the node of `?g` for `?g`; for `e.l⟨D̄⟩`, the node of field `l` of every definition in `D̄`; for `lit(n, F, u, ω)` and `e in u` with `u` dynamic, the node of `u`; for `lit(…, ω)`, `prim(…, fresh(G, ω))` and `sum(…, own(F, ω))` with `ω = r.l̄`, the reads of the term `r.l̄`; and whatever its subterms read. An application's arguments and providers are not read by the term that contains the application, because an application demands nothing (7.9): the edges of an argument `xᵢ = eᵢ` of an application of `f` go from `f`'s parameter `xᵢ` to the reads of `eᵢ`, and those of a provider binding `?g := e'` from `?g` to the reads of `e'`.

That there is no cycle is shown by a **ranking**, which is no part of the program: it is evidence that the front end gives with it. It has a **rank** and a **layer** for every term, a rank for every implicit, a rank for every dynamic unit, and a rank and a layer for every variable of a scope, which what the variable is bound to is below. The rank of a parameter is that of its place. A term `e` is **below** a term `e'` of the same definition when its rank is lower, or the ranks are equal and its layer is lower. The program is **ranked** when:

- every part of a term is below it, and so are, for a read of a parameter or a result, the term of that field; for a parameter, its predicate conditions; for a list operator, its body;
- a dynamic unit has a higher rank than each of its scale terms; and a lower one than every `lit` and `e in u` that names it, and than the place of the request value of a parameter whose type has it at an origin `one(π)`. The term that spells an owner `ω` is a part of the term that has it, and the one that spells the path of a declared origin is below the place of the request value;
- what is read in another instance has a lower rank: for a projection, the term of the field in every definition of `D̄`; for `?g`, the implicit `g`, which has a higher rank than its root binding term and than every provider term that binds it; for a parameter `x`, the terms that bind `x` in the applications of its definition;
- **recursion over rows**: for a projection `t.l` with `t` of type `row(D)`, the term of the field has a rank that is not higher;
- **pass-through of an implicit**: in the provider terms of a definition, outside the bodies of list operators, a projection `?g.l`, where the ranking has that every binding of `g` (its root binding and all providers of it) is an application, which is checked of every binding, may be of a field with a rank that is not higher; and an argument of an application there may have a rank that is not higher than that of the parameter. That `?g` is the outer binding, one provider level up, and the chain of such reads ends at the root binding;
- **elements**: the value of a list term holds elements that are places (7.1); a read of an element binder `y` evaluates one of them. The binder of a list operator is not below the list operand. The binder of a predicate of a parameter `x` has at least the rank of `x`; the default term of `x`, the place of its request value and the terms that bind it have a lower rank than `x`. A scope inside another has all its variables, with levels that are no lower.

Every place is then evaluated from places that are lower in one order: by rank, then by depth among providers, then by the instance, a row being lower than the instance that holds it, then by layer. So no place is begun twice, and evaluation ends.

Separately, the definitions are listed so that an application in the terms of a definition `D` (its default terms, predicates, result bodies, provider terms, and the scale terms `D` declares, as in 7.2) is of a definition listed before `D`.

This is the only cycle check. Reference cycles between data, between rules, through rows, scales, origins and providers are all cycles of this graph.

### 6.3 Typing

`Γ` is a scope: the current definition `D` and the types of the element binders in scope, or the **root scope** `Γ_root`, which has no definition and no binders and is the scope of a root binding term (6.4). No rule types `self` in `Γ_root`, so no path is typed there. Every judgment `Γ ⊢ e : T` holds only for a type `T` well formed in `Γ` (4.3): a rule below applies only when the type it gives is well formed. So a result of origin `several` or `·` whose unit set holds no literal unit is not typed. The rules, one per term:

**One type.** Every term has at most one type: `veto`, `choose`, a projection and a list literal carry the type they have, which the front end writes (11). Where a rule below needs a term of a type `T` and names no other relation, a term of a type `T' ≼ T` serves (written `Γ ⊢ e ≼ T`); no types are joined. The operands of a primitive are read at their own types.

**Literal.** `c : boolean` or `c : scalar(k)` for its kind.

**Measure literal.** `lit(n, F, u, ω) : measure(F, U, o)` when `u ∈ U` and:

- `ω = none`, `u` is a literal unit, and `o = ·`;
- `ω` is a term that spells `π`, with `Γ ⊢ ω : inst(D̄')`, and `o = one(π : D̄)` with `D̄' ⊆ D̄`.

With `u` dynamic, well-formedness makes every definition of `D̄` a declarer of `u`. The same holds of every other owner `ω` below. `self : inst([D])` with `D` the definition of `Γ`.

**Parameter, result, binder.** A parameter or a result has its declared type. An element binder has the element type of its list.

**Implicit read.** `?g` has its declared type.

**Projection.** `e.l⟨D̄⟩ : T` when `Γ ⊢ e : inst(D̄)`, `l` is a field of every `D' ∈ D̄`, and `lift_e(T_{D'.l}) ≼ T` for each, where `T_{D'.l}` is the declared type of `l` in `D'`. `lift_e` maps `row(D')` to `inst([D'])`. It maps each origin of a callee type into the caller: `·` and `several` stay; `one(self)` becomes `one(e)` and `one(p.l̄)` becomes `one(e.p⟨D̄⟩.l̄)` when `e` is a path, where the new segment `p` carries the projection's definition set `D̄` and the segments of `e` and `l̄` keep theirs; both become `several` when `e` is not a path.

**Application.** `f[n](x̄ = ē; z̄ = κ̄) with ?ḡ := ē' : inst([f])` when:

- `x̄` and `z̄` are distinct parameters of `f`, none of them a row parameter;
- each argument `eᵢ` is a veto term `veto(vk, m, T)`, of any type well formed in the caller's scope, or has type `T_{xᵢ}` with `T_{xᵢ}` without an origin `one(π)`: a parameter whose type has such an origin is bound by a literal argument `κ` or a veto term, or left open;
- each `κⱼ` is a measure literal, or a range of two, of `f`'s own scope, with the type `T_{zⱼ}` there;
- each `e'ₖ : T_{gₖ}`.

**Primitive.** `prim(op, ē, ρ)` with `Γ ⊢ eᵢ : tᵢ`. Below, `number` and `ratio` stand for `scalar(number)` and `scalar(ratio)`.

| `op` | operands `t̄` | `ρ` | type |
|---|---|---|---|
| every `op` except `shift_*` and `span_*` | every `tᵢ` is `boolean` or `scalar(kᵢ)`, and `op` takes these kinds to `t` in the operator table (8.2), a result `range(k)` being the type `range(scalar(k))` | `plain` | `t` |
| `add`, `sub` | `(t₁, t₂)` with `tᵢ = measure(F, U, oᵢ)`, `oⱼ = o ≠ several`, both `oᵢ ∈ { o, · }` | `keep(j)` | `measure(F, U, o)` |
| `add`, `sub` | `(t₁, t₂)` with `tᵢ = measure(F, U, oᵢ)` | `loose(F)` | `measure(F, U, several)` |
| `lt`, `le`, `gt`, `ge`, `is` | `(t₁, t₂)` with `tᵢ = measure(F, U, oᵢ)` | `plain` | `boolean` |
| `mul` | `(t₁, t₂)` with `tⱼ = measure(F, U, o)`, `o ≠ several`, and the other `t ∈ { number, ratio }` | `keep(j)` | `measure(F, U, o)` |
| `div` | `(t₁, t₂)` with `t₁ = measure(F, U, o)`, `o ≠ several`, and `t₂ ∈ { number, ratio }` | `keep(1)` | `measure(F, U, o)` |
| `mul`, `div` | as the two rows above, with any `o` | `loose(F)` | `measure(F, U, several)` |
| `abs` | `(t₁)` with `t₁ = measure(F, U, o)`, `o ≠ several` | `keep(1)` | `measure(F, U, o)` |
| `abs` | `(t₁)` with `t₁ = measure(F, U, o₁)` | `loose(F)` | `measure(F, U, several)` |
| `round`, `floor`, `ceil` | `t₁ = measure(F, U, o)`, `o ≠ several`, and an optional step `t₂ = measure(F, U, o₂)` with `o₂ ∈ { o, · }` | `keep(1)` | `measure(F, U, o)` |
| `round`, `floor`, `ceil` | `t₁ = measure(F, U, o₁)`, optional step `t₂ = measure(F, U, o₂)` | `loose(F)` | `measure(F, U, several)` |
| `mul`, `div`, `pow` | `(t₁, t₂)`, each a measure at any unit set and origin of its own family, `number` or `ratio`, at least one a measure, whose base kinds (a measure read as `number`) the operator table takes to `number` | `plain` | `scalar(number)` |
| `mul`, `div`, `pow` | `(t₁, t₂)`, each a measure at any unit set and origin of its own family, `number` or `ratio`, whose base kinds the operator table takes to `number` | `fresh(G, ω)` | `measure(G, U, orig(G, ω))` |
| `shift_duration`, `shift_calendar` | `t₁ = scalar(date)`, `t₂ = measure(F, U, o)` with `kind(F)` `duration`, respectively `calendar` | `plain` | `scalar(date)` |
| `span_duration`, `span_calendar` | `t₁ = range(scalar(date))` | `fresh(G, ω)`, `kind(G)` `duration`, respectively `calendar` | `measure(G, U, orig(G, ω))` |

No other combination is typed. In particular: no `plain`, `keep`, `loose` or `fresh` result applies to a range of measures; no `keep` or `loose` result applies to two measure factors; and a shift is typed only with a measure of the matching kind, never with a plain number. Every measure row reads its measure operands as base magnitudes, which are numbers, so the base operands fit the operator table (8.2), and every `keep`, `loose` and `fresh` row, and every `plain` row of `mul`, `div` and `pow`, has a primitive result of kind `number` there. The `plain` intermediates of a multi-operation calculation are `scalar(number)`, so they are operands of further `plain` steps and of a final `fresh` step. Whether a quotient or a power makes sense as a dimension is a front-end check (4.5). In every row that names a family `F`, its measure operands and its result have one unit set `U`, so the operands are typed at their shared units (4.2). In the `plain` and `fresh` rows of `mul`, `div` and `pow` only the base magnitude of a measure operand is read, so its unit set is its own. In a `fresh` row, `U` is any unit set of `G`. `orig(G, ω)` is the origin of owner `ω` for family `G`: `orig(G, none) = ·`; `orig(G, π) = one(π)`, defined only when `G` is dynamic. A rule that uses `orig(G, ω)` applies only where it is defined, and its type is well formed, so for a static `G`, `ω = none`, and for `ω = π` every definition `π` may evaluate to is an owner of `G`.

**Magnitude.** `e in u : scalar(number)` when `Γ ⊢ e : measure(F, U, o)` and `u ∈ U`; when `u` is dynamic, `o = one(π)` for some `π`.

**Ranges.** `range(e₁, e₂) : range(R)` when `Γ ⊢ e₁ : R` and `Γ ⊢ e₂ : R` (so the ends of a measure range have one origin, by subsumption `several` when they differ). `lower(e) : R` and `upper(e) : R` when `Γ ⊢ e : range(R)`. `member(e, e') : boolean` when `Γ ⊢ e : R₁` and `Γ ⊢ e' : range(R₂)` with `R₁` and `R₂` the same scalar kind, or `measure(F, U, o₁)` and `measure(F, U, o₂)`: measures of one family at one unit set.

**Junctions.** `and(ē) : boolean` and `or(ē) : boolean` when every `eᵢ : boolean`.

**Choice.** `choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ) : T` when every `cᵢ : boolean` and every `eᵢ : T`, `e₀` included.

**Veto.** `veto(vk, m, T) : T`. 

**Veto probe.** `is_veto(e) : boolean` when `Γ ⊢ e : T` for some `T`.

**Lists.** `[e₁, …, eₙ] : list(E, m)` when `n ≤ m` and every `eᵢ : E` (any `E` for `n = 0`). `e₁ ++ e₂ : list(E, m)` when `e₁ : list(E, n₁)` and `e₂ : list(E, n₂)` with `n₁ + n₂ ≤ m`: a list that can become too long is not typed.

**List operators.** Let `Γ ⊢ e : list(T, n)` and `Γ, y : T` the scope of the body. `esc_y` replaces every origin that mentions `y` by `several`.

- `map(e, y. e') : list(esc_y(T'), n)` when `Γ, y : T ⊢ e' : T'` and `T'` is not a list type.
- `filter(e, y. c) : list(T, n)`, `any(e, y. c) : boolean`, `all(e, y. c) : boolean` and `find(e, y. c) : T`, when `Γ, y : T ⊢ c : boolean`.
- `sort(e, y. e', dir) : list(T, n)` when `Γ, y : T ⊢ e' : T'` with `T'` ordered.
- `sum(e, y. e', ζ)` when `Γ, y : T ⊢ e' : T'` and: `ζ = k` with `T' = scalar(k)`, type `scalar(k)`; `ζ = own(F, ω)` with `T' = measure(F, U, orig(F, ω))` and `orig(F, ω)` not mentioning `y`, type `measure(F, U, orig(F, ω))`; `ζ = loose(F)` with `T' = measure(F, U, o')`, type `measure(F, U, several)`.
- `product(e, y. e') : scalar(k)` when `Γ, y : T ⊢ e' : scalar(k)` with `k ∈ { number, ratio }`.
- `top(e, e') : list(T, n)` when `Γ ⊢ e' : scalar(number)`. `first(e) : T`, `last(e) : T`.
- `unique(e, y. e') : boolean` when `Γ, y : T ⊢ e' : index(D̄, P̄, 1)`, and then `index(e, y. e') : index(D̄', P̄, m)` when `D̄ ⊆ D̄'` and `n ≤ m`.

**Indices.** `h(T)` is `boolean` for `boolean`, `k` for `scalar(k)` and `F` for `measure(F, U, o)`.

- `entry(e, e₁, …, eₙ) : index(D̄, P₁ … Pₙ, m)` when `Γ ⊢ e : inst(D̄)`, `1 ≤ m`, and for every `j`: `Γ ⊢ eⱼ : T` with `Pⱼ = h(T)`, or `Γ ⊢ eⱼ : range(R)` with `Pⱼ = range(h(R))`.
- `lookup(e, e₁, …, eₙ) : inst(D̄)` when `Γ ⊢ e : index(D̄, P₁ … Pₙ, m)` and for every `j`: `Γ ⊢ eⱼ : T` with `Pⱼ = h(T)` or `Pⱼ = range(h(T))`.

**Paths.** The front end writes the term that spells the path of an owner `ω` and of a parameter's declared origin. A path `π` is typed as the term it spells: `self : inst([D])` with `D` the definition of `Γ`, `r` as a parameter, result or binder, and `π.l⟨D̄⟩` as a projection.

### 6.4 Program well-formedness

A program is well typed when:

1. every declared type is well formed (4.3);
2. the units of every family have distinct names; every literal scale is greater than zero; and every scale term is typed `scalar(number)` in the scope of its declarer;
3. a parameter whose declared type has an origin `one(π : D̄)`, under lists and ranges too, has `π` typed `inst(D̄')` with `D̄' ⊆ D̄` in the definition's scope; no declared type of a parameter is an index type or a list of one: no request gives an index; every default term has its parameter's declared type, every predicate condition is typed `boolean` with `y` of the parameter's declared type, and every result body has its result's declared type;
4. every provider term of a definition has the declared type of its implicit, typed in the definition's scope;
5. every root binding term has the declared type of its implicit, typed in the root scope `Γ_root` (6.3): it reads no parameter, result or binder, and contains no list operator with a body (`map`, `filter`, `sort`, `find`, `any`, `all`, `sum`, `product`, `unique`, `index`); the term `instant : scalar(date)` occurs only in the root scope;
6. every parameter `x` of an instance type of a definition `f` has a default term, or every application of `f` binds `x` and no parameter of the program has a type `list(inst([f]), n)` or `list(row(f), n)`; and every parameter of `f₀` of an instance type has a default term. So no instance reads `x` as required (5.1), so no request value reaches it and no missing-data veto names its key;
7. scopes and indices are as 6.1 requires.

### 6.5 Acceptance

A program is **accepted** with a ranking when it is well typed (6.4) and ranked by it (6.2). Acceptance does not depend on any request: the ranking holds for requests of every depth.

A cycle is a violation of the ranking premise (6.2).

### 6.6 Limits, the bound and the plan

Planning takes a program, its ranking (6.2) and **limits**: the greatest number of steps of an evaluation, the greatest number `N` of rows and of elements of other lists of a request, together, and the greatest number of segments of a change-point query (10.4). A plan holds for its limits, and `intake` rejects a request beyond them (7.2).

The **bound** of a program under the limits is a number of steps that no accepted request exceeds. It counts frames and places: the sum, over the scopes, of one more than the number of terms of the scope, times the greatest number of frames it can have.

- A term has one scope: its definition, the provider terms of its definition, the root binding terms, the predicate of a refinement, or the body of one list operator.
- The frames of a scope are counted first with the constructs that make them. The root's definition has one for the root instance. An application makes one instance per frame of its scope, so a definition has as many as the scopes of its applications have frames, with their number of applications of it. A definition that is the element definition of a list parameter has, beside those, `N`. The provider terms of a definition and the predicates of a parameter have one frame per instance; the root binding terms have one. The body of a list operator has as many as the scope of the operator, times the greatest length of its list, which its type gives.

That last number is too high for a list that each of many instances has: an element of a list of the request is in one list, so over all instances together a list operator has no more elements than the request. **Passes** lower it. Beside `frames(s)` for a scope, two numbers are counted for a term `e`, over the frames of its scope together:

- `len(e)`, at least the sum of the lengths of the lists that are the value of `e`;
- `uses(e)`, at least, for any one instance, the number of frames in which it is the value of `e`, plus the number of elements of lists that are the value of `e` that have it as their value.

At first, with `s` the scope of `e`, `len(e)` is `frames(s)` times the greatest length of the type of `e` (0 for a type that is no list), and `uses(e)` is `frames(s)` times that length for a list of instances, `frames(s)` for an instance, and 0 otherwise: their limits by the type. A pass replaces every number by the least of itself and, all in the numbers before the pass: for `len` and `uses`, the limit by the type, and what the rule of the term gives if it has one; for `frames` of the body of a list operator on the list `e`, `len(e)`. There are at most 1,024 passes, and one that changes nothing is the last. In the rules, `#` is `len` in a rule of `len` and `uses` in a rule of `uses`:

| Term | `len` | `uses` |
|---|---|---|
| the place of the request value of `x` | `N` | 1 |
| the place of a parameter `x` of `f`, and the binder of its predicates | `#` of the place of its request value, plus that of its default term, plus those of the terms that bind `x` in the applications of `f` | as `len` |
| a read of a parameter or a result, outside the bodies of list operators | `#` of the term of that field | as `len` |
| the binder of a list operator on `e`, in its own body | `#(e)` | as `len` |
| `e.l⟨D̄⟩` | `uses(e)` times the sum, over `D̄`, of `#` of the term of field `l` | as `len` |
| an application | none | 1 |
| `choose` | the sum of `#` of its default and its bodies | as `len` |
| a veto term | 0 | 0 |
| `[e₁, …, eₙ]` | `frames(s) · n` | the sum of `uses(eᵢ)` |
| `e₁ ++ e₂`, `top(e₁, e₂)` | `#(e₁) + #(e₂)` | as `len` |
| `filter`, `sort`, `first`, `last` of `e` | `#(e)` | as `len` |
| `map(e, y. e')` | `len(e)` | `uses(e')` |
| `find` | `#` of its term `y` | as `len` |

No other term has a rule. A number that is at least what it counts stays so through a pass, so how many passes there are is a matter of precision only. A list operator in the body of another, on a list that does not depend on the element, keeps the product of the two.

A program whose bound is above the step limit, or above 1,073,741,823, is rejected. So is a program that is too large: one with more than 1,048,576 terms, scopes, definitions, implicit parameters or families, a definition with more parameters or results than that, a parameter with more predicates, or a term with more operands or branches, or whose type has a greater length of its list or more units; of such a program nothing else is reported. Otherwise `plan` gives, for every term, definition, implicit parameter and family and for the program as a whole, the first kind of premise that does not hold there: of scope (6.1), of ranking (6.2), of typing (6.3, 6.4). Of a program whose premises all hold it gives its plan with the bound, or that the bound is above the limit.

## 7. Dynamic semantics

### 7.1 Frames, instances, thunks and places

- A **thunk** is a ready value, or a term with the frame it is evaluated in. Forcing a thunk gives `val(v)` for a ready value `v`, and otherwise the outcome of its term in its frame.
- An **implicit binding** binds an implicit `g` to a thunk, or to the marker `root`, which stands for the root binding of `g` (7.2).
- An **instance** `inst(f, p, A, E)` has a definition `f`, a path `p`, its bound parameters `A` (each a thunk, or a literal argument `κ`), and the implicit bindings `E` it received: its application's bindings, as thunks in the caller's frame, before the caller's bindings.
- A **frame** `Φ = (i, E, B)` has an instance `i`, implicit bindings `E` and element bindings `B`. The **instance frame** of `i = inst(f, p, A, E)` is `(i, E_f ++ E, [])`, where `E_f` binds each provider `?g := e` of `f` to the thunk of `e` in the frame `(i, E, [])`.
- Lookups take the nearest binding: the first in `E`, the last in `B`.

**Places.** A place `(Φ, e)` is a term `e` in a frame `Φ`. A parameter `x` has a place of its own in the instance frame of every instance, `(Φᵢ, x)`: it has the analysis of 7.8, and every read of `x` reads it. So has its request value, which the place of `x` reads (7.8). A frame is made in exactly one way: as the root's (7.2), for the instance of an application at one place, for one row of one parameter of one instance, for the predicates of one parameter of one instance, as the provider frame of an instance, or for one element of a list operator at one place. It is named by that. So a place is named too, and a term evaluated in one frame is one place, however often it is read. Evaluating one place, once, is one **step**.

**Answers.** An **answer** for a program, a request and a set of places is a finite sequence of entries. An entry is a place, its analysis (10.2) and its **reads**: the places its rule reads, in order, each marked as demanded or not (10.1). Every place has at most one entry; every place an entry reads has an entry earlier in the sequence; the analysis and the reads of an entry are those the rule of its term gives from the analyses of the places it reads (10.3); and the places of the set have entries. An answer lists a place once, so the places below two readers of it are not repeated.

By induction over the sequence, two answers for the same program and request give every place they share the same analysis and the same reads. So "the analysis of `(Φ, e)`", `P, σ, Φ ⊢ e ⇓ out`, `open(Φ, e)` and `ask(Φ, e)` do not depend on the answer they are read from. Evaluation is the function `eval` from a plan and an accepted request to the answer for the root places (7.2).

### 7.2 The request and the root

A request has a date `t`, its **instant**, and a finite map from keys to request values, for the program's root definition `f₀`. `t` carries an offset: the **request's offset**. It may be a calendar day: it is ordered as the instant its day starts (3.4), and the term `instant` evaluates to the day. A request value is one of: a boolean; a scalar; a magnitude `n` in a unit `u`; a range of two such values; a list of such values; or a row count `n`.

**Instance sites.** Which keys a request may give is static. A **path pattern** is a sequence of labels and the wildcard `*`; a path matches a pattern of its length whose labels are its labels and whose wildcards stand where it has positions. The **instance sites** of a request with root `f₀` are the least set of triples `(q, f, X)`, with `q` a path pattern, `f` a definition and `X` a set of parameters of `f`, such that:

- `([], f₀, X₀)` is a site, with `X₀` every parameter of `f₀`;
- for every application `f[n](x̄ = ē; z̄ = κ̄) with …` that occurs in a root binding term, `([n], f, X)` is a site (a root binding term has no list operator with a body, 6.4);
- for every site `(q, D, _)` and every application `f[n](x̄ = ē; z̄ = κ̄) with …` that occurs in a term of `D` (a default term, a predicate, a result body, a provider term, or a scale term that `D` declares), `(q ++ [n], f, X)` is a site;
- for every site `(q, D, X)` and every `x ∈ X` of type `list(inst([d]), n)` or `list(row(d), n)`, `(q ++ [x, *], d, X_d)` is a site, with `X_d` every parameter of `d`.

In the second and third case, `X` is the set of the parameters of `f` outside `x̄` and `z̄`. A key `k` is **constrained by** a parameter `x` of `f` when some site `(q, f, X)` has `x ∈ X` and `k` matches `q ++ [x]`.

**Well-formed request (`ReqOK`).** The keys are distinct, `t` carries an offset, and every key carries a value of the shape of every parameter that constrains it:

- `boolean`: a boolean; `scalar(k)`: a scalar of kind `k`;
- `measure(F, U, o)`: a number `n` in a unit `u` of `U`, with `u` a literal unit when `o` is `·` or `several`;
- `range(R)`: two values of the shape of `R`, in either order;
- `list(E, n)` with `E` not an instance type: a list of at most `n` values of the shape of `E`;
- `list(inst([d]), n)` and `list(row(d), n)`: a row count of at most `n`;
- every other type that contains an instance type: none: such a key is not present, as an instance is never provided.

A key that no parameter constrains makes the request not well formed: only an open parameter can be given a value. So does a key below a row that the request does not have: where a position `j` of a key matches a wildcard, the request has a row count of at least `j` for the part of the key before it. A request is **accepted** by a plan when it is well formed and within the limits of the plan (6.6): its row counts and the lengths of its other lists add up to at most `N`. The function `intake` decides it. The theorems of section 12 assume an accepted request.

The sites do not depend on `t` or on the request values, so `σ` with another instant in the request's offset is well formed when `σ` is. **Lemma (sites).** Every instance `inst(f, p, A, E)` that a reachable occurrence (7.13) creates or reads has a site `(q, f, X)` such that `p` matches `q` and `X` is the set of the parameters of `f` that `A` does not bind. So every key that evaluation reads at an open parameter is constrained by it.

**The root.** `E₀` binds every implicit parameter of the program to `root`. The root instance is `i₀ = inst(f₀, [], [], E₀)`, and the root's **provider frame** is `Φ₀ = (i₀, E₀, [])`. Both are finite: `E₀` holds markers, not thunks. Forcing the binding `root` of `g`:

- the outcome of the root binding term of `g` in `Φ₀`; the term `instant` evaluates to `val(date(t))`.

An application in a root binding term therefore has the path `[n]`, and the keys of its open parameters start with `n`. The root's results are evaluated in the instance frame of `i₀`.

### 7.3 Demand order

The order in which a term demands its subterms is part of the semantics: it determines which veto is reported and the demanded set (10.1). Every construct demands left to right unless its rule says otherwise. Every rule below maps the outcomes of the demanded subterms to the term's outcome; where a subterm vetoes and the rule does not say otherwise, the term has that veto.

Each rule names the forms of the values it demands, and of the frame and the instance it reads. In an accepted program and request no other form occurs (theorem 1), so the rules give none a meaning.

### 7.4 Strict operators

A strict operator over operands `e₁ … eₙ` with a function `f` from their values to an outcome:

1. Demand `e₁ … eₙ` in order. Stop at the first operand whose outcome is a veto with a reason other than `missing`; the result is that veto.
2. Otherwise, if some operands are `veto(missing(Kᵢ))`, the result is `veto(missing(⋃ Kᵢ))`.
3. Otherwise the result is `f` of the values.

A missing operand does not stop the walk: a later veto with another reason takes precedence, because no data for the missing keys could produce a value. An operand after the stopping veto is not demanded.

Strict are: `prim`, `range`, `lower`, `upper`, `member`, `++`, `top`, `entry`, `lookup`, and the element walks of `filter`, `sort`, `sum`, `product`, `unique`, `index` and of a refinement (7.8).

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

- `veto(user, m, T)` evaluates to `veto(user(m))`, and `veto(computation, m, T)` to `veto(computation(m))`.
- `is_veto(e)`: `val(bool(false))` if `e` is a value; `val(bool(true))` if `e` vetoes, for every reason including `missing`. The probe never vetoes.

### 7.8 Reading a parameter

A parameter `x : T := e_d refine φ` of `f`, read in instance `i = inst(f, p, A, E)` with instance frame `Φᵢ` and key `k = p ++ [x]`:

1. **Bound by an argument thunk** in `A`: force it; then refine with failure kind `computation`.
2. **Bound by a literal argument** in `A`: the outcome of its term in `Φᵢ`; then refine with failure kind `computation`.
3. **Unbound, provided** by the request at `k`: read the request value as the shape of `T` (below); then refine with failure kind `invalid_data(k, ·)`.
4. **Unbound, not provided, with a default term**: evaluate `e_d` in `Φᵢ`; then refine with failure kind `computation`.
5. **Unbound, not provided, without a default term, of a list type**: `val(list())`; then refine with failure kind `computation`.
6. **Unbound, not provided, required** (5.1): `veto(missing({k}))`.

Cases 3, 5 and 6 read the place of the request value of `x`, whose outcome is that of the case before refinement.

**Reading a request value** of shape `T`:

- a boolean or a scalar: the value, with a date or time without an offset placed in the request's offset (3.4);
- a magnitude `n u` for `measure(F, U, o)`: the owner `w` is none for `o ∈ { ·, several }`, and for `o = one(π)` the outcome of the path `π` in `Φᵢ` (7.9), demanded once for the whole value; if `π` vetoes, that is the outcome. Then the scales, for `w`, of the dynamic units that the request value is in are demanded, each once, in the order in which the value names them, as by a strict operator (7.4) whose operands are the outcomes of the scale terms. A magnitude `n u` is then `meas(n · s, F, w)` with `s` the scale of `u` for `w`, with the product by the primitive `mul`; where `s` is not greater than zero, it is the veto of 7.11;
- a range: both ends read with one owner, strict over the two readings (7.4), then ordered as range construction orders them (7.12);
- a list: the owner and the scales are demanded for the whole list; then each element is read in order, and the first veto is the outcome; the value is the list of the element values as ready thunks;
- a row count `n` for `list(inst([d]), _)` or `list(row(d), _)`: `list(ℓ₁ … ℓₙ)` with `ℓⱼ` the ready value `inst(d, k ++ [j], [], E(Φᵢ))`, where `E(Φᵢ)` are the implicit bindings of `Φᵢ`;

**Refinement** of an outcome `out_v` by `φ = (y. c₁, m₁) … (y. cₙ, mₙ)` with failure kind `fk`: if `out_v` is a veto, the result is `out_v`. If `out_v = val(v)`, walk the predicates as a strict operator (7.4) whose operands are the checks `checkᵢ`: `cᵢ` evaluated in `Φᵢ` with `y` bound to the ready value `v`, where `val(bool(false))` becomes `veto(fk(mᵢ))`. The first non-missing veto stops the walk, missing vetoes accumulate, and when every check is `val(bool(true))` the result is `val(v)`.

### 7.9 Reads, projection and application

- A literal `c` evaluates to its value; a date or time without an offset is placed in the request's offset.
- A result `r` of the frame's instance `i`: the outcome of its body in the instance frame `Φᵢ`.
- An element binder `y`: force its thunk in `B`.
- A path `π` (3.3) in `Φ = (i, …)`: `self` evaluates to `val(inst(i))` and demands nothing; `r.l̄` is the term it spells, the read of `r` followed by the projections `l̄`. "`π` has outcome `out` in `Φ`" refers to this rule.
- `?g`: force the nearest binding of `g` in `E` (a thunk, or `root` by 7.2).
- `e.l`: demand `e`. If it is `val(inst(j))`, the result is the outcome of the term of the field `l` in `j`'s instance frame: the place of the parameter (7.8), or the body of the result.
- `f[n](x̄ = ē; z̄ = κ̄) with ?ḡ := ē'` in `Φ = (i, E, B)` with `i = inst(_, p, _, _)`: `val(inst(f, p ++ [n], A, E'))` at once, where `A` binds each `xᵢ` to the thunk of `eᵢ` in `Φ` and each `zⱼ` to `κⱼ`, and `E'` binds each `gₖ` to the thunk of `e'ₖ` in `Φ`, followed by `E`. Nothing is demanded.

### 7.10 Lists

- `[e₁, …, eₙ]` evaluates to `val(list(ℓ̄))` with `ℓᵢ` the thunk of `eᵢ` in the current frame. `e₁ ++ e₂` is strict and concatenates.
- `top(e, e')`: strict over `e` and `e'`. With `list(ℓ₁ … ℓₙ)` and `num(c)`, `c` a whole number of at least zero: the first `min(c, n)` thunks; for any other number `c`, `computation("the count is not a whole number")`.

Every other list operator first demands its list `e`. If it is `val(list(ℓ₁ … ℓₙ))`, the element frame `Φⱼ` is the current frame with `y` bound to `ℓⱼ`:

- `map(e, y. e')`: `val(list(ℓ'₁ … ℓ'ₙ))` with `ℓ'ⱼ` the thunk of `e'` in `Φⱼ`. No element is demanded.
- `filter(e, y. c)`: strict over the conditions `c` in `Φ₁ … Φₙ`; the result keeps the thunks `ℓⱼ` whose condition is true, in order.
- `sort(e, y. e', dir)`: strict over the keys `e'` in `Φ₁ … Φₙ`. When some two of the key values have no ordering, the result is `computation("the values have no ordering")`, whatever pairs a sorting algorithm would meet. Otherwise the result is the thunks ordered by the bases of their keys, ascending for `asc` or descending for `desc`, stable: thunks with equal keys keep their order.
- `find(e, y. c)`: for `j = 1 … n`, demand `c` in `Φⱼ`: `val(bool(true))` gives the outcome of the read of `y` in `Φⱼ`; `val(bool(false))` continues; a veto is the result. When no element remains, `veto(computation("no element matches"))`.
- `any` and `all`: 7.5.
- `first(e)` and `last(e)`: force `ℓ₁`, respectively `ℓₙ`; `computation("the list is empty")` when `n = 0`.
- `sum(e, y. e', ζ)`: for `n = 0`, the zero of `ζ`: `num(0)` or `ratio(0)` for `ζ = k`; `meas(0, F, w)` for `ζ = own(F, ω)`, with `w` the owner of `ω` (7.11), demanding no scale; `meas(0, F, none)` for `ζ = loose(F)`. For `ζ = own(F, ω)`, `ω` is demanded after the list, and a veto of it is the outcome. For `n > 0`: strict over the bodies `e'` in `Φ₁ … Φₙ`, with values `v₁ … vₙ`; then the left fold of the primitive `add` from the zero of `ζ`: `a₀` is that zero and `a_j = apply(add, [a_{j-1}, base(v_j)])`, the first primitive veto being the result. For `ζ = k` the result is `aₙ`; for `ζ = own(F, ω)`, with `aₙ = num(q)`, it is `meas(q, F, w)`; for `ζ = loose(F)` it is `meas(q, F, none)`.
- `product(e, y. e')`: `computation("the list is empty")` for `n = 0`; otherwise strict over the bodies, then the left fold of the primitive `mul` from the one of the kind of the body, as for `sum`.

**Keys.** A part of a key **matches** a scalar or a boolean of its type: a range when it contains it (7.12), and any other part when it is equal to it (8.1). A key matches values when every part matches its value. Two keys **conflict** when there are values that match both: without a range when they are equal, and with one when their other parts are equal and their ranges have a common value. Two keys have an ordering when their ranges do (3.4): the ends are comparable. Entries are **distinct** when no two of them conflict.

- `entry(e, ē)`: strict over `e` and `ē`. With `inst(i)` and the values `v̄`: the index of the one entry `i` with the key `v̄`; when a range of `v̄` contains no value, `computation("the key contains no value")`. So every key of an index matches some values, and every row of a list is in its index.
- `unique(e, y. e')`: strict over the bodies `e'` in `Φ₁ … Φₙ`, which are indices; their entries, in order, are the entries of the operator. When some two of their keys have no ordering, `computation("the values have no ordering")`; otherwise whether the entries are distinct.
- `index(e, y. e')`: as `unique`, with the index of all the entries when they are distinct, and `computation("duplicate key")` otherwise.
- `lookup(e, ē)`: strict over `e` and `ē`. When some key of the index and the values have no ordering, `computation("the values have no ordering")`; otherwise the instance of the entry whose key matches the values, or `computation("no element matches")` when there is none.

A primitive veto inside a fold (`add` or `mul` beyond the limit of exact arithmetic) is that primitive's veto.

### 7.11 Measures

**Owner of `ω`** in frame `Φ`: none for `none`; for a path `π`, demand `π` (7.9): its value `inst(w)` gives `w`, and a veto is the outcome of the whole term.

**Scale of unit `u` of `F` for owner `w`.** A literal unit: its literal `s`. A dynamic unit: the outcome of the scale term that the definition of `w` gives `u`, in the instance frame of `w`. A scale outcome `val(num(s))` with `s ≤ 0` gives `veto(computation("the scale of the unit is not positive"))`; a vetoing scale propagates.

- `lit(n, F, u, ω)`: the owner `w` of `ω`, then the scale `s` of `u` for `w`; the result is `meas(n · s, F, w)`, with the product by the primitive `mul`.
- `e in u`: demand `e`; for `val(meas(q, F, w))`, the scale `s` of `u` for `w` (the literal for a literal unit); the result is `num(q / s)`, with the quotient by the primitive `div`.
- `prim(op, ē, ρ)`: for `ρ = fresh(G, ω)`, first the owner `w` of `ω`. Then strict over `ē`, applying the primitive `op` to the bases of the values. A primitive result `num(q)` is wrapped by `ρ`: `plain` returns the primitive's result; `keep(j)` gives `meas(q, F, wⱼ)` with `F` and `wⱼ` the family and owner of operand `j`; `loose(F)` gives `meas(q, F, none)`; `fresh(G, ω)` gives `meas(q, G, w)`. Every `keep`, `loose` and `fresh` row of 6.3 has a primitive result of kind `number` (8.2).

`prim(shift_duration, [d, e], plain)` adds the base magnitude of `e`'s value in seconds to `d`, and `prim(shift_calendar, [d, e], plain)` adds it in months (8.4). A shift backwards is a shift by a negative magnitude.

### 7.12 Ranges

- `range(e₁, e₂)`: strict over both. With values `v₁` and `v₂`: if `base(v₁)` is greater than `base(v₂)`, `range(v₂, v₁)`; if it is less or equal, `range(v₁, v₂)`; if they have no ordering, `computation("the values have no ordering")`. The ends are stored unchanged, owner included.
- `lower(e)` and `upper(e)`: strict over `e`; the stored end unchanged.
- `member(e, e')`: strict over both. With `x` and `range(lo, hi)`: `val(bool(base(lo) ≤ base(x) and base(x) < base(hi)))`; `computation("the values have no ordering")` when an ordering is missing.

### 7.13 Typing of values, thunks and frames

Value typing is relative to a frame, because an origin `one(π)` names a path of the frame's scope. "`π` has outcome `out` in `Φ`" is the path rule of 7.9.

`Φ ⊨ v : T` is the least relation with:

- `Φ ⊨ bool(b) : boolean`, and `Φ ⊨ v : scalar(k)` for a scalar `v` of kind `k`;
- `Φ ⊨ meas(q, F, w) : measure(F, U, o)` when `w` is none for a static `F`, `w` is none or a well-typed instance of an owner of `F` that declares every dynamic unit of `U`, and: for `o = ·`, `w` is none; for `o = one(π)`, `π` has outcome `val(inst(w))` in `Φ`; for `o = several`, nothing more;
- `Φ ⊨ range(v_lo, v_hi) : range(R)` when `Φ ⊨ v_lo : R` and `Φ ⊨ v_hi : R`;
- `Φ ⊨ list(ℓ₁ … ℓₙ) : list(E, m)` when `n ≤ m` and every `ℓⱼ` is a thunk of type `E` at `Φ`;
- `Φ ⊨ index(…) : index(D̄, P̄, n)` when it has at most `n` entries, which are distinct, of well-typed instances of `D̄`, with keys of `P̄` that have an ordering with each other;
- `Φ ⊨ inst(i) : inst(D̄)` when `i = inst(f, p, A, E)` is well typed and `f ∈ D̄`, and `Φ ⊨ inst(i) : row(D)` when moreover `f = D` and `i` is a row of the instance of `Φ`.

An outcome has type `T` at `Φ` when it is `val(v)` with `Φ ⊨ v : T`, or any `veto(r)`.

A thunk has type `T` at `Φ` when it is a ready value `v` with `Φ ⊨ v : T`, a term `veto(vk, m, T')`, of any `T'`, with a frame that is well typed for some scope (its outcome is a veto, which carries no value), or a term `e` with a frame `Φ'` that is well typed for a scope `Γ'`, with `Γ' ⊢ e : T'` and `T'` at `Φ'` **transported** to `T` at `Φ`. Transport `T' @ Φ' ⊑ T @ Φ` holds when `T'` and `T` have the same structure, `inst(D̄')` against `inst(D̄)` with `D̄' ⊆ D̄`, each unit set `U'` of `T'` against the unit set `U` at the same position of `T` with `U ⊆ U'`, and each origin `o'` of `T'` against the origin `o` at the same position of `T`: `o = several`; or `o = o' = ·`; or `o = one(π)`, `o' = one(π')`, and for every `w`, if `π'` has outcome `val(inst(w))` in `Φ'`, then `π` has outcome `val(inst(w))` in `Φ`. Where `π'` has no such outcome (it vetoes, or is not defined), no value has origin `one(π')` at `Φ'`, so the thunk's outcome is a veto: a term of type `measure(F, U, one(x))` with `x` a parameter whose default is a veto term is still a thunk of that type.

An instance `inst(f, p, A, E)` is **well typed** when every argument thunk in `A` binding a parameter `x` has type `T_x` at the instance frame of the instance, every literal argument in `A` is one the Application rule admits for its parameter, every implicit binding in `E` is well typed, and `E` binds every implicit parameter of the program. An implicit binding of `g` is well typed when it is `root`, or a thunk of `g`'s declared type at any frame (that type has origins `·` and `several` only, 4.3).

A frame `Φ = (i, E, B)` is **well typed for** `Γ = (D, y₁ : T₁, …, yₘ : Tₘ)` when `Φ ⊨ inst(i) : inst([D])`, every binding in `E` is well typed, `E` binds every implicit parameter of the program, and `B` binds each `yⱼ` to a thunk of type `Tⱼ` at `Φ`. It is well typed for `Γ_root` when every binding in `E` is well typed, `E` binds every implicit parameter of the program, and `B` is empty. The root's provider frame `Φ₀` is well typed for `Γ_root`, and the instance frame of `i₀` for `(f₀)`.

**Reachable occurrences.** The **root occurrences** of a request `σ` are the places of the results of `f₀` in the instance frame of `i₀`. An occurrence is **reachable** under `σ` when it is a swept occurrence (10.4; the root occurrences are swept), or when an entry of a reachable occurrence reads it (7.1).

## 8. Primitives

### 8.1 Interface and contract

The primitives have this interface:

- `apply(op, v̄)`: the primitive `op` on the base values `v̄`, giving `val(v)` or `computation(m)`;
- the ordering of two base values of one ordered kind, defined on numbers, ratios, dates, and times of equal offsets; on numbers and on ratios it is the order of ℚ (3.1);
- equality on booleans and on scalars of one kind: structural on booleans, numbers, ratios and texts; on dates, holding exactly when each is at or before the other (3.4); on times, holding exactly when the offsets and the times of day are equal;
- placing a date or time without an offset in an offset.

The **primitive contract** has three parts:

- **soundness**: every primitive applied to operands of the kinds the operator table (8.2) admits returns `val(v)` with `v` of the stated kind, or `computation(m)`; every range a primitive returns is `range(lo, hi)` with both ends of the stated kind and `base(lo) ≤ base(hi)`; the ordering is a total preorder on each ordered kind where it is defined: `compare(a, a)` is `eq` where it is defined, `compare(b, a)` is the reverse of `compare(a, b)`, and `a ≤ b` and `b ≤ c` give `a ≤ c`, where `≤` means that the ordering is defined and is `lt` or `eq`. Transitivity has no premise where the ordering is not defined, so the ordering is not defined across kinds, nor on two times with different offsets;
- **definition**, on operands of the kinds the operator table admits:
  - the rational arithmetic, the rounding, `abs`, `to_number` and `to_ratio` are the functions of 8.2, with their vetoes, and the approximate functions equal the definition of 8.3;
  - `lt`, `le`, `gt` and `ge` follow the ordering, with `computation("the values have no ordering")` where it is not defined; `is` is the equality; `not` is negation (8.2);
  - `shift_duration` keeps the offset of its date; for a date `d` with an offset, `shift_duration(d, 1/1000000)` is the least date after `d`, and it vetoes only when no date in `d`'s offset is after `d` (the resolution of 3.4); for dates `s ≤ b ≤ t` where `s` has an offset and `t` has the offset of `s`, `span_duration(range(s, b))` is a number `n`, and `shift_duration(s, n)` is a date equal to `b` (8.4). These are the facts of 8.4 that change points (10.4) read;
  - `shift_duration`, `shift_calendar`, `span_duration`, `span_calendar`, `to_time`, `calendar_year`, `calendar_month` and `calendar_week` are the functions of 8.4, with their vetoes;
  - `text_length` is the number of Unicode code points of its text;
- **flatness**: a primitive returns a boolean, a scalar, or a range of two scalars. It never returns a list, an instance or a measure, so a value a primitive builds holds no thunk.

### 8.2 Operator table

Operands are base values: a measure operand is read as `number` (7.11).

| `op` | operands | result |
|---|---|---|
| `add`, `sub`, `mod` | `(number, number)`, `(ratio, ratio)` | the operands' kind |
| `mul` | `(number, number)`, `(number, ratio)`, `(ratio, number)` | `number` |
| `mul` | `(ratio, ratio)` | `ratio` |
| `div` | `(number, number)`, `(number, ratio)` | `number` |
| `div` | `(ratio, number)`, `(ratio, ratio)` | `ratio` |
| `pow` | `(number, number)`, `(number, ratio)` | `number` |
| `pow` | `(ratio, number)`, `(ratio, ratio)` | `ratio` |
| `abs` | `(k)`, `k ∈ { number, ratio }` | `k` |
| `round`, `floor`, `ceil` | `(k)` or `(k, k)` with a step, `k ∈ { number, ratio }` | `k` |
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

A product keeps the kind of the factor that is not a ratio, a quotient the kind of its numerator, and a power the kind of its base. A number plus or minus a ratio has no entry: it is ambiguous (`n * (100% + r)` or `n + n * r`). `shift_*` and `span_*` are typed only by the rows of 6.3 that name them: the `number` operand of a shift is the base magnitude of a measure of the matching kind, and the `number` result of a span is wrapped as a fresh measure.

- **Rational arithmetic.** `add`, `sub`, `mul`, `div`, `mod` (floored) and `pow` with an integer exponent are exact in ℚ. `x ^ 0` is `1` for every `x`, zero included. A division by zero vetoes with `computation("division by zero")`. A result whose numerator or denominator, in lowest terms, has more than 32,768 bits vetoes with `computation("beyond the limit of exact arithmetic")`. The limit holds for every number: a literal beyond it is a rejection of the program, and a request number beyond it is a rejection of the request.
- **Rounding.** `round`, `floor` and `ceil` round to an integer, or with a step `s > 0` to a whole multiple of `s`; `round` takes an exact half away from zero. A step that is not greater than zero vetoes with `computation("the step is not positive")`. Exact in ℚ, with the limit above on the result.
- **Approximate functions.** `sqrt` to `exp`, and `pow` with an exponent that is not an integer: 8.3.
- **Ordering and equality.** `lt`, `le`, `gt`, `ge` and `is` follow the ordering and the equality of 8.1. Two times with different offsets give `computation("the values have no ordering")` for an ordering operator; `is` on them is `false`.
- **Dates and times.** 8.4.

### 8.3 Approximate functions

The approximate functions are functions on ℚ defined by this section. The definition fixes every digit of every result that is a number.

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

**Veto.** The result is `computation("outside the domain of the function")` when the operand is outside the domain above (`0 ^ y` with `y < 0` is `computation("division by zero")`), and `computation("beyond the limit of exact arithmetic")` when the result, exact or rounded, has a numerator or a denominator of more than 32,768 bits.

**Working precision.** The digits of the result are decided from one enclosure of `f(x)` of fixed precision, at least 128 decimal places. When it does not decide case 2, the result is `computation("the precision is not enough")`. That happens only when `f(x) · 10^28` is within `10^-100` of a half, as for an operand chosen to approximate the inverse of one to some hundred digits; `tan` also where `cos(x)` is closer to zero than `10^-76`. There the outcome is the number of case 2 or this veto, decided by the fixed precision. Nothing else vetoes.

### 8.4 Dates, times and texts

- `shift_duration(d, n)`: `d` moved by `n` seconds. A calendar day moved by a duration is the instant `n` seconds after the start of the day, in its offset. `n` must be a whole number of microseconds (3.4), else `computation("the seconds are not a whole number of microseconds")`.
- `shift_calendar(d, n)`: `d` moved by `n` months, with the day clamped to the last day of the target month; an instant keeps its time of day and offset. `n` must be a whole number, else `computation("the months are not a whole number")`.
- `span_duration(range(a, b))`: the seconds from `a` to `b`, exact. `span_calendar(range(a, b))`: the whole months from `a` to `b`, the greatest `n` with `shift_calendar(a, n) ≤ b`.
- `to_time(d)`: the time of day of `d` with its offset, `00:00` for a calendar day.
- `calendar_year(d)`, `calendar_month(d)`, `calendar_week(d)`: the calendar year, month or week containing `d`, in `d`'s offset, as the range from its first day to the first day of the next. Weeks are ISO 8601 weeks, starting on Monday.
- `text_length(s)`: the number of code points of `s` (3.1).
- A result outside the representable dates (3.4) vetoes with `computation("the date is out of range")`.

## 9. Time

`?now` and `?effective` are implicits of type `scalar(date)` whose root binding is the term `instant`, the request's instant (7.2). A provider may bind `?effective` for a scope (5.4); `?now` is fixed (5.1). `now` is not a clock: evaluation reads no system time, and it is one date in the whole of an evaluation. The IR has no other construct for time: temporal versions are lowered by the front end (`SUGAR.md` 7). An unpinned or dynamically pinned use of a spec with versions is a selection among applications of its selectable versions, a field read through it has a common type of the versions' field types (6.3), and the measure types that meet there are of one family (3.3); a literal pin is the application of one version.

## 10. Demanded set, open keys, asked keys and change points

### 10.1 Demanded set

`demanded(Φ, e)` is the sequence of term occurrences, each a frame and a term with its outcome, that evaluation demands under the order of section 7: the occurrence `(Φ, e)` followed by the demanded sets of the occurrences its construct demands, in order:

- a literal, `self`, `instant`, a veto term, an application and a list literal: nothing further;
- a measure literal: for `ω = π`, the owner path; then, for a dynamic unit, the scale term in the owner's instance frame;
- a read of a parameter: the place of the parameter (7.1);
- the place of a parameter: the argument thunk, the term of the literal argument in the instance frame, the place of the request value (cases 3, 5 and 6 of 7.8), or the default term; then, when that is a value and there are predicates, the conditions the strict walk demands;
- the place of a request value: for a type of measures (a measure, a range or a list of these) the owner path at an origin `one(π)`, then the scales, when a value is given; otherwise nothing;
- a result, an element binder or an implicit read: the bound term in its frame, for a thunk that is not ready, and the root binding term in `Φ₀` for `root`;
- a projection: the instance term, then the term of the field in the instance's frame;
- a strict operator (`prim`, `range`, `lower`, `upper`, `member`, `++`, `top`, `entry`, `lookup`): for `fresh(G, π)`, the owner path first; then the operands up to and including the first veto that is not `missing`;
- `e in u`: the operand, then, when it is a value, the scale;
- `and`, `or`: the operands up to and including the first absorbing value;
- `choose`: the conditions scanned from the last up to the first that is true or vetoes, then the selected body, or the default when every condition is false;
- `is_veto(e)`: `e`;
- a list operator: the list; then, when it is a value: for `filter`, `sort`, `sum`, `product`, `unique` and `index` the element terms up to and including the first veto that is not `missing`; for `any` and `all` up to the first absorbing value; for `find` the conditions up to the first true or veto, then the read of `y` in the frame of the true one; for `first` and `last` the selected element; for `sum` with `own(F, π)`, the owner path before the elements.

The open-key analysis also reads occurrences that are not demanded, such as the body of a branch whose condition is not settled. `analyzed(Φ, e)` (10.2) is the sequence of all occurrences the analysis reads; `demanded(Φ, e)` is part of it. Occurrences that are analyzed but not demanded are not part of the demanded set.

The explanation of a result is exactly its demanded set, with every place once and links to what it read (7.1), presented in surface terms by the front end. Nothing outside the demanded set is part of the explanation.

### 10.2 Analyses

An **analysis** of a term in a frame is a triple `(out, K, A)`: the outcome `out`, the open keys `K`, and the asked keys `A ⊆ K`. `A` is empty when `out` is a value. Write `mk(out, K, A)` for the analysis with `A` replaced by `∅` when `out` is a value.

- The **open keys** over-approximate the unprovided keys of required parameters whose provision may change the outcome. A term is **settled** when `K = ∅`: then no extension of the request with such keys changes its outcome in the same frame (theorem 7).
- The **asked keys** over-approximate the open keys whose provision may turn a veto into a value. A term **can yield** when its outcome is a value or `A ≠ ∅`. `askOrOpen(a)` is `K` for a value and `A` for a veto. An analysis is **settled definitive** when it is settled and its outcome is a veto with a reason other than `missing`.

Both are over-approximations. `is_veto(a / b)` with `b = 0` provided has open keys `{a}`, yet it is `val(bool(true))` for every `a`; `a / b` with `b = 0` provided asks for `a`, yet no `a` yields a value. Their emptiness is what theorem 7 guarantees.

The combinators, used by the rules of 10.3:

- `settled(v) = (val(v), ∅, ∅)`; `fixed(r) = (veto(r), ∅, ∅)`.
- `strict(a₁ … aₙ, f) = mk(out, K, A)`: `out` by 7.4; `K = K₁ ∪ … ∪ K_{j-1}` with `aⱼ` the first settled definitive operand, or `K₁ ∪ … ∪ Kₙ` when there is none; `A = ∅` when some operand is settled definitive, else `askOrOpen(a₁) ∪ … ∪ askOrOpen(aₙ)`.
- `dependent(a, b)`, where `b` is computed from the value of `a`, and `b = a` when `a` vetoes: `mk(out_b, K_a ∪ K_b, A)` with `A = K_a ∪ A_b` when `a` is a value and `A = A_a` otherwise.
- `junction(β, a₁ … aₙ) = mk(out, K, K)`: `out` by 7.5 with `β` absorbing; `K = ∅` when some operand is settled with outcome `val(bool(β))`, else `K₁ ∪ … ∪ Kₙ`.
- `branch(c, b, d)`, for one condition `c` with body `b` and continuation `d`: when `c` is settled, `b` for `val(bool(true))`, `d` for `val(bool(false))`, `fixed(r)` for `veto(r)`; otherwise `mk(out, K_c ∪ K_b ∪ K_d, A)` with `out` by 7.6 and `A = K_c ∪ (A_b if b can yield) ∪ (A_d if d can yield)` when `b` or `d` can yield, else `∅`.
- `probe(a) = (val(bool(out_a is a veto)), K_a, ∅)`.

**Analyzed occurrences.** Each combinator reads the analyses of some of its arguments, in order:

- `settled` and `fixed` read nothing;
- `strict(a₁ … aₙ, f)` reads `a₁` to `aⱼ`, with `aⱼ` the first settled definitive operand, or all `n` when there is none;
- `dependent(a, b)` reads `a`, then `b` when `a` is a value;
- `junction(β, a₁ … aₙ)` reads `a₁` to `aⱼ`, with `aⱼ` the first operand settled with outcome `val(bool(β))`, or all `n` when there is none;
- `branch(c, b, d)` reads `c`; then, when `c` is settled, `b` for `val(bool(true))`, `d` for `val(bool(false))` and nothing for a veto; otherwise `b` and then `d`;
- `probe(a)` reads `a`.

An argument that is the analysis of an occurrence contributes that occurrence; an argument that is itself a combinator contributes the occurrences it reads. `analyzed(Φ, e)` is the sequence of the occurrence `(Φ, e)` with its outcome, followed by `analyzed` of each occurrence the rule of `e` (10.3) reads, in order. Each entry after the first has a parent: the entry whose rule read it. These are the reads of the entry (7.1).

### 10.3 The analysis of every term

- A literal, `self`, `instant`, an application, a list literal: `settled` of its value.
- `lit(n, F, u, ω)`: for `ω = π`, `dependent(π, scale)`; for `ω = none`, the scale's analysis; `scale` is `strict` over the scale term's analysis in the owner's instance frame for a dynamic unit, `settled` for a literal unit, with the outcome of 7.11.
- A parameter, by the case of 7.8:
  1. an argument: `refine` of the argument thunk's analysis;
  2. a literal argument: `refine` of the analysis of its term in the instance frame;
  3. a request value: `refine` of its reading: for a type without measures, its outcome with no open and no asked keys; for a type with measures, `strict` over the scales that are demanded, with the reading as its function; with owner path `π`, `dependent(π, ·)` of that analysis, for an empty list too;
  4. a default term: `refine` of the default term's analysis;
  5. the empty list: `refine` of `settled(list())`;
  6. missing: `mk(veto(missing({k})), {k}, {k})`.

  `refine(a)` is `a` when `a` vetoes or `φ` is empty, and otherwise `dependent(a, strict(check₁ … checkₙ, ↦ val(v)))`, where `checkᵢ` is the analysis of `cᵢ`, except that a condition with outcome `val(bool(false))` and open keys `Kᵢ` becomes `(veto(fk(mᵢ)), Kᵢ, Kᵢ)`.
- A result, an element binder, an implicit read: the analysis of the bound term in its frame. For the binding `root`: the analysis of the root binding term in `Φ₀`. For a ready thunk `v`: `settled(v)`.
- `e.l`: `dependent(e, field)`, with `field` the analysis of the term of the field `l` in the instance's frame.
- `prim(op, ē, ρ)`: `strict(ē, f)`; for `fresh(G, π)`, `dependent(π, strict(ē, f))`.
- `e in u`: `dependent(e, scale)`.
- `range`, `lower`, `upper`, `member`, `++`, `top`, `entry`, `lookup`: `strict` over the operands.
- `and(ē)`: `junction(false, ē)`; `or(ē)`: `junction(true, ē)`.
- `choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ)`: `branch(cₙ, eₙ, branch(cₙ₋₁, eₙ₋₁, … branch(c₁, e₁, e₀)))`.
- `veto(vk, m)`: `fixed` of its reason.
- `is_veto(e)`: `probe(e)`.
- A list operator other than `++` and `top`: `dependent(e, rest)` with the list `e` and `rest` by operator, over the element frames:
  - `map`: `settled` of the value;
  - `filter`, `sort`, `sum`, `product`, `unique` and `index`: `strict` over the element terms;
  - `any`: `junction(true, …)`; `all`: `junction(false, …)`;
  - `find`: `branch(c₁, ℓ₁, branch(c₂, ℓ₂, … branch(cₙ, ℓₙ, fixed(computation("no element matches")))))`, with `ℓⱼ` the analysis of the read of `y` in `Φⱼ`;
  - `first`, `last`: the analysis of forcing the element, or `fixed(computation("the list is empty"))`;
  - `sum` with `own(F, π)`: `dependent(π, ·)` of the `strict` above, on an empty list too; an empty `product`: `fixed(computation("the list is empty"))`.

The open and asked keys of a term whose value is an instance or a list cover which instance or list it is. Its fields and elements are terms with analyses of their own.

A vetoed term reports its asked keys as missing data. They may differ from the keys of its `missing(K)` reason, and may be empty while `K` is not: for `choose(veto(user, "a"); c ⇒ veto(user, "b"))` with `c` unprovided, the outcome is `veto(missing({c}))` with open keys `{c}` and no asked keys, because no value of `c` yields a value.

### 10.4 Change points

The change points of an evaluation are the instants where its outcomes may change between requests that differ only in their instant. For a request `σ` and an instant `s` in the request's offset, `σ[s]` is `σ` with instant `s` (7.2): the root `f₀` and the request values are those of `σ`, and the term `instant` evaluates to `val(date(s))`. `σ[s]` is well formed when `σ` is, because the sites of 7.2 do not depend on the instant. The root is fixed during a sweep: a request layer that chooses `f₀` by the instant splits a period where its choice changes and sweeps each piece with its own `f₀` (`SUGAR.md` 9).

An occurrence **is the instant** when its term is `instant`, or it is an implicit read and the bound term it reads, in its frame or at the root, is the instant: so are `?now` and `?effective` where nothing binds them, and `?effective` bound by `?effective := ?now`. An occurrence is **instant-independent** when no entry of its analyzed sequence (10.2) is the instant.

A **boundary occurrence** is an occurrence of one of these forms, where `a` is an occurrence that is the instant and the other operand `e'` is instant-independent:

- a comparison `prim(op, [a, e'], plain)` or `prim(op, [e', a], plain)` with `op ∈ { lt, le, gt, ge, is }`. When `e'` has outcome `val(date(d))`, its boundaries are, with `d⁺` the instant of `d` plus one microsecond (`shift_duration(d, 1/1000000)` of `d` in the request's offset): for `a` on the left, `d` for `ge` and `lt`, `d⁺` for `gt` and `le`; for `a` on the right, `d⁺` for `ge` and `lt`, `d` for `gt` and `le`; `d` and `d⁺` for `is` on either side;
- a membership `member(a, e')`. When `e'` has outcome `val(range(lo, hi))`, its boundaries are `lo` and `hi`.

When `e'` vetoes, a boundary occurrence has no boundaries: it is strict (7.4) and `a` never vetoes, so its outcome is that veto at every instant, and `a` adds no key.

A boundary is an instant in the request's offset. A date `d` used as a boundary stands for the instant of `d`, the start of its day in its offset for a calendar day (3.4), expressed in the request's offset: `shift_duration(s, span_duration(range(s, d)))` under `σ[s]`; the instant is the same, only its offset is the request's. Only a date at or after `s` gives boundaries: a date before `s` is no boundary greater than `s`, and neither is its `d⁺`, by the resolution of 3.4. A date whose instant the request's offset cannot express, and a `d⁺` that is not a representable date, give no boundary: such an instant is after every date in the request's offset (8.1).

An entry of an analyzed sequence that is the instant is part of its parent entry when that is a boundary occurrence with the entry as its operand `a`, or an implicit read that is the instant by it. Every other entry that is the instant is **unsegmented**, and so is a swept occurrence that is the instant.

The **swept occurrences** under `σ[s]` are the least set that contains the root occurrences (7.13) and, for every swept value: for `list(ℓ̄)`, each element thunk `ℓⱼ` that is a term in a frame; for `inst(i)`, the term of each field of `i` in its instance frame. A **swept value** is the value of a swept occurrence, or a ready element thunk of a swept value. The set is finite: every instance in it is the root instance, an instance made by an application in the frame of an instance of a definition listed later (6.2), an instance made by an application in a root binding term (finitely many), or a request row, and a request has finitely many keys; an instance met twice adds no occurrence. So the sweep covers the elements and fields of list and instance results, whose analyses are their own (10.3).

The **sweep** over a period `[t₀, t₁)`, with `t₀` the request's instant and `t₁` a date, compared as instants: while `s`, at first `t₀`, is before `t₁`, take the analyzed sequences of every swept occurrence under `σ[s]`. If an entry of them is unsegmented, the segmentation is refused. Otherwise collect the boundaries of every boundary occurrence in them; the segment ends at `s'`, the earliest boundary greater than `s`, or at `t₁` when there is none or when it is after `t₁`. Repeat from `s'`. So a period whose `t₁` is not after `t₀` has no segments, and nothing is analyzed for it. A period whose `t₁` is not a date, or that has more segments than the limit (6.6), is refused too. A boundary that comes from data needs no special case: `ge(?effective, start)` with `start` provided splits at the provided date.

## 11. The front-end boundary

The IR is a checked format: the front end writes every annotation, and the static semantics only checks them. The front end decides:

- the families of the program: which surface declarations form one family (3.3), with its units, their scales and their declarers, and the checks that all its scales measure from one base: a unit name shared by declarations of one lineage has one literal scale in all of them or is dynamic in all of them, and two declarations linked across versions share a literal unit (`SUGAR.md` 7);
- the declared types of every parameter, result and implicit parameter, unit sets and origins included, inferring them in dependency order with the IR's own typing steps (a result read through its own row parameter takes its declared type);
- the owner `ω` of every measure literal and fresh result, the descriptor `ρ` of every primitive, `ζ` of every sum, the definition set `D̄` of every projection, and the literal arguments `κ` of every application;
- the application names, and so the request keys;
- the lowering of every surface construct, the static checks that are not part of the IR (dimensions, keyed lists, constant folding, versions coverage, the selectable versions of a use), request validation, cycle-member naming, and the presentation of errors, values and units (`SUGAR.md`).

A front-end check never replaces an IR rule: a program the front end emits is accepted or rejected by the IR alone, and the IR's checker accepts exactly the programs that section 6 accepts.

## 12. Theorems

The theorems below give the twelve guarantees about Lemma:

| # | Guarantee | Theorem |
|---|---|---|
| 1 | **Answering.** Planning and intake always answer | 0 |
| 2 | **Acceptance.** Planning accepts exactly the valid programs within the limits, and otherwise says what is wrong and where; intake does the same for requests | 0 |
| 3 | **Termination.** A spec that plans always runs, within its bound | 0, 2 |
| 4 | **Soundness.** Every value has the type that planning gave it | 1 |
| 5 | **Veto provenance.** Every veto has a source that the rules name | 4 |
| 6 | **Stability.** More data never changes a settled outcome, and a veto that asks for nothing stays a veto | 7 |
| 7 | **Explanations.** An explanation is exactly what evaluation used | 5 |
| 8 | **Units and owners** never mix | 1, 6 |
| 9 | **Precision.** Exact arithmetic is exact; an approximate function gives the nearest value, or vetoes | 9 |
| 10 | **Change points.** Between two of them, results do not change | 8 |
| 11 | **Determinism.** The same program and request give the same answer | 3 |
| 12 | **List keys.** A key contains a value, no two entries of an index conflict, and a lookup finds the one that matches | 10 |

Stated for a plan of a program `P` (6.6) and an accepted request `σ` (7.2). A term that no answer for `σ` has an entry for is not spoken of.

0. **Answering.** `plan` and `intake` always answer. `plan` gives a plan exactly when the program is accepted (6.5), is not too large, and its bound is within the step limit and at most 1,073,741,823 (6.6), and otherwise the rejections of 6.6. `intake` accepts exactly the well-formed requests within the limits (7.2). `eval` always answers: it fails nowhere, takes at most the bound of its plan in steps, and its result is the answer (7.1) for the root places.
1. **Type soundness.** If an occurrence `(Φ, e)` is reachable under `σ` (7.13), `Φ` is well typed for `Γ` (7.13) and `Γ ⊢ e : T`, its outcome has type `T` at `Φ`: `val(v)` with `Φ ⊨ v : T`, or `veto(r)` with `r` one of the four reasons of 3.2. The frame of every reachable occurrence is well typed for a scope in which its term is typed: there are `Γ` and `T` with `Φ` well typed for `Γ` and `Γ ⊢ e : T`. Its corollaries:
   - a value of origin `one(π)` is owned by `π`'s instance; a value of origin `·` has no owner;
   - every scale evaluation demands (7.11) is evaluated in an instance of a declarer of the unit, and `e in u` reads the scale in the value's own owner, so with a dynamic unit it always finds it;
   - every measure operand value of a `keep` result has the result's owner or no owner.
2. **The answer exists.** For every accepted request there is an answer for the swept places (10.4), with at most as many entries as the bound, each of them swept or read by a later one. This follows from the ranking (6.2), the order of definitions, first-order application (1.3) and the finiteness of the request (5.5).
3. **Determinism.** Two answers for the same program and request agree on every place they share (7.1).
4. **Veto provenance.** Let an occurrence `(Φ, e)` have outcome `veto(r)`.
   - For `r = missing(K)`: there is a non-empty set of occurrences in `demanded(Φ, e)`, each a site of `missing` (3.2), whose keys union to exactly `K`. `K` is non-empty, and every key in `K` is unprovided and belongs to a required parameter.
   - For any other `r`: there is an occurrence in `demanded(Φ, e)` that is one of the sites of 3.2 and has exactly the reason `r`.
5. **Explanation faithfulness.** For an occurrence `(Φ, e)`, the places reached from it by demanded reads (7.1) are the places of `demanded(Φ, e)`, each once, with the outcome of that place.
6. **Dimension soundness.** Let `(Φ, e)` be as in theorem 1. In every entry of `analyzed(Φ, e)` of one of the forms below, the measure values the entry's rule reads are of one family `F`: the operand values of `prim(op, ē, ρ)` with `op ∈ { add, sub, lt, le, gt, ge, is, round, floor, ceil }`; the two end values of `range(e₁, e₂)`; the value and the range ends of `member(e, e')`; the body values of `sum`; the key values of `sort`; and the operand value of `e in u`, whose family is the family of `u`. The two ends of every range value of measures are of one family. It is a corollary of theorem 1: each of these forms is typed only with measure operands of one family (6.3), and value typing (7.13) gives each value the family of its type.
7. **Stability and intake.** Let `σ'` extend `σ` with values for keys that `σ` does not provide and such that every parameter that constrains the key (7.2) is required (5.1), with `σ'` well formed, and let `(Φ, e)` be reachable under `σ` and under `σ'`, with `Φ` the same frame under both: made in the same way, at the same place or parameter and for the same row or element number, with the same element bindings, and so for the frames and instances these name; with `Φ` well typed for `Γ` and `Γ ⊢ e : T`.
   - If `open(Φ, e)` is empty under `σ`, `e` has the same outcome under `σ'`.
   - If `e` vetoes under `σ` and `ask(Φ, e)` is empty, `e` vetoes under `σ'`. A vetoed result that reports no missing data never needs more data.
8. **Change points.** Let `s` be an instant in the request's offset, let the analyzed sequences of the swept occurrences under `σ[s]` (10.4) have no unsegmented entry, and let `s'` be the earliest boundary of their boundary occurrences greater than `s`. Then for every instant `s₁` in the request's offset with `s ≤ s₁ < s'`, or with `s₁ ≥ s` when there is no such boundary, the swept occurrences under `σ[s₁]` are those under `σ[s]`, and each has the same outcome, open keys and asked keys under both.

**Lemma (range order).** Every range value that a reachable occurrence yields or stores has `base(v_lo) ≤ base(v_hi)`: by range construction (7.12), request reading (7.8) and the primitive contract (8.1), the three sources of 3.1. It is not a corollary of theorem 1, as value typing (7.13) puts no order on range ends.

9. **Exact arithmetic is exact**, and an approximate function gives the result of 8.3.
10. **List keys.** Every key of an index matches some values, and no values match the keys of two of its entries. An `index` that gives a value holds the entries of every element, in order. A `lookup` that gives a value gives the instance of the entry whose key matches.

## 13. Where it is implemented and proven

- `core/src` (crate `lemma-core`): the functions `number`, `plan`, `intake`, `eval` and `change_points`, written in the subset of Rust that Charon and Aeneas translate to Lean. They are the only implementation. It has four parts, each of which uses only those before it: `math` (numbers and dates), `ir` (what a program is: sections 3.3, 4 and 5), `planning` (section 6) and `evaluation` (sections 7 to 10). Outside the crate, only `plan` makes a plan, and only `intake` makes what `eval` and `change_points` take: a request with the plan that accepts it. `plan` reports the rejections of 6.6; a cycle is reported as a violation of the ranking premise, and the front end names its members (`SUGAR.md` 10). `number` writes a program, as trees in postfix order (`ir::tree`), down as what `plan` takes; so far it covers the first piece of `plan-ir.md`. Source spans and the presentation of errors belong to the front end.
- `core/lean`: `Generated`, the Lean made from that Rust; `Specification`, the rules of this document and the theorems of section 12 as definitions and propositions about the generated functions; `Proofs`, the theorems that prove them.

Trusted without proof: Charon, Aeneas, the Rust compiler and Lean's kernel.
