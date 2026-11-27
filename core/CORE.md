# Lemma IR

This document defines the intermediate representation (IR) of Lemma: its values, types, terms, static semantics and dynamic semantics, and the theorems that hold of them. It records the decisions about the IR. The Lean implementation is what has to be right: this document is removed once it is. Section 13 says what the code and the proofs have of it now.

The IR is designed from the semantics, not from the surface syntax. The surface language is lowered into it by a front end; `SUGAR.md` gives that lowering and the static errors the front end reports. This document stands alone: nothing in it depends on how a term was written in the surface.

## 1. Commitments

**Decided, not yet worked out.** In the IR there is no difference between a data and a rule: everything is an expression. A value from outside is taken by `given`, which has a definition of its own. This document does not say that yet. Where it tells parameters from results, in commitments 1 and 2 and in the sections that follow, it describes the earlier design, which the Lean and the Rust have too. No guarantee may become weaker.

**Units of measure and tables, decided, not yet worked out.** Units are a concept of the IR: tables, with the structure of a list, as other tables are. Columns are constants, and so are the keys that a program refers to; other values and rows may come from data. Keys are optional: without them order and duplicates remain, with them no two overlap. Each table has one constant dimension. Each instance has its own table, so sizes may differ per row or per use, and one table never holds conflicting units. The tables of one measure share at least one unit with the same name and factor. Tables are proportional; an offset is an ordinary rule. A measure value is an amount in a measure, a table supplies unit sizes, and converting multiplies with one. The IR always qualifies a unit, as in `spec.type.unit`, also in a value that a request gives, and a conversion uses exactly the unit it names. An unqualified unit is only a shorthand of the front end, where one meaning is possible. Derived measures are covered by the tables: they may be declared from measures, such as money per period, and their units are the combinations of theirs. A name for a derived measure is optional, and what has one dimension combines. Ratios are an ordinary measure without a dimension, distinct from numbers, with `percent` and `permille` the same everywhere.

**Outcomes, decided, not yet worked out.** `given` has a definition of its own. A supplied value of the wrong shape is a veto, and so is one that a constraint refuses. Nothing supplied and no fallback is open, and so is a supplied value whose unit or constraint is open. A veto carries its origin. A veto is final: whatever reads a veto is that veto, unless its answer does not depend on it. There is no `is_veto`: an author avoids a veto by stating the condition, so that what would veto is not read.

This document describes the earlier design wherever it makes a term wait for a missing, misshapen or refused value (3.2, 5, 7, 10 and 12), has a veto without an origin (2, 3.2, 7 and 12), catches a veto (3.2, 5, 6, 7 and 10), speaks of families, units and owners (3, 4, 5, 6, 7, 11 and 12), or has lists and indices as structures apart from tables (3, 4, 6, 7 and 12).

1. **A definition is a function** from parameters to an instance. The instance holds the values of its parameters and the results it computes.
2. **Only parameters can be provided.** A result is never an argument and never a request value. This holds by construction: an application binds parameters only, and a request reaches open parameters only.
3. **The IR is first-order.** Every application names its definition statically. Instances and lists are values. A definition is never a value.
4. **The IR is total.** Every accepted program evaluates every accepted request (7.2) to an answer, within the bound its plan carries (6.6). One recursion is admitted, over the rows of a request (5.5), which is well founded because a request has finitely many rows. There is no other recursion.
5. **Evaluation is deterministic.** The same program and the same request give the same analysis and the same reads for every term.
6. **No identity beyond value.** An instance value is its definition, its path, its arguments with the frame they are evaluated in, and its implicit bindings. Evaluation is a function of the program, the request, the frame and the term. A frame is named by how it was made (7.1), so that it can be listed and referred to; two frames with the same contents give every term the same analysis.
7. **One instant, no system clock.** A request has one instant, with its offset (7.2): data of the request, supplied whole. `?now` and `?effective` are implicit parameters (5.4) whose root binding is that instant (6.4). A provider may bind `?effective` for a scope; `?now` is fixed (5.1), so it is the request's instant everywhere.
8. **Acceptance is static, evaluation cannot fail.** The static semantics (6) decides acceptance without evaluating any term. An accepted program evaluates, for every accepted request (7.2), every term it reaches to an analysis (3.2): a value, a veto, or the keys it waits for. A state that no rule covers is a failure of the evaluating function, not a result, and theorem 1 excludes it.

## 2. Notation

- `ℚ` is the set of exact rationals.
- `x̄` is a finite sequence `x₁ … xₙ`, in order. `[e₁, …, eₙ]` is a list.
- `?g` is an implicit parameter. `y. e` binds the element binder `y` in `e`.
- `Γ ⊢ e : T` is the typing judgment (6.3). `P, σ, Φ ⊢ e ⇓ a` is the evaluation judgment: in program `P` under request `σ`, term `e` in frame `Φ` has analysis `a` (3.2, 7.1). The program, the request and the frame are omitted where they are clear.
- Labels are the names of parameters, results, binders and applications. They are drawn from a table of the program; two labels are equal when they are the same entry.
- Metavariables: `a` is an analysis, `out` an outcome, `W` a non-empty set of keys that are waited for, `δ` an element of it: a key with what is wrong there, `W` the owners of a value, `O` the origins of a type, `d` a dimension, `G` a dynamic family, `op` a primitive operator, `m` a message, `κ` a literal argument, `Z` an answer, `kd` a family kind and `dir` a sort direction.

## 3. Values and outcomes

### 3.1 Values

```
v ::= bool(b)                    b ∈ { true, false }
    | num(q)                     q ∈ ℚ
    | ratio(q)                   q ∈ ℚ, a proportion: 25% is ratio(1/4)
    | text(s)
    | date(d)                    a calendar day or an instant, with its offset from UTC (3.4)
    | time(t)                    a time of day, with its offset from UTC (3.4)
    | meas(q, X, W)              q ∈ ℚ in the base of X, a family F or a dimension d; W the
                                 owners of the value, at most one per family (3.3)
    | range(v_lo, v_hi)          two values of one ordered kind or of one family, the
                                 range from v_lo inclusive to v_hi exclusive
    | list(ℓ̄)                    ordered elements, each a thunk (7.1); none of them a list
    | inst(i)                    an instance (7.1)
    | index((i, k̄)̄)              entries: instances, each with a key
```

A **key** is a sequence of parts. A part is a boolean, a text, a scalar, or a range of two scalars: the base of a value below, and of each end of a range. An index holds keys, not the fields they were made of, so no part has an owner.

`s` is a finite sequence of Unicode code points, surrogates excluded. A text literal holds no surrogate, and the number of its code points is within the limit of exact arithmetic (8.2): 6.3 types no other text literal. A request value that holds a surrogate has no shape (7.2).

`num`, `ratio`, `text`, `date` and `time` are the **scalars**. A scalar's kind is `number`, `ratio`, `text`, `date` or `time`.

A value carries no display unit. A ratio is a rational; a measure is a base magnitude with its owners. Which units a response shows a value in is not part of the IR (`SUGAR.md` 9).

The **base** of a value is what the primitives and the orderings read: `base(meas(q, X, W)) = num(q)`, and `base(v) = v` for every other value.

A range is built only by range construction (7.12), by reading a request value (7.8), and by a primitive that returns a range (8.2). All three store the ends with `base(v_lo) ≤ base(v_hi)`: the first two by their rules, the third by the primitive contract (8.1). That invariant is a lemma about these three sources (section 12, range order), not part of typing.

A list or an instance is a value even when some of its elements or fields are not: an instance whose result vetoes or waits is still an instance. Elements and fields are evaluated by need.

Every `meas(q, X, W)` has `X` a family of the program, or a dimension (3.3), and `W` a finite map from dynamic families to **owners**: thunks (7.1) of instances of an owner of the family.

### 3.2 Outcomes and waiting

Every term in a frame has an **analysis**: its outcome, or what it waits for.

```
a   ::= out | waits(W)           W a non-empty set of δ
out ::= val(v) | veto(m)
δ   ::= (k, missing)             k a request key
      | (k, shape)
      | (k, refused(m))
```

`m` is a message, a text. An **outcome** is a value or a veto, and both are final.

A **veto** says that there is no value for this data. An author's veto and a failed calculation are the same: they differ only in who wrote the message. Every veto is from one of these sites, each an occurrence of the form named, with its message:

- a primitive that returns `veto(m)` (8), with the primitive's message: an occurrence of `prim`, of `lit` and of `e in F.u` (the powers and products that make a scale, and the product and the quotient by it, 7.11), of `sum` and `product` (their folds, 7.10), or the place of a request value, which it sizes (7.8);
- a unit scale that is not greater than zero (7.11), "the scale of the unit is not positive": an occurrence of `lit`, `e in F.u`, or the place of a request value;
- "the list is empty": an occurrence of `product`, `first` or `last` of an empty list (7.10);
- "the count is not a whole number": an occurrence of `top` with a count that is not a whole number of at least zero (7.10);
- "no element matches": an occurrence of `find` with no matching element, or of `lookup` with no matching entry (7.10);
- "the key contains no value": an occurrence of `entry` with a range that contains no value (7.10);
- "duplicate key": an occurrence of `index` with entries that are not distinct (7.10);
- the predicate's message: the place of a parameter with a refinement predicate that is false for a value bound by an argument, a literal argument, a default term or the empty-list reading (7.8);
- its message `m`: an occurrence of the term `veto(m, T)` (7.7).

A term **waits** when there is no outcome yet: data that it needs is not usable. It waits for a set of keys, each with what is wrong there. Every element is from one of these sites:

- `(k, missing)`: the place of the request value of an open, required parameter (5.1) that the request does not give (7.8);
- `(k, shape)`: the place of a request value at `k` that has not the shape of its parameter (7.2, 7.8);
- `(k, refused(m))`: the place of a parameter with a refinement predicate, of message `m`, that is false for the value the request gives at key `k` (7.8).

The value that a request gives at `k` is **invalid** in the last two: when the place of its parameter waits for `k`. An invalid value is no veto, and it never becomes the default: it is no input yet. A value of the shape that cannot be read, or of which a check vetoes, is not invalid, also when another check is false: the parameter is that veto (7.8).

A term is **settled** when it does not wait. A term that waits **asks** for what it waits for. A term that needs the outcome of another waits with it, unless the rules of section 7 determine it without that outcome. More data (7.2) never changes what is settled: a value stays the same value, and a veto stays a veto (theorem 7).

Every veto is caught by `is_veto` (7.7). A term that catches a veto has handled it. Missing data is not a veto: of a term that waits there is no outcome, so `is_veto` of it waits too.

That a term is a veto is final; its message is part of the explanation. With more data an operand that comes earlier may veto too, with another message. No term reads a message.

An accepted request (7.2) is a hypothesis of the theorems: a request that does not fit the program or its limits is rejected before evaluation, and has no analyses.

### 3.3 Families, dimensions, units and owners

A **measure family** `F` has a kind `kind(F) ∈ { plain, duration, calendar }`, a list of units with distinct names, and a list of **declarations**. The scale of a unit says how many base magnitudes one of it is. It has one of three forms:

- A **literal unit** has a literal scale `q ∈ ℚ`, greater than zero.
- A **dynamic unit** has a non-empty set of **declarers**, definitions that each give it a scale term, evaluated per instance of that declarer. A family with a dynamic unit is **dynamic**. The **owners** of a dynamic family `G`, `owners(G)`, are the declarers of its units.
- A **compound unit** has a coefficient `q ∈ ℚ`, greater than zero, and factors `(Fᵢ, uᵢ)^nᵢ`, at least one: each a unit listed before it, with a whole exponent `nᵢ ≠ 0`. `(F', u')` is listed before `(F, u)` when `F'` is an earlier family, or `F' = F` and `u'` is an earlier unit. A family with a compound unit is a **compound family**: all its units are compound. So no compound family is dynamic.

**Dimensions.** A **base dimension** is `duration`, `calendar`, or a family of kind `plain` that is not compound. A **dimension** `d` is a finite map from base dimensions to whole exponents other than zero. The dimension `dim(F)` of a family is:

- for `kind(F)` `duration` or `calendar`: that base dimension, once;
- for a plain family that is not compound: `F`, once;
- for a plain compound family: the dimension of its units.

The dimension of a compound unit is the sum, over its factors, of `nᵢ · dim(Fᵢ)`. All compound units of a family have the family's dimension, and it is not empty. So two plain families that are not compound never share a dimension, whatever the names of their units.

**Base magnitudes.** A measure is a rational in a base. Every base dimension has one: the second for `duration`, the month for `calendar`, and otherwise that of the one family it is. The IR fixes two unit names, `second` and `month`, and checks that the families of these kinds measure from them (6.4). The base of a dimension is the product of the bases of its base dimensions, and the scales of compound units are relative to it. So base magnitudes of one dimension agree, whatever their families.

**Expansion.** Every unit `(F, u)` has an **expansion** `⟨c; (G₁, v₁)^m₁ … (G_k, v_k)^m_k⟩`: a coefficient, and distinct dynamic units in ascending order, each with an exponent other than zero.

- A literal unit of scale `q`: `⟨q; ⟩`.
- A dynamic unit: `⟨1; (F, u)^1⟩`.
- A compound unit: `c = q · Π cᵢ^nᵢ`, over the coefficients `cᵢ` of its factors; the exponent of a dynamic unit is the sum, over the factors, of `nᵢ` times its exponent there, and the unit is left out when that is zero.

A unit is **static** when its expansion has no dynamic unit: its scale is `c`. The **sizing families** `sizes(F, u)` are the families `Gⱼ` of the expansion: an owner is needed for each to know the scale (7.11). `sizes(U)` is their union over a set `U` of units of `F`, and `reach(F)` is `sizes` of all units of `F`. `dyn(U, G)` is the set of the dynamic units of `G` in the expansions of the units of `U`.

**Declarations.** A family is what the front end forms from the declarations of one lineage across versions and extensions (section 11, `SUGAR.md` 7). A **declaration** lists units of the family, each with what that declaration says of it: a literal scale, a compound scale, or that it is dynamic. Acceptance checks (6.4) that every declaration which lists a unit says of it what the unit's scale is, and that the declarations are connected through static units that they share. So all the scales of a family measure from one base.

**Owners.** A measure value `meas(q, X, W)` carries its owners `W`: for a dynamic family `G` in its domain, a thunk of the instance whose scales size the units of `G` for this value. The scale of a dynamic unit of `G` for the value is the value, in that instance, of the scale term that its definition gives the unit. Owners and scales are read lazily: only a measure literal, `e in F.u` and the sizing of a request value read a scale (7.8, 7.11), and each reads the owners of the sizing families of its units and no other. So a value written in a static unit reads no owner. A value read from an instance keeps the owners it has there, so a value read from a row keeps that row's scales.

Which instances size the values of a term is static. A measure type records it as its **origins** `O` (4.1), which give every dynamic family `G` one of:

```
O(G) ::= absent                  the values have no owner for G
       | one(π : D̄)              every value has as its owner for G the instance π evaluates
                                 to, an instance of one of the definitions D̄
       | several                 no static claim on the owner
π    ::= self | r | π.l⟨D̄⟩       r a parameter, a result or an element binder of the
                                 current scope, l a field label
                                 with its definition set D̄
```

The domain of `O` is the families that it does not give `absent`. A path is spelled by a term: `r` is a read and each `.l⟨D̄⟩` a projection (5.2), and `self` is a term too. In a type a path is written as its root and its labels, so that two paths are compared without a term. `one(π)` is written for `one(π : D̄)` where `D̄` does not matter.

- `absent`: the values have no owner for `G`.
- `one(π : D̄)`: the value's owner is the instance the path `π` evaluates to in the term's frame, an instance of one of the definitions `D̄`. `self` is the instance of the frame.
- `several`: the values may have different owners for `G`, or none. A value of such a type keeps the owners it has: a selection (`choose`, `find`, `first`, `last`, `lower`, `upper`, a list literal, `++`, `map`, `filter`, `sort`, `top`) returns the selected value unchanged. A value of origin `several` has no owner for `G` only when it comes from a result whose descriptor forgets it (6.3), from a request value read at origin `several` (7.8), or from a value without that owner typed at `several` by subsumption (4.2).

Two origins `one(π)` are equal when they are the same path: the same root and the same labels. The definition sets do not take part in this equality; `one(π : D̄) ≼ one(π : D̄')` when `D̄ ⊆ D̄'`. A scale is read only in a known owner, so `e in F.u` is typed only when `O(G)` is `one(π)` for every sizing family `G` of the unit (6.3). An accepted program never reads a scale in an instance that is not the value's owner for the unit's family.

**Where an owner comes from.** A value gets an owner where it is written: by a measure literal, by a request value, and by a result that names an owner for a family that no operand has. A computed value otherwise takes the owners of its operands: an operator may forget an owner, which makes the origin `several`, and never puts another in its place (6.3). This holds from the operands of an operator to its result. A value that is made a number, or goes into a family that the owner's family does not reach, no longer carries the owner, and a later operator may name another.

### 3.4 Dates, times and offsets

A date is a calendar day (`2025-03-01`) or an instant (`2025-03-01T10:00`). A time is a time of day (`09:00`). Each may be written with an offset from UTC (`+01:00`, `Z`) or without one.

- **The request's instant carries an offset, the request's offset** (7.2). An instant that a request gives without one is in UTC (`SUGAR.md` 9).
- **A date or a time written without an offset is placed in the request's offset.** This holds wherever it comes from: a literal, a provided value or a term of the front end's lowering. A date or time written with an offset keeps it.
- Instants and times have a resolution of one microsecond.
- An offset is a whole number of minutes, less than 24 hours either way.
- The **representable** dates are the calendar days of the years 0001 to 9999, and the instants on these days in their own offset. The representable times are those from 00:00 up to, and not including, 24:00. One with an offset has an offset as above. A primitive whose result would be another date vetoes.

**Dates are ordered as instants.** A calendar day is the instant its day starts in its offset. The order on dates is a total preorder. **Two dates are equal when each is at or before the other**: equality on dates is equality of instants, so a calendar day equals the instant its day starts, and two instants with different offsets are equal when they are the same instant.

**Times are ordered as instants of one day.** A time with an offset stands at its time of day less its offset, which may be before 00:00 or after 24:00: it is not turned into the range of a day. A time is at or before another when it stands so. This order is a total preorder, and **two times are equal when each is at or before the other**, so `10:00:00+01:00` equals `09:00:00Z`. Every two values of one ordered kind, and every two measures of one family, have an ordering.

**A date keeps the form it is written in.** A calendar day is ordered as 00:00 of that day and stays a day, also when it is moved by months; moved by a duration it is an instant (8.4). An instant keeps its time and its offset.

An offset is fixed.

## 4. Types

### 4.1 Types

```
k ::= number | ratio | text | date | time                 scalar kinds
R ::= scalar(k) | measure(F, U, O)                         k ∈ { number, ratio, date, time }
E ::= boolean | scalar(k) | measure(F, U, O) | range(R) | inst(D̄) | row(D) | index(D̄, P̄)
T ::= E | list(E)
M ::= measure(d, O)                                        an intermediate, of a dimension
P ::= h | range(h)                                         h ::= boolean | k | F, the type of a part of a key
```

- `measure(F, U, O)` is a measure of family `F` with origins `O` (3.3) that makes the units `U` available, a non-empty set of units of `F`. A unit of `U` is **usable** when `O(G)` is `one(π)` for every sizing family `G` of it; a static unit is always usable. A value of the type is written (7.11) and read with `e in F.u` (7.11) in the units of `U`, and requested (7.2) in its usable units.
- `measure(d, O)` is a measure of dimension `d` and of no family. It is the type of an **intermediate**: a product, quotient or power that goes into no family, and what is computed from such. A **term type** is a type `T` or an intermediate `M`. An intermediate is the type only of a primitive, and of an operand of a primitive, of `e in F.u` and of `is_veto`. No parameter, result, implicit, element binder, element, branch, veto term or key has it. Below, `T` stands for a type, and a rule that admits an intermediate says so.
- `range(R)` is a range whose ends have type `R`. A range of a measure family carries one unit set and the same origins for both ends.
- `inst(D̄)` is an instance of one of the definitions `D̄`, a non-empty set. A selection among applications of different definitions (for example of the temporal versions of a spec) has the type `inst` of all of them, and a field read through it has a common type of the field's types in them (6.3, projection).
- `list(E)` is a list of elements of type `E`. An element is not a list. How long a list may be is no part of its type: it is its length (6.3), evidence that is given with the program.
- `row(D)` is a row of the instance of the scope's frame: an instance of `D` that a row parameter of that instance (5.5) holds. It is the type that admits recursion over rows (6.2).
- `index(D̄, P̄)` is an index: instances of the definitions `D̄`, by keys whose parts have the types `P̄`. `F` stands for the bases of measures of family `F`, of any owners: keys of one family match by their base magnitudes.
- There is no function type and no record type: a field is read by projection on an instance type (6.3).

The **ordered types** are `scalar(number)`, `scalar(ratio)`, `scalar(date)`, `scalar(time)` and `measure(F, U, O)`. A measure is ordered by its base magnitude. Intermediates are compared by it too (6.3), but are no ordered type: no list is sorted by them and no range is of them.

### 4.2 Subsumption

The origins of one family are ordered by `o ≼ o`, `absent ≼ several`, and `one(π : D̄) ≼ one(π : D̄')` when `D̄ ⊆ D̄'` and `≼ several`. `O ≼ O'` when `O(G) ≼ O'(G)` for every dynamic family `G`. In particular `absent` and `one(π)` are not related: a value without an owner has none, and a value of origin `one(π)` has the owner `π` evaluates to. An operand without an owner for a family still fits a result at origin `one(π)` (6.3): it needs no instance, so it cannot disagree with `π`'s scales. That is the rule for the owners of a result, not a subsumption.

Unit sets are ordered by inclusion, reversed: a type that makes more units available is more specific, and subsumption forgets units. A typing judgment holds only for a well-formed type (6.3), so a type reached by subsumption has a unit set with a static unit (4.3); a common type below is a well-formed one.

Subsumption `T ≼ T'` is the least relation with:

- `T ≼ T`;
- `measure(F, U, O) ≼ measure(F, U', O')` when `U' ⊆ U` and `O ≼ O'`, and `range(measure(F, U, O)) ≼ range(measure(F, U', O'))` likewise;
- `list(E) ≼ list(E')` when `E ≼ E'`;
- `inst(D̄) ≼ inst(D̄')` when `D̄ ⊆ D̄'`, and `row(D) ≼ inst(D̄)` when `D ∈ D̄`;
- `index(D̄, P̄) ≼ index(D̄', P̄)` when `D̄ ⊆ D̄'`.

Nothing subsumes an intermediate, and an intermediate subsumes nothing.

A construct that needs one type for several terms (the branches of a `choose`, the elements of a list literal, the operands of `++`, the ends of a range) types them at a common type by subsumption: terms of different origins meet at `several`, and measure types of one family meet at their shared units. `measure(F, U₁, O₁)` and `measure(F, U₂, O₂)` have a common type exactly when `U₁ ∩ U₂` has a static unit, and the least one is `measure(F, U₁ ∩ U₂, O)`, with `O(G)` the origin `O₁(G)` and `O₂(G)` when they are equal and `several` otherwise. Measure types with no such unit have no common type, and neither have measure types of different families, also when their dimensions agree: a construct that needs one type for them is not typed. `absent` and `one(π)` therefore meet at `several`, never at `one(π)`, and soundness requires it: a value at `one(π)` has the owner `π` evaluates to (7.13), and `e in F.u` at `one(π)` reads the scale in that owner.

### 4.3 Well-formed types

A type is well formed in a scope `Γ` (6.3) when:

- every `measure(F, U, O)` names a family `F` of the program and a non-empty set `U` of units of `F`, the domain of `O` is within `reach(F)`, and `U` holds a static unit: every measure has a unit with a fixed value, in which every value of the type can be written, read and requested, whatever its owners (3.3, 7.2);
- every `measure(d, O)` has a dimension `d` that is not empty, of base dimensions of the program, with exponents from -1,024 to 1,024, and the domain of `O` is of dynamic families of the program;
- every `inst(D̄)` names a non-empty set `D̄` of definitions of the program;
- `row(D)` occurs only when `D` is the definition of `Γ`;
- every `index(D̄, P̄)` names a non-empty set `D̄` of definitions and families of the program, and only the last of `P̄` is a range: entries with one key but for a range are then in one order;
- `one(π : D̄)` occurs as `O(G)` only when the root of `π` is a field or a binder of the scope, or `self` in the scope of a definition, and only for a non-empty set `D̄` of owners of `G`, each of which, in a `measure(F, U, O)`, declares every unit of `dyn(U, G)`. That the instance of `π` is of one of `D̄` is checked where a value gets its owner (6.3).

The declared type of every parameter, result and implicit parameter is well formed, under lists and ranges too. That of a parameter has no `row(D)` except as the type `list(row(D))` of a row parameter (5.5). The declared type of an implicit parameter has, under lists and ranges too, no `row(D)` and no origin `one(π)`: it is read in frames of every instance.

### 4.4 Refinements

A parameter carries a refinement: an ordered list of predicates `(y. c, m)`, with `c` a boolean term over the binder `y`, which stands for the parameter's value, and `m` the predicate's message. A predicate holds when `c` evaluates to `val(bool(true))`. Refinements are checked when the parameter is read (7.8). They never affect typing: the static type of a refined parameter is its declared type.

### 4.5 What types do not carry

A measure type carries its dimension, that of its family or that of the intermediate. The dimension of a product, quotient or power is computed and checked (6.3). Where several families have one dimension, the term names the family that a result goes into. Types carry no display unit.

## 5. Programs and terms

### 5.1 Programs

```
program  ::= (def̄, families, implicits, f₀)            f₀ the root definition
def      ::= def D (p̄; r̄) with ?g₁ := e₁, …, ?gₘ := eₘ
p        ::= x : T [:= e] refine φ                   parameter, optional default term
r        ::= l : T = e                               result
family   ::= F : kind kd, units u₁ = s₁, …, uₙ = sₙ,           distinct names uᵢ
                          declarations δ₁, …, δₘ
s        ::= q                                              q ∈ ℚ a literal scale
           | D₁ ↦ e₁, …, Dₘ ↦ eₘ                            m ≥ 1 declarers Dⱼ, each with a
                                                            scale term eⱼ of Dⱼ
           | compound(q, (F₁, u₁)^n₁ … (Fₖ, uₖ)^nₖ)         a coefficient and factors (3.3)
δ        ::= (u₁ = σ₁), …, (uₖ = σₖ)                        units of the family, as one
σ        ::= q | compound(…) | dynamic                      declaration has them
implicit ::= ?g : T, root binding e
```

- Definition names are unique, and so are the labels of the parameters and results of one definition.
- Definitions are listed so that an application is of a definition listed before the one it occurs in (6.2).
- A request value is read by its parameter only (7.8): no other term has its place as a part.
- The names of the applications in the terms of one definition are distinct, and so are those of the applications in the root binding terms, which also differ from those in the terms of `f₀`. Definitions share no terms. So a request key belongs to one parameter of one application (7.2), and each version of a spec judges its own.
- A parameter's default term and its predicates may read the definition's parameters and results. The conditions of its predicates are distinct terms.
- A parameter is **required** when it has no default term and its type is not a list type. An open parameter that is not required never waits for a missing value of its own key: without a request value it reads its default term, or the empty list when it has a list type and no default term (7.8). The empty list is not a default term.
- A result's body may read the definition's parameters and results. The dependency relation must be well founded (6.2).
- The provider bindings `?gⱼ := eⱼ` of a definition are distinct implicits. They bind for the definition's own terms and for every application made from them (5.4).
- An implicit parameter has a declared type and a root binding, a term evaluated at the root (7.2). That of `?now` and of `?effective` is the term `instant`. It may be **fixed**: then no provider binds it (6.1), and every read of it is of its root binding. `?now` is fixed.

### 5.2 Terms

```
ω   ::= π                                       an owner: the instance a path evaluates to
ω̄   ::= (G₁ ↦ ω₁) … (Gₖ ↦ ωₖ)                    owners of a literal, of distinct families, ascending
X   ::= F | d                                   a family, or the dimension of an intermediate
η   ::= (G₁ ↦ τ₁) … (Gₖ ↦ τₖ)                    owners of a result, of distinct families, ascending
τ   ::= from(j) | ω | several                   that of operand j, a named one, or forgotten
ρ   ::= plain | meas(X, η)                      result of a primitive (7.11)
ζ   ::= k | meas(F, η)                          result of a sum, k ∈ { number, ratio }; η has no from(j)
κ   ::= lit | range(lit₁, lit₂)                  a literal argument: a term of the definition applied
dir ::= asc | desc                              direction of a sort

e ::= c                                         scalar or boolean literal
    | lit(n, F, u, ω̄)                           measure literal: magnitude n ∈ ℚ in unit u of F
    | self                                      the instance of the frame
    | x | r | y                                 parameter, result or element binder
    | ?g                                        implicit read
    | instant                                   the request's instant
    | e.l⟨D̄⟩ : T                                projection of field l; D̄ the definitions
                                                the operand may be an instance of
    | f[n](x̄ = ē; z̄ = κ̄) with ?ḡ := ē'           application named n
    | prim(op, ē, ρ)                            primitive op (8) on the bases of the operands
    | e in F.u                                  magnitude in unit u of F
    | range(e₁, e₂) | lower(e) | upper(e) | member(e, e')
    | and(ē) | or(ē)
    | choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ) : T         default e₀, branches in order, the last true wins
    | veto(m, T)                                    T the type it stands for
    | is_veto(e)
    | [e₁, …, eₙ] | e₁ ++ e₂
    | map(e, y. e') | filter(e, y. c) | sort(e, y. e', dir) | find(e, y. c)
    | any(e, y. c) | all(e, y. c)
    | sum(e, y. e', ζ) | product(e, y. e')
    | top(e, e') | first(e) | last(e)
    | entry(e, ē) | unique(e, y. e') | index(e, y. e') | lookup(e, ē)
```

`op(ē)` abbreviates `prim(op, ē, plain)`. In `from(j)`, `j` is the position of an operand (from 1). Name resolution is complete before the IR: every name is a parameter, a result or a binder of the scope, or a label. `e.l` stands for `e.l⟨D̄⟩` where the set `D̄` does not matter; the front end writes `D̄` on every projection (11). The count, the least, the greatest and the average of a list are not IR terms: the front end lowers the count to `sum(e, y. 1, number)` and the others to `sort`, `first`, `sum` and `choose` (`SUGAR.md` 6.5). A conversion `e as u` within one family is not an IR term either: a value carries no unit (3.1), so the front end lowers it to the operand (`SUGAR.md` 6.3).

`find` has a term `y` of its body's scope, the read of its binder: the element it gives is the analysis of that term in the frame of the element.

`member(e, e')` stays an IR term although `and(ge(e, lower(e')), lt(e, upper(e')))` has its analysis: it reads each operand once.

### 5.3 Application and instances

`f[n](x̄ = ē; z̄ = κ̄) with ?ḡ := ē'` makes an instance of `f`:

- It binds the parameters `x̄` to the terms `ē` of the caller's scope, and the parameters `z̄` to the literal arguments `κ̄`, measure literals that are terms of `f`'s own scope: they are evaluated in the new instance's frame, so the instance that sizes them is one the new instance knows. A bound parameter is **sealed**: no request key reaches it.
- The parameters it leaves unbound are **open**: each receives its request value, its default term or the empty list, or waits for its key (7.8).
- The bindings `?ḡ := ē'` are terms of the caller's scope, evaluated in the caller's frame. They bind for the new instance and everything below it, and `f`'s own providers bind inside them (5.4).
- Its instance's **path** is the path of the instance of the frame that evaluates the application, followed by `n`. A path is a sequence of segments, each a label or a position; a label is never equal to a position. No application occurs in the body of a list operator (6.1), so every application is evaluated in the frame of an instance or in the root's provider frame. The request key of an open parameter `x` of an instance is the instance's path followed by `x`. Two applications with different names make instances with different paths, so their open parameters have different keys.

An argument that reads, directly or through other members, the parameter it binds is a cycle (6.2). The ranking has one node per parameter of a definition, not per instance, so this holds also when the read goes through another instance of the same definition.

### 5.4 Implicit parameters and providers

`?g` reads the nearest binding of `g` in the dynamic scope:

- the root binds every implicit parameter of the program (7.2);
- an application's bindings `with ?g := e` bind `g` for the instance it makes and everything below it, at any depth, including list elements and request rows;
- a definition's provider `with ?g := e` binds `g` for the definition's own terms and everything below them. It is evaluated in the instance's frame with the bindings the instance received, so it may read the instance's parameters and results. A read of `?g` inside it reads the outer binding of `g`. One that the provider term itself reads is a cycle; in an argument of an application there, the ranking decides (6.2);
- inside an instance, the definition's providers are nearer than the application's bindings, and those are nearer than the caller's.

### 5.5 Recursion over rows

A parameter `x` of a definition `D` whose declared type is `list(row(D))` is a **row parameter**. It has no default term and no application binds it (6.3). It is read as 7.8 says: the list of the request rows for its key, instances of `D` one level down the request; the empty list when the request gives none; or waiting for its key when what the request gives there is invalid. A result of `D` may read fields of the elements of `x`, its own included. This is the recursion of 1.4: it terminates because a request has finitely many rows, and a row instance has rows only where the request gives them.

## 6. Static semantics

The static semantics accepts or rejects a program. It evaluates no term.

### 6.1 Scope

Every name in a term is a parameter or a result of the enclosing definition, an element binder in scope, an implicit parameter, a field label, a definition, a family or a unit of a family. A factor of a compound unit names a unit listed before it, a declaration names units of its family, and the families of `ω̄` and of `η` are dynamic and ascend. Every index is in range: an application binds distinct parameters of its definition, its providers bind distinct implicits, and a definition's providers bind distinct implicits; none of them binds a fixed implicit (5.1). Premises of scope are too: `from(j)` names an operand; `self` and the list operators with a body occur only in the scope of a definition, and `instant` only in the root scope; a literal argument is a measure literal or a range of two, of the scope of the definition applied; an application in the terms of a definition is of one listed before it. Within a definition, the binders of list operators have pairwise distinct labels, and each differs from the binders of its predicates. A binder needs no distinctness from the labels of the parameters and results: a parameter read, a result read and a binder read are different terms (5.2), and so are the roots of paths. So no binder shadows another, and no origin typed against one binder is read against another. No application occurs in the body of a list operator (the `e'` or `c` of `y. e'` or `y. c`); its list operand may hold applications.

### 6.2 The ranking

The ranking is stated over the program alone: the reads of a projection are fixed by the definition set it carries (5.2), so they do not depend on a typing derivation.

The dependency graph has a node per parameter and per result of every definition, a node per implicit parameter, and a node per dynamic unit of every family. Its edges are the reads of each node's terms:

- of a parameter: its default term, its predicates, the paths of the origins `one(π)` of its declared type, and every dynamic unit in the expansion of a usable unit of a unit set in its type (a request value and a literal argument are sized with them only there, 7.2, 7.8);
- of a result: its body;
- of an implicit `?g`: its root binding term and every provider term that binds `g`, in a definition or in an application;
- of a dynamic unit: its scale terms, one per declarer.

A term reads: the node of a parameter or result it names; the node of `?g` for `?g`; for `e.l⟨D̄⟩`, the node of field `l` of every definition in `D̄`; for `lit(n, F, u, ω̄)` and `e in F.u`, the node of every dynamic unit in the expansion of `(F, u)`; for every owner `ω` that a term names, in `ω̄` or `η`, the reads of the term that spells it; and whatever its subterms read. An application's arguments and providers are not read by the term that contains the application, because an application reads nothing (7.9): the edges of an argument `xᵢ = eᵢ` of an application of `f` go from `f`'s parameter `xᵢ` to the reads of `eᵢ`, and those of a provider binding `?g := e'` from `?g` to the reads of `e'`.

That there is no cycle is shown by a **ranking**, which is no part of the program: it is evidence that the front end gives with it. It has a **rank** and a **layer** for every term, a rank for every implicit, a rank for every dynamic unit, and a rank and a layer for every variable of a scope, which what the variable is bound to is below. The rank of a parameter is that of its place. A term `e` is **below** a term `e'` of the same definition when its rank is lower, or the ranks are equal and its layer is lower. The program is **ranked** when:

- every part of a term is below it, and so are, for a read of a parameter or a result, the term of that field; for a parameter, its predicate conditions; for a list operator, its body;
- a dynamic unit has a higher rank than each of its scale terms; and a lower one than every `lit` and `e in F.u` whose unit has it in its expansion, and than the place of the request value of a parameter whose type has a usable unit with it. The term that spells an owner `ω` is a part of the term that names it, and one that spells the path of a declared origin is below the place of the request value. An owner that a value carries is read where a scale is (7.11): like an element of a list, it was named where the value was made, and is lower than what reads the value;
- what is read in another instance has a lower rank: for a projection, the term of the field in every definition of `D̄`; for `?g`, the implicit `g`, which has a higher rank than its root binding term and than every provider term that binds it; for a parameter `x`, the terms that bind `x` in the applications of its definition;
- **recursion over rows**: for a projection `t.l` with `t` of type `row(D)`, the term of the field has a rank that is not higher;
- **elements**: the value of a list term holds elements that are places (7.1); a read of an element binder `y` evaluates one of them. The binder of a list operator is not below the list operand. The binder of a predicate of a parameter `x` has at least the rank of `x`; the default term of `x`, the place of its request value and the terms that bind it have a lower rank than `x`. A scope inside another has all its variables, with levels that are no lower.

Every place is then evaluated from places that are lower in one order: by rank, then by the instance, a row being lower than the instance that holds it, then by layer. So no place is begun twice, and evaluation ends.

Separately, the definitions are listed so that an application in the terms of a definition `D` (its default terms, predicates, result bodies, provider terms, and the scale terms `D` declares, as in 7.2) is of a definition listed before `D`.

This is the only cycle check. Reference cycles between data, between rules, through rows, scales, origins and providers are all cycles of this graph.

### 6.3 Typing

`Γ` is a scope: the current definition `D` and the types of the element binders in scope, or the **root scope** `Γ_root`, which has no definition and no binders and is the scope of a root binding term (6.4). No rule types `self` in `Γ_root`, so no path from `self`, a field or a binder is typed there. Every judgment `Γ ⊢ e : T` holds only for a type `T` well formed in `Γ` (4.3): a rule below applies only when the type it gives is well formed. So a result whose unit set has no static unit is not typed. The rules, one per term:

**One type.** Every term has at most one type: `veto`, `choose`, a projection and a list literal carry the type they have, which the front end writes (11). Where a rule below needs a term of a type `T` and names no other relation, a term of a type `T' ≼ T` serves (written `Γ ⊢ e ≼ T`); no types are joined. The operands of a primitive are read at their own types.

**Literal.** `c : boolean` or `c : scalar(k)` for its kind, when `c` is a literal that a program may hold: a number or a ratio is within the limit of exact arithmetic (8.2); a text holds no surrogate (3.1), and the count of its code points is a number within that limit, so the count has at most 32,768 bits; a date or a time is representable, and an offset that it is written with is one that 3.4 admits.

**Measure literal.** `lit(n, F, u, ω̄) : measure(F, U, O)` when `n` is within the limit of exact arithmetic (8.2), `u ∈ U`, the families of `ω̄` are within `reach(F)` and hold every sizing family of `u`, and for every dynamic family `G`:

- `ω̄` names no owner for `G`, and `O(G) = absent`; or
- `ω̄` names for `G` a term `ω` that spells `π`, with `Γ ⊢ ω : inst(D̄')`, and `O(G) = one(π : D̄)` with `D̄' ⊆ D̄`.

Well-formedness makes every definition of `D̄` an owner of `G` that declares the units of `dyn(U, G)`. The same holds of every other owner `ω` below. `self : inst([D])` with `D` the definition of `Γ`.

**Parameter, result, binder.** A parameter or a result has its declared type. An element binder has the element type of its list.

**Implicit read.** `?g` has its declared type.

**Projection.** `e.l⟨D̄⟩ : T` when `Γ ⊢ e : inst(D̄)`, `l` is a field of every `D' ∈ D̄`, and `lift_e(T_{D'.l}) ≼ T` for each, where `T_{D'.l}` is the declared type of `l` in `D'`. `lift_e` maps `row(D')` to `inst([D'])`. It maps each origin of a callee type into the caller: `absent` and `several` stay; `one(self)` becomes `one(e)` and `one(p.l̄)` becomes `one(e.p⟨D̄⟩.l̄)` when `e` is a path, where the new segment `p` carries the projection's definition set `D̄` and the segments of `e` and `l̄` keep theirs; both become `several` when `e` is not a path.

**Application.** `f[n](x̄ = ē; z̄ = κ̄) with ?ḡ := ē' : inst([f])` when:

- `x̄` and `z̄` are distinct parameters of `f`, none of them a row parameter;
- each argument `eᵢ` is a veto term `veto(m, T)`, of any type well formed in the caller's scope, or has type `T_{xᵢ}` with `T_{xᵢ}` without an origin `one(π)` for any family: a parameter whose type has such an origin is bound by a literal argument `κ` or a veto term, or left open;
- each `κⱼ` is a measure literal, or a range of two, of `f`'s own scope, with the type `T_{zⱼ}` there;
- each `e'ₖ : T_{gₖ}`.

**Primitive.** `prim(op, ē, ρ)` with `Γ ⊢ eᵢ : tᵢ`, each a term type. Below, `number` and `ratio` stand for `scalar(number)` and `scalar(ratio)`. The **dimension** of an operand is `dim(F)` for `measure(F, U, O)`, `d` for `measure(d, O)`, and empty for `number` and `ratio`.

*The owners of a result.* For `ρ = meas(X, η)`, an operand **has** a family `G` when the origin of its type for `G` is not `absent`. When `X` is a family `F`, the families of `η` are within `reach(F)`; every family that some operand has is in `η`, unless `X` is a family that does not reach it. The origins `O` of the result are, for every `G`:

- `η` gives `from(j)`: every operand that has `G` has `one(π : D̄ᵢ)` for one path `π`, operand `j` is one of them, and `O(G) = one(π : D̄)` with every `D̄ᵢ ⊆ D̄`;
- `η` gives `ω`: no operand has `G`, `ω` spells `π` with `Γ ⊢ ω : inst(D̄')`, and `O(G) = one(π : D̄)` with `D̄' ⊆ D̄`;
- `η` gives `several`: `O(G) = several`;
- `G` is not in `η`: `O(G) = absent`.

So an owner that an operand has is kept or forgotten, and no other is put in its place. The **result type** of `meas(F, η)` is `measure(F, U, O)`, and that of `meas(d, η)` is `measure(d, O)`.

| `op` | operands `t̄` | `ρ` | type |
|---|---|---|---|
| every `op` except `shift_*` and `span_*` | every `tᵢ` is `boolean` or `scalar(kᵢ)`, and `op` takes these kinds to `t` in the operator table (8.2), a result `range(k)` being the type `range(scalar(k))` | `plain` | `t` |
| `add`, `sub` | `(measure(F, U, O₁), measure(F, U, O₂))` | `meas(F, η)` | `measure(F, U, O)` |
| `add`, `sub` | `(measure(d, O₁), measure(d, O₂))` | `meas(d, η)` | `measure(d, O)` |
| `lt`, `le`, `gt`, `ge`, `is` | `(measure(F, U, O₁), measure(F, U, O₂))`, or `(measure(d, O₁), measure(d, O₂))` | `plain` | `boolean` |
| `mul`, `div` | one operand a measure `measure(F, U, O₁)`, the other `number` or `ratio`, the measure first for `div`; `U'` any set of units of `F` | `meas(F, η)` | `measure(F, U', O)` |
| `mul`, `div` | one operand an intermediate `measure(d, O₁)`, the other `number` or `ratio`, the intermediate first for `div` | `meas(d, η)` | `measure(d, O)` |
| `mul`, `div` | as the two rows above, and `G` another family with `dim(G)` the dimension of the measure | `meas(G, η)` | `measure(G, U, O)` |
| `mul`, `div` | both operands measures; or `div` of a `number` by a measure; with `d` the sum, for `div` the difference, of the dimensions, empty | `plain` | `scalar(number)` |
| `mul`, `div` | as the row above, with `d` not empty | `meas(d, η)` | `measure(d, O)` |
| `mul`, `div` | as the row above, and `G` a family with `dim(G) = d` | `meas(G, η)` | `measure(G, U, O)` |
| `pow` | `(t₁, number)` with `t₁` a measure or an intermediate, `e₂` a literal of a whole number `n`, and `d`, `n` times the dimension of `t₁`, empty | `plain` | `scalar(number)` |
| `pow` | as the row above, with `d` not empty | `meas(d, η)` | `measure(d, O)` |
| `pow` | as the row above, and `G` a family with `dim(G) = d` | `meas(G, η)` | `measure(G, U, O)` |
| `abs` | `(measure(F, U, O₁))` | `meas(F, η)` | `measure(F, U, O)` |
| `round`, `floor`, `ceil` | `t₁ = measure(F, U, O₁)`, and an optional step `t₂ = measure(F, U, O₂)` | `meas(F, η)` | `measure(F, U, O)` |
| `shift_duration`, `shift_calendar` | `t₁ = scalar(date)`, `t₂` a measure or an intermediate whose dimension is `duration`, respectively `calendar`, once | `plain` | `scalar(date)` |
| `span_duration`, `span_calendar` | `t₁ = range(scalar(date))`, or for `span_duration` also `range(scalar(time))`, and `G` a family with `dim(G)` `duration`, respectively `calendar`, once | `meas(G, η)` | `measure(G, U, O)` |

No other combination is typed. In particular: `add`, `sub` and the comparisons take measures of one family, or two intermediates of one dimension, never a measure of a family and an intermediate; no row takes a range of measures; `mod`, the approximate functions and a power whose exponent is no literal whole number take no measure; `abs` and the roundings take no intermediate; a ratio is not divided by a measure; and a shift is typed only with a measure of the matching dimension, never with a plain number. Every measure row reads its measure operands as base magnitudes, which are numbers, so the base operands fit the operator table (8.2), and every row of `meas(X, η)` has a primitive result of kind `number` there. Where a row names one unit set `U` for several operands and the result, the operands are typed at their shared units (4.2). In the other rows only the base magnitude of a measure operand is read, so its unit set is its own, and `U` of a result in `G` is any unit set of `G`.

**Magnitude.** `e in F.u : scalar(number)` when `u` is a unit of `F`; `Γ ⊢ e : measure(F, U, O)` with `u ∈ U`, or `Γ ⊢ e : measure(d, O)` with `d = dim(F)`; and for every sizing family `G` of `(F, u)`, `O(G) = one(π : D̄)` and every definition of `D̄` declares every dynamic unit of `G` in the expansion.

**Ranges.** `range(e₁, e₂) : range(R)` when `Γ ⊢ e₁ : R` and `Γ ⊢ e₂ : R` (so the ends of a measure range have the same origins, by subsumption `several` where they differ). `lower(e) : R` and `upper(e) : R` when `Γ ⊢ e : range(R)`. `member(e, e') : boolean` when `Γ ⊢ e : R₁` and `Γ ⊢ e' : range(R₂)` with `R₁` and `R₂` the same scalar kind, or `measure(F, U, O₁)` and `measure(F, U, O₂)`: measures of one family at one unit set.

**Junctions.** `and(ē) : boolean` and `or(ē) : boolean` when every `eᵢ : boolean`.

**Choice.** `choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ) : T` when every `cᵢ : boolean` and every `eᵢ : T`, `e₀` included.

**Veto.** `veto(m, T) : T`.

**Veto probe.** `is_veto(e) : boolean` when `Γ ⊢ e : T` for some term type `T`.

**Lists.** `[e₁, …, eₙ] : list(E)` when every `eᵢ : E` (any `E` for `n = 0`). `e₁ ++ e₂ : list(E)` when `e₁ : list(E)` and `e₂ : list(E)`.

**List operators.** Let `Γ ⊢ e : list(T)` and `Γ, y : T` the scope of the body. `esc_y` replaces every origin `one(π)` whose path mentions `y` by `several`.

- `map(e, y. e') : list(esc_y(T'))` when `Γ, y : T ⊢ e' : T'` and `T'` is not a list type.
- `filter(e, y. c) : list(T)`, `any(e, y. c) : boolean`, `all(e, y. c) : boolean` and `find(e, y. c) : T`, when `Γ, y : T ⊢ c : boolean`.
- `sort(e, y. e', dir) : list(T)` when `Γ, y : T ⊢ e' : T'` with `T'` ordered.
- `sum(e, y. e', ζ)` when `Γ, y : T ⊢ e' : T'` and: `ζ = k` with `T' = scalar(k)`, type `scalar(k)`; or `ζ = meas(F, η)` with `T' = measure(F, U, O')`, type `measure(F, U, O)`, where the families of `η` are within `reach(F)` and for every `G`: `η` gives `ω`, spelling a path `π` that does not mention `y`, `O'(G)` is `absent` or `one(π)`, and `O(G) = one(π : D̄)` as for a literal; or `η` gives `several` and `O(G) = several`; or `G` is not in `η`, `O'(G) = absent` and `O(G) = absent`.
- `product(e, y. e') : scalar(k)` when `Γ, y : T ⊢ e' : scalar(k)` with `k ∈ { number, ratio }`.
- `top(e, e') : list(T)` when `Γ ⊢ e' : scalar(number)`. `first(e) : T`, `last(e) : T`.
- `unique(e, y. e') : boolean` when `Γ, y : T ⊢ e' : index(D̄, P̄)`, and then `index(e, y. e') : index(D̄', P̄)` when `D̄ ⊆ D̄'`.

**Indices.** `h(T)` is `boolean` for `boolean`, `k` for `scalar(k)` and `F` for `measure(F, U, O)`.

- `entry(e, e₁, …, eₙ) : index(D̄, P₁ … Pₙ)` when `Γ ⊢ e : inst(D̄)`, and for every `j`: `Γ ⊢ eⱼ : T` with `Pⱼ = h(T)`, or `Γ ⊢ eⱼ : range(R)` with `Pⱼ = range(h(R))`.
- `lookup(e, e₁, …, eₙ) : inst(D̄)` when `Γ ⊢ e : index(D̄, P₁ … Pₙ)` and for every `j`: `Γ ⊢ eⱼ : T` with `Pⱼ = h(T)` or `Pⱼ = range(h(T))`.

**Paths.** The front end writes the term that spells the path of an owner `ω` and of a parameter's declared origin. A path `π` is typed as the term it spells: `self : inst([D])` with `D` the definition of `Γ`, `r` as a parameter, result or binder, and `π.l⟨D̄⟩` as a projection.

**Lengths.** A program is accepted with **lengths** `λ`, evidence like the ranking: a number for every term and every variable of a list or an index type, which no list or index that it is can exceed. With `N` the greatest number of rows and elements of a request (6.6), they are right when:

- `[e₁, …, eₙ]` has at least `n`; `e₁ ++ e₂` at least `λ(e₁) + λ(e₂)`; `map`, `filter`, `sort` and `top` of `e` at least `λ(e)`;
- `entry` has at least 1; the body of `unique` and `index` has at most 1, and `index` of `e` at least `λ(e)`;
- an element of a list that is an index has one entry at most: such a term of a list literal and such a body of `map` have at most 1, and a binder, `find`, `first` or `last` of such a list has at least 1;
- a `choose` has at least the length of its default and of each body;
- the variable of a list operator on a list of indices has at least 1, and a read of a variable has at least the length of the variable;
- a read of a parameter or a result, and a projection, have at least that of the term of the field, in every definition of `D̄`; `?g` at least that of its root binding and of every provider term that binds it;
- the place of a list parameter has at least that of its default term and of every argument that binds it, and at least `N` when a request can give it (7.2); the binder of its predicates at least that of its place.

### 6.4 Program well-formedness

A program is well typed when:

1. every declared type is well formed (4.3);
2. every family is well formed (3.3):
   - its units have distinct names; every literal scale and every coefficient is greater than zero and within the limit of exact arithmetic (8.2); every compound unit has at least one factor, each with an exponent other than zero;
   - a family with a compound unit has only compound units; their dimensions are one, which is not empty, and for `kind(F)` `duration` or `calendar` it is that of the kind;
   - every exponent of a factor, of the dimension of a unit and of an expansion is from -1,024 to 1,024, and the coefficient of every expansion is within the limit of exact arithmetic (8.2);
   - every unit is listed by a declaration; every declaration that lists a unit says of it what its scale is: the same literal number; the same compound, its coefficient and its factors in their order; or `dynamic` for a unit with declarers; and the declarations are connected: from any one a chain leads to any other, in which each shares a static unit with the next;
   - every family of kind `duration` that is not compound has the literal unit `second` of scale 1, and every one of kind `calendar` that is not compound the literal unit `month` of scale 1; a unit name that two families of one of these kinds have is dynamic in both, or static in both with one scale;
   - every scale term is typed `scalar(number)` in the scope of its declarer;
3. a parameter whose declared type has an origin `one(π : D̄)` for some family, under lists and ranges too, has `π` typed `inst(D̄')` with `D̄' ⊆ D̄` in the definition's scope; no declared type of a parameter is an index type or a list of one: no request gives an index; every default term has its parameter's declared type, every predicate condition is typed `boolean` with `y` of the parameter's declared type, and every result body has its result's declared type;
4. every provider term of a definition has the declared type of its implicit, typed in the definition's scope;
5. every root binding term has the declared type of its implicit, typed in the root scope `Γ_root` (6.3): it reads no parameter, result or binder, and contains no list operator with a body (`map`, `filter`, `sort`, `find`, `any`, `all`, `sum`, `product`, `unique`, `index`); the term `instant : scalar(date)` occurs only in the root scope;
6. every parameter `x` of an instance type of a definition `f` has a default term, or every application of `f` binds `x` and no parameter of the program has a type `list(inst([f]))` or `list(row(f))`; and every parameter of `f₀` of an instance type has a default term. So no instance reads `x` as required (5.1), so no request value reaches it and nothing waits for its key;
7. scopes and indices are as 6.1 requires.

### 6.5 Acceptance

A program is **accepted** with a ranking and lengths when it is well typed (6.4), ranked by the ranking (6.2), and the lengths are right (6.3). Acceptance depends on no request: the ranking holds for requests of every depth, and the lengths for every request within the limit `N`.

A cycle is a violation of the ranking premise (6.2).

### 6.6 Limits, the bound and the plan

Planning takes a program, its ranking (6.2), its lengths (6.3) and **limits**: the greatest number of steps of an evaluation, and the greatest number `N` of rows and of elements of other lists of a request, together. A plan holds for its limits, and `intake` rejects a request beyond them (7.2).

The **bound** of a program under the limits is a number of steps that no accepted request exceeds. It counts frames and places: the sum, over the scopes, of one more than the number of terms of the scope, times the greatest number of frames it can have.

- A term has one scope: its definition, the provider terms of its definition, the root binding terms, the predicate of a refinement, or the body of one list operator.
- The frames of a scope are counted first with the constructs that make them. The root's definition has one for the root instance. An application makes one instance per frame of its scope, so a definition has as many as the scopes of its applications have frames, with their number of applications of it. A definition that is the element definition of a list parameter has, beside those, `N`. The provider terms of a definition and the predicates of a parameter have one frame per instance; the root binding terms have one. The body of a list operator has as many as the scope of the operator, times the length of its list (6.3).

That last number is too high for a list that each of many instances has: an element of a list of the request is in one list, so over all instances together a list operator has no more elements than the request. **Passes** lower it. Beside `frames(s)` for a scope, two numbers are counted for a term `e`, over the frames of its scope together:

- `len(e)`, at least the sum of the lengths of the lists that are the value of `e`;
- `uses(e)`, at least, for any one instance, the number of frames in which it is the value of `e`, plus the number of elements of lists that are the value of `e` that have it as their value.

At first, with `s` the scope of `e`, `len(e)` is `frames(s)` times `λ(e)` (0 for a term that is no list), and `uses(e)` is `frames(s)` times `λ(e)` for a list of instances, `frames(s)` for an instance, and 0 otherwise: their limits by the lengths. A pass replaces every number by the least of itself and, all in the numbers before the pass: for `len` and `uses`, that limit, and what the rule of the term gives if it has one; for `frames` of the body of a list operator on the list `e`, `len(e)`. There are at most 1,024 passes, and one that changes nothing is the last. In the rules, `#` is `len` in a rule of `len` and `uses` in a rule of `uses`:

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

A program whose bound is above the step limit, or above 1,073,741,823, is rejected. So is a program that is too large: one with more than 1,048,576 terms, scopes, definitions, implicit parameters or families, a definition with more parameters or results than that, a parameter with more predicates, a family with more units, declarations, entries of declarations or factors of units, a term with more operands, branches or owners, or whose type has more units or more origins, or a length above 1,073,741,823; of such a program nothing else is reported. Otherwise `plan` gives, for every term, definition, implicit parameter and family and for the program as a whole, the first kind of premise that does not hold there: of scope (6.1), of ranking (6.2), of typing (6.3, 6.4), of lengths (6.3). Of a program whose premises all hold it gives its plan with the bound, or that the bound is above the limit.

## 7. Dynamic semantics

### 7.1 Frames, instances, thunks and places

- A **thunk** is a ready value, or a term with the frame it is evaluated in. Forcing a thunk gives `val(v)` for a ready value `v`, and otherwise the analysis of its term in its frame.
- An **implicit binding** binds an implicit `g` to a thunk, or to the marker `root`, which stands for the root binding of `g` (7.2).
- An **instance** `inst(f, p, A, E)` has a definition `f`, a path `p`, its bound parameters `A` (each a thunk, or a literal argument `κ`), and the implicit bindings `E` it received: its application's bindings, as thunks in the caller's frame, before the caller's bindings.
- A **frame** `Φ = (i, E, B)` has an instance `i`, implicit bindings `E` and element bindings `B`. The **instance frame** of `i = inst(f, p, A, E)` is `(i, E_f ++ E, [])`, where `E_f` binds each provider `?g := e` of `f` to the thunk of `e` in the frame `(i, E, [])`.
- Lookups take the nearest binding: the first in `E`, the last in `B`.

**Places.** A place `(Φ, e)` is a term `e` in a frame `Φ`. A parameter `x` has a place of its own in the instance frame of every instance, `(Φᵢ, x)`: it has the analysis of 7.8, and every read of `x` reads it. So has its request value, which the place of `x` reads (7.8). A frame is made in exactly one way: as the root's (7.2), for the instance of an application at one place, for one row of one parameter of one instance, for the predicates of one parameter of one instance, as the provider frame of an instance, or for one element of a list operator at one place. It is named by that. So a place is named too, and a term evaluated in one frame is one place, however often it is read. Evaluating one place, once, is one **step**.

**Answers.** An **answer** for a program, a request and a set of places is a finite sequence of entries. An entry is a place and its analysis (3.2). Every place has at most one entry; every place that the rule of an entry's term reads (10.3) has an entry earlier in the sequence; the analysis of an entry is what that rule gives from the analyses of the places it reads; and the places of the set have entries. An answer lists a place once, so the places below two readers of it are not repeated. It holds no reads.

By induction over the sequence, two answers for the same program and request give every place they share the same analysis. So "the analysis of `(Φ, e)`" and `P, σ, Φ ⊢ e ⇓ a` do not depend on the answer they are read from. Evaluation is the function `eval` from a plan and an accepted request to the answer for the root places (7.2).

**Explanations** are given when they are asked for, and `eval` and `sweep` make none. The function `explain` takes a plan, an accepted request and a place, and gives the answer for that place in which every entry has its **reads**: the places its rule reads, in order. Evaluation is deterministic, so the explanation is that of the evaluation that was run.

### 7.2 The request and the root

A request has a date `t`, its **instant**, and a finite map from keys to request values, for the program's root definition `f₀`. `t` carries an offset: the **request's offset**. It may be a calendar day: it is ordered as the instant its day starts (3.4), and the term `instant` evaluates to the day. A request value is one of: a boolean; a scalar; a magnitude `n` in a unit `u`; a range of two such values; a list of such values; or a row count `n`.

**Instance sites.** Which keys a request may give is static. A **path pattern** is a sequence of labels and the wildcard `*`; a path matches a pattern of its length whose labels are its labels and whose wildcards stand where it has positions. The **instance sites** of a request with root `f₀` are the least set of triples `(q, f, X)`, with `q` a path pattern, `f` a definition and `X` a set of parameters of `f`, such that:

- `([], f₀, X₀)` is a site, with `X₀` every parameter of `f₀`;
- for every application `f[n](x̄ = ē; z̄ = κ̄) with …` that occurs in a root binding term, `([n], f, X)` is a site (a root binding term has no list operator with a body, 6.4);
- for every site `(q, D, _)` and every application `f[n](x̄ = ē; z̄ = κ̄) with …` that occurs in a term of `D` (a default term, a predicate, a result body, a provider term, or a scale term that `D` declares), `(q ++ [n], f, X)` is a site;
- for every site `(q, D, X)` and every `x ∈ X` of type `list(inst([d]))` or `list(row(d))`, `(q ++ [x, *], d, X_d)` is a site, with `X_d` every parameter of `d`.

In the second and third case, `X` is the set of the parameters of `f` outside `x̄` and `z̄`. A key `k` is **constrained by** a parameter `x` of `f` when some site `(q, f, X)` has `x ∈ X`, `k` matches `q ++ [x]`, and a request can give `x` a value: its type contains no instance type, or is `list(inst([d]))` or `list(row(d))`. An instance is never given.

**Lemma (one parameter).** At most one parameter constrains a key. Application names are distinct (5.1), so no two sites have one pattern, and a position is never a label, so a path matches the pattern of at most one site.

**Shape.** A request value has the **shape** of a type:

- `boolean`: a boolean; `scalar(k)`: a scalar of kind `k`;
- `measure(F, U, O)`: a number `n` in a usable unit `u` of `U` (4.1);
- `range(R)`: two values of the shape of `R`, in either order;
- `list(E)` with `E` not an instance type: a list of values of the shape of `E`;
- `list(inst([d]))` and `list(row(d))`: a row count.

A value with a number beyond the limit of exact arithmetic (8.2), a text with a surrogate (3.1), or a date, time or offset that is not representable (3.4) has the shape of no type.

**Well-formed request (`ReqOK`).** The instant is a representable date (3.4) and carries an offset, the keys are distinct, some parameter constrains every key, and every key is below rows that the request has: where a position `j` of a key matches a wildcard, the request has a row count of at least `j` for the part of the key before it.

So a key that no parameter constrains makes the request not well formed: only an open parameter can be given a value. The values at the keys do not matter, but for the row counts, and for the lengths of lists in the limit below: a value that has not the shape of its parameter is invalid (3.2), and its parameter waits for the key (7.8). A row count for a parameter that is no list of rows has not the shape.

A request is **accepted** by a plan when it is well formed and within the limits of the plan (6.6): its row counts and the lengths of its other lists, whether they have the shape or not, add up to at most `N`. The function `intake` decides it. The theorems of section 12 assume an accepted request.

**More data.** Let `Z` be an answer (7.1) for a request `σ`. A request `σ'` has **more data** than `σ` for `Z` when both have the same instant, and every open parameter that has an entry in `Z`, and at whose key `σ` and `σ'` differ, waits for that key in `Z`. So what `σ` gives at the key is nothing, has not the shape of the parameter, or is refused by a predicate (7.8). The requests may differ at a key that no parameter reads in `Z`.

A key with a default has a value, and so has a list that is not given: another value there is another question, not more data. So is another value at a key that some parameter in `Z` has read as a value or a veto. That holds below a refused list of rows too, for the values of its rows that the refusing predicate has read.

The sites do not depend on `t` or on the request values. **Lemma (sites).** Every instance `inst(f, p, A, E)` that a reachable occurrence (7.13) creates or reads has a site `(q, f, X)` such that `p` matches `q` and `X` is the set of the parameters of `f` that `A` does not bind. So every key that evaluation reads at an open parameter that a request can give is constrained by it.

**The root.** `E₀` binds every implicit parameter of the program to `root`. The root instance is `i₀ = inst(f₀, [], [], E₀)`, and the root's **provider frame** is `Φ₀ = (i₀, E₀, [])`. Both are finite: `E₀` holds markers, not thunks. Forcing the binding `root` of `g`:

- the analysis of the root binding term of `g` in `Φ₀`; the term `instant` evaluates to `val(date(t))`.

An application in a root binding term therefore has the path `[n]`, and the keys of its open parameters start with `n`. The root's results are evaluated in the instance frame of `i₀`.

### 7.3 Order of reads

The order in which a term reads other terms is part of the semantics: it determines which veto is reported, and what is read (10.1). Everything a rule reads, it needs: nothing is read besides. Every construct reads left to right unless its rule says otherwise. Every rule below maps the analyses of the terms it reads to the term's analysis; where a term it reads has no value and the rule does not say otherwise, the term has the analysis of that term: that veto, or waiting for the same keys.

Each rule names the forms of the values it reads, and of the frame and the instance it reads. In an accepted program and request no other form occurs (theorem 1), so the rules give none a meaning.

### 7.4 Strict operators

A strict operator over operands `e₁ … eₙ` with a function `f` from their values to an outcome:

1. Read `e₁ … eₙ` in order. Stop at the first operand that is a veto; the result is that veto.
2. Otherwise, if some operands are `waits(Wᵢ)`, the result is `waits(⋃ Wᵢ)`.
3. Otherwise the result is `f` of the values.

An operand that waits does not stop the walk: a later veto is the result, because no data for the keys that are waited for could produce a value. An operand after the stopping veto is not read.

Strict are: `prim`, `range`, `lower`, `upper`, `member`, `++`, `top`, `entry`, `lookup`, and the element walks of `filter`, `sort`, `sum`, `product`, `unique`, `index` and of a refinement (7.8).

### 7.5 `and` and `or`

`and(e₁, …, eₙ)`:

1. Read operands in order up to and including the first `val(bool(false))`.
2. If some operand is `val(bool(false))`, the result is `val(bool(false))`.
3. Otherwise, if some operands are `waits(Wᵢ)`, the result is `waits(⋃ Wᵢ)`.
4. Otherwise, if some operand is a veto, the result is the first veto in order.
5. Otherwise the result is `val(bool(true))`.

`or` is the dual, with `true` absorbing. `any(e, y. c)` is `or` and `all(e, y. c)` is `and` over the conditions of the elements, in list order.

### 7.6 `choose`

`choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ)` scans the branches from last to first, because the last true branch wins:

1. For `i = n` down to `1`, read `cᵢ`:
   - `val(bool(true))`: the result is the analysis of `eᵢ`;
   - `val(bool(false))`: continue with `i - 1`;
   - `veto(m)`: the result is `veto(m)`;
   - `waits(W)`: the result is `waits(W)`.
2. If every condition is `val(bool(false))`, the result is the analysis of `e₀`.

The analysis is the selected term's analysis unchanged. A branch whose condition waits is not read.

### 7.7 Veto and the veto probe

- `veto(m, T)` evaluates to `veto(m)`.
- `is_veto(e)`: `val(bool(true))` if `e` is a veto; `val(bool(false))` if `e` is a value; `waits(W)` if `e` is `waits(W)`. The probe never vetoes.

### 7.8 Reading a parameter

A parameter `x : T := e_d refine φ` of `f`, read in instance `i = inst(f, p, A, E)` with instance frame `Φᵢ` and key `k = p ++ [x]`:

1. **Bound by an argument thunk** in `A`: force it; then refine.
2. **Bound by a literal argument** in `A`: the analysis of its term in `Φᵢ`; then refine.
3. **Unbound, given** by the request at `k`: when the request value has the shape of `T` (7.2), read it as that shape (below), then refine as given at `k`; otherwise `waits({(k, shape)})`.
4. **Unbound, not given, with a default term**: evaluate `e_d` in `Φᵢ`; then refine.
5. **Unbound, not given, without a default term, of a list type**: `val(list())`; then refine.
6. **Unbound, not given, required** (5.1): `waits({(k, missing)})`.

Cases 3, 5 and 6 read the place of the request value of `x`, whose analysis is that of the case before refinement.

**Reading a request value** of shape `T`:

- a boolean or a scalar: the value, with a date or time without an offset placed in the request's offset (3.4);
- a magnitude `n u` for `measure(F, U, O)`: its owners `W` hold, for every family `G` with an origin `one(π)`, the thunk of `π` in `Φᵢ`, which is not read here. The owners of the sizing families of the units that the request value is in are read, each once, in the ascending order of their families, as by a strict operator (7.4), and when one has no value, that is the result. Then the scale terms, for those owners, of the dynamic units in the expansions of these units are read, each dynamic unit once, in the order in which the value names the units and their expansions list them, as by a strict operator. A magnitude `n u` is then `meas(n · s, F, W)` with `s` the scale of `u` for `W` (7.11), the product by the primitive `mul`; where `s` is a veto, it is that veto. A value in static units reads nothing;
- a range: both ends read with one `W`, strict over the two readings (7.4), then ordered as range construction orders them (7.12);
- a list: the owners and the scales are read for the whole list; then each element is read in order, and the first veto is the outcome; the value is the list of the element values as ready thunks;
- a row count `n` for `list(inst([d]))` or `list(row(d))`: `list(ℓ₁ … ℓₙ)` with `ℓⱼ` the ready value `inst(d, k ++ [j], [], E(Φᵢ))`, where `E(Φᵢ)` are the implicit bindings of `Φᵢ`.

**Refinement** of an analysis `a` by `φ = (y. c₁, m₁) … (y. cₙ, mₙ)`: if `a` is no value, the result is `a`. If `a = val(v)`, walk the predicates as a strict operator (7.4) whose operands are the checks `checkᵢ`: `cᵢ` evaluated in `Φᵢ` with `y` bound to the ready value `v`, where `val(bool(false))` becomes `waits({(k, refused(mᵢ))})` when refining as given at `k`, and `veto(mᵢ)` otherwise. The first veto stops the walk, what is waited for accumulates, and when every check is `val(bool(true))` the result is `val(v)`. So a given value that several predicates refuse is waited for with each of their messages.

### 7.9 Reads, projection and application

- A literal `c` evaluates to its value; a date or time without an offset is placed in the request's offset.
- A result `r` of the frame's instance `i`: the analysis of its body in the instance frame `Φᵢ`.
- An element binder `y`: force its thunk in `B`.
- A path `π` (3.3) in `Φ = (i, …)`: `self` evaluates to `val(inst(i))` and reads nothing; `r.l̄` is the term it spells, the read of `r` followed by the projections `l̄`. "`π` has outcome `out` in `Φ`" refers to this rule.
- `?g`: force the nearest binding of `g` in `E` (a thunk, or `root` by 7.2).
- `e.l`: read `e`. If it is `val(inst(j))`, the result is the analysis of the term of the field `l` in `j`'s instance frame: the place of the parameter (7.8), or the body of the result.
- `f[n](x̄ = ē; z̄ = κ̄) with ?ḡ := ē'` in `Φ = (i, E, B)` with `i = inst(_, p, _, _)`: `val(inst(f, p ++ [n], A, E'))` at once, where `A` binds each `xᵢ` to the thunk of `eᵢ` in `Φ` and each `zⱼ` to `κⱼ`, and `E'` binds each `gₖ` to the thunk of `e'ₖ` in `Φ`, followed by `E`. Nothing is read.

### 7.10 Lists

- `[e₁, …, eₙ]` evaluates to `val(list(ℓ̄))` with `ℓᵢ` the thunk of `eᵢ` in the current frame. `e₁ ++ e₂` is strict and concatenates.
- `top(e, e')`: strict over `e` and `e'`. With `list(ℓ₁ … ℓₙ)` and `num(c)`, `c` a whole number of at least zero: the first `min(c, n)` thunks; for any other number `c`, `veto("the count is not a whole number")`.

Every other list operator first reads its list `e`. If it is `val(list(ℓ₁ … ℓₙ))`, the element frame `Φⱼ` is the current frame with `y` bound to `ℓⱼ`:

- `map(e, y. e')`: `val(list(ℓ'₁ … ℓ'ₙ))` with `ℓ'ⱼ` the thunk of `e'` in `Φⱼ`. No element is read.
- `filter(e, y. c)`: strict over the conditions `c` in `Φ₁ … Φₙ`; the result keeps the thunks `ℓⱼ` whose condition is true, in order.
- `sort(e, y. e', dir)`: strict over the keys `e'` in `Φ₁ … Φₙ`. The result is the thunks ordered by the bases of their keys, ascending for `asc` or descending for `desc`, stable: thunks with equal keys keep their order.
- `find(e, y. c)`: for `j = 1 … n`, read `c` in `Φⱼ`: `val(bool(true))` gives the analysis of the read of `y` in `Φⱼ`; `val(bool(false))` continues; a veto, or waiting, is the result. When no element remains, `veto("no element matches")`.
- `any` and `all`: 7.5.
- `first(e)` and `last(e)`: force `ℓ₁`, respectively `ℓₙ`; `veto("the list is empty")` when `n = 0`.
- `sum(e, y. e', ζ)`: for `n = 0`, the zero of `ζ`: `num(0)` or `ratio(0)` for `ζ = k`, and `meas(0, F, W)` for `ζ = meas(F, η)`, with `W` the owners that `η` names, reading neither an owner nor a scale. For `n > 0`: strict over the bodies `e'` in `Φ₁ … Φₙ`, with values `v₁ … vₙ`; then the left fold of the primitive `add` from the zero: `acc_j = apply(add, [acc_{j-1}, base(v_j)])`, the first primitive veto being the result. For `ζ = k` the result is `accₙ`; for `ζ = meas(F, η)`, with `accₙ = num(q)`, it is `meas(q, F, W)`.
- `product(e, y. e')`: `veto("the list is empty")` for `n = 0`; otherwise strict over the bodies, then the left fold of the primitive `mul` from the one of the kind of the body, as for `sum`.

**Keys.** A part of a key **matches** a scalar or a boolean of its type: a range when it contains it (7.12), and any other part when it is equal to it (8.1). A key matches values when every part matches its value. Two keys **conflict** when there are values that match both: without a range when they are equal, and with one when their other parts are equal and their ranges have a common value. Entries are **distinct** when no two of them conflict. A key **has an ordering** with another when, at every position that both have, the part of the first has one with the part of the second. A part that is no range has one with a part that is no range when both are of one kind: booleans, numbers (also the base of a measure), ratios, texts, dates or times. A range has one with a range when their lower ends have an ordering (3.4), and with a part that is no range when its lower end has an ordering with that part. A part that is no range has none with a range.

- `entry(e, ē)`: strict over `e` and `ē`. With `inst(i)` and the values `v̄`: the index of the one entry `i` with the key `v̄`; when a range of `v̄` contains no value, `veto("the key contains no value")`. So every key of an index matches some values, and every row of a list is in its index.
- `unique(e, y. e')`: strict over the bodies `e'` in `Φ₁ … Φₙ`, which are indices; their entries, in order, are the entries of the operator. The result is whether the entries are distinct.
- `index(e, y. e')`: as `unique`, with the index of all the entries when they are distinct, and `veto("duplicate key")` otherwise.
- `lookup(e, ē)`: strict over `e` and `ē`. The result is the instance of the entry whose key matches the values, or `veto("no element matches")` when there is none.

A primitive veto inside a fold (`add` or `mul` beyond the limit of exact arithmetic) is that primitive's veto.

### 7.11 Measures

**Owners.** The owner that `ω` names in frame `Φ` is the thunk of `ω` in `Φ`: naming it reads nothing.

**Scale of unit `u` of `F` for owners `W`.** Let `⟨c; (G₁, v₁)^m₁ … (G_k, v_k)^m_k⟩` be its expansion (3.3). For a static unit, `k = 0`, the scale is `c`, and nothing is read. Otherwise first the owners `W(Gᵢ)` are read, each family once, in ascending order, as by a strict operator (7.4): with `val(inst(wᵢ))` each. Then it is strict over the scale terms: for each `i`, the term that the definition of `wᵢ` gives `vᵢ`, in the instance frame of `wᵢ`. With values `num(sᵢ)`: when some `sᵢ ≤ 0`, `veto("the scale of the unit is not positive")`; else `s`, which starts as `c` and for each `i` in order becomes `apply(mul, [s, apply(pow, [sᵢ, mᵢ])])`, the first primitive veto being the result. An owner or a scale term without a value propagates: its veto, or what it waits for.

- `lit(n, F, u, ω̄)`: with `W` the owners of `ω̄`, the scale `s` of `u` for `W`; the result is `meas(n · s, F, W)`, with the product by the primitive `mul`.
- `e in F.u`: read `e`; for `val(meas(q, X, W))`, the scale `s` of `u` for `W`; the result is `num(q / s)`, with the quotient by the primitive `div`.
- `prim(op, ē, ρ)`: strict over `ē`, applying the primitive `op` to the bases of the values. A primitive result `num(q)` is wrapped by `ρ`: `plain` returns the primitive's result; `meas(X, η)` gives `meas(q, X, W)`, where `W(G)` is, for `from(j)`, that of the value of operand `j`; for a named owner, the thunk of it; and `W` has none for `several`, nor for a family outside `η`. Every row of 6.3 with `meas(X, η)` has a primitive result of kind `number` (8.2).

`prim(shift_duration, [d, e], plain)` adds the base magnitude of `e`'s value in seconds to `d`, and `prim(shift_calendar, [d, e], plain)` adds it in months (8.4). A shift backwards is a shift by a negative magnitude.

### 7.12 Ranges

- `range(e₁, e₂)`: strict over both. With values `v₁` and `v₂`: if `base(v₁)` is greater than `base(v₂)`, `range(v₂, v₁)`, and otherwise `range(v₁, v₂)`. The ends are stored unchanged, owners included.
- `lower(e)` and `upper(e)`: strict over `e`; the stored end unchanged.
- `member(e, e')`: strict over both. With `x` and `range(lo, hi)`: `val(bool(base(lo) ≤ base(x) and base(x) < base(hi)))`.

### 7.13 Typing of values, thunks and frames

Value typing is relative to a frame, because an origin `one(π)` names a path of the frame's scope. "`π` has outcome `out` in `Φ`" is the path rule of 7.9.

**Lengths.** Types carry no length (4.1). A judgment of this section of a list or an index type is **within** a number `n`, which no list or index that it speaks of exceeds. A judgment of any other type says the same with every number and with none, also where the program has no number to give. A scope of this section gives every variable of a list or an index type a number: `Γ = (D, y₁ : T₁ within m₁, …)`. The **length of an implicit** `g` is the greatest of the lengths `λ` (6.3) of its root binding term and of every provider term that binds it, in a definition or in an application.

`Γ ⊢ e : T` **within** `n` holds when `Γ ⊢ e : T` and there are numbers, one for `e`, for every part of `e` and for every variable that `e` or a part of it binds, where these have a list or an index type, such that: every rule of 6.3 for lengths holds of `e` and of its parts, with these numbers, with those that `Γ` gives its variables, with `λ` for the term of every field that one of them reads, and with the length of `g` for `?g`; every argument among the parts that binds a parameter `x` has at most `λ` of the place of `x`, and every provider term among the parts that binds `g` has at most the length of `g`; and, for a list or an index type `T`, the number of `e` is at most `n`. A term of the program, in its scope with `λ` for the variables, is so typed within its own `λ`.

`Φ ⊨ v : T`, within `n` for a list or an index type `T`, is the least relation with:

- `Φ ⊨ bool(b) : boolean`, and `Φ ⊨ v : scalar(k)` for a scalar `v` of kind `k`;
- `Φ ⊨ meas(q, F, W) : measure(F, U, O)` when the domain of `W` is within `reach(F)`, every `W(G)` is a thunk of type `inst(D̄_G)` at `Φ`, for definitions `D̄_G` that are owners of `G` declaring every unit of `dyn(U, G)`, and among `Ē` when `O(G) = one(π : Ē)`, and for every `G`: for `O(G) = absent`, `W` has no owner for `G`; for `O(G) = one(π)`, `W` has an owner for `G`, and `W(G)` has the outcome that `π` has in `Φ`; for `O(G) = several`, nothing more;
- `Φ ⊨ meas(q, d, W) : measure(d, O)` when every `W(G)` is a thunk of type `inst(D̄_G)` at `Φ`, for definitions `D̄_G` that are owners of `G`, and among `Ē` when `O(G) = one(π : Ē)`, and for every `G` the same holds of `W` and `O(G)`;
- `Φ ⊨ range(v_lo, v_hi) : range(R)` when `Φ ⊨ v_lo : R` and `Φ ⊨ v_hi : R`;
- `Φ ⊨ list(ℓ₁ … ℓₘ) : list(E)` within `n` when `m ≤ n` and every `ℓⱼ` is a thunk of type `E` at `Φ`, within 1;
- `Φ ⊨ index(…) : index(D̄, P̄)` within `n` when it has at most `n` entries, they are distinct, the key of each has an ordering with the key of each, its own included (7.10), and they are of well-typed instances of `D̄`, with keys of `P̄`;
- `Φ ⊨ inst(i) : inst(D̄)` when `i = inst(f, p, A, E)` is well typed and `f ∈ D̄`, and `Φ ⊨ inst(i) : row(D)` when moreover `f = D` and `i` is a row of the instance of `Φ`. The root's provider frame `Φ₀`, the frame made as the root's (7.1, 7.2), is here a frame of no instance, although it holds `i₀`: no value has type `row(D)` at `Φ₀`. The provider frame of `i₀`, made as that of an instance, is a frame of `i₀`.

An analysis has type `T` at `Φ`, within `n`, when it is `val(v)` with `Φ ⊨ v : T` within `n`, any `veto(m)`, or any `waits(W)`: a veto, and waiting, have every type, within every number.

A thunk has type `T` at `Φ`, within `n`, when it is a ready value `v` with `Φ ⊨ v : T` within `n`, a term `veto(m, T')`, of any `T'`, with a frame that is well typed for some scope (its outcome is a veto, which carries no value), or a term `e` with a frame `Φ'` that is well typed for a scope `Γ'`, with `Γ' ⊢ e : T'` within `n` and `T'` at `Φ'` **transported** to `T` at `Φ`. Transport `T' @ Φ' ⊑ T @ Φ` holds when `T'` and `T` have the same structure, `inst(D̄')` against `inst(D̄)` and `index(D̄', P̄)` against `index(D̄, P̄)` with `D̄' ⊆ D̄`, `row(D)` against `inst(D̄)` with `D ∈ D̄`, `row(D)` against `row(D)` only when `Φ'` and `Φ` are frames of one instance (`Φ₀` is here a frame of none), each unit set `U'` of `T'` against the unit set `U` at the same position of `T` with `U ⊆ U'`, and for every family each origin `o'` of `T'` against the origin `o` at the same position of `T`: `o = several`; or `o = o' = absent`; or `o = one(π : Ē)`, `o' = one(π' : Ē')` with `Ē' ⊆ Ē`, and `π'` has in `Φ'` the outcomes that `π` has in `Φ`: the same value, the same veto, or waiting for the same keys. Value typing does not evaluate an owner, as a value can exist while its owner has no value; what an owner evaluates to follows from theorem 1.

An instance `inst(f, p, A, E)` is **well typed** when every argument thunk in `A` binding a parameter `x` has type `T_x` at the instance frame of the instance, within `λ` of the place of `x`, every literal argument in `A` is one the Application rule admits for its parameter, every implicit binding in `E` is well typed, and `E` binds every implicit parameter of the program. An implicit binding of `g` is well typed when it is `root`, or a thunk of `g`'s declared type at any frame, within the length of `g` (that type has no origin `one(π)`, 4.3).

A frame `Φ = (i, E, B)` is **well typed for** `Γ = (D, y₁ : T₁ within m₁, …, yₘ : Tₘ within mₘ)` when it is not `Φ₀`, every `Tⱼ` is well formed in `Γ` (4.3), `Φ ⊨ inst(i) : inst([D])`, every binding in `E` is well typed, `E` binds every implicit parameter of the program, and `B` binds each `yⱼ` to a thunk of type `Tⱼ` at `Φ`, within `mⱼ`. It is well typed for `Γ_root` when it is `Φ₀`, every binding in `E` is well typed, `E` binds every implicit parameter of the program, and `B` is empty. The root's provider frame `Φ₀` is well typed for `Γ_root`, and the instance frame of `i₀` for `(f₀)`.

**Reachable occurrences.** The **root occurrences** of a request `σ` are the places of the results of `f₀` in the instance frame of `i₀`. An occurrence is **reachable** under `σ` when it is a swept occurrence (10.4; the root occurrences are swept), or when the rule of a reachable occurrence reads it (10.3).

## 8. Primitives

### 8.1 Interface and contract

The primitives have this interface:

- `apply(op, v̄)`: the primitive `op` on the base values `v̄`, giving `val(v)` or `veto(m)`;
- the ordering of two base values of one ordered kind: numbers, ratios, dates and times; on numbers and on ratios it is the order of ℚ (3.1);
- equality on booleans and on scalars of one kind: structural on booleans, numbers, ratios and texts; on dates and on times, holding exactly when each is at or before the other (3.4);
- placing a date or time without an offset in an offset.

The **primitive contract** has three parts:

- **soundness**: every primitive applied to operands of the kinds the operator table (8.2) admits returns `val(v)` with `v` of the stated kind, or `veto(m)`; every range a primitive returns is `range(lo, hi)` with both ends of the stated kind and `base(lo) ≤ base(hi)`; the ordering is a total preorder on each ordered kind: `compare(a, a)` is `eq`, `compare(b, a)` is the reverse of `compare(a, b)`, and `a ≤ b` and `b ≤ c` give `a ≤ c`, where `≤` means that the ordering is `lt` or `eq`;
- **definition**, on operands of the kinds the operator table admits:
  - the rational arithmetic, the rounding, `abs`, `to_number` and `to_ratio` are the functions of 8.2, with their vetoes, and the approximate functions equal the definition of 8.3;
  - `lt`, `le`, `gt` and `ge` follow the ordering; `is` is the equality; `not` is negation (8.2);
  - `shift_duration`, `shift_calendar`, `span_duration`, `span_calendar`, `to_time`, `calendar_year`, `calendar_month` and `calendar_week` are the functions of 8.4, with their vetoes;
  - `text_length` is the number of Unicode code points of its text;
- **flatness**: a primitive returns a boolean, a scalar, or a range of two scalars. It never returns a list, an instance or a measure, so a value a primitive builds holds no thunk.

### 8.2 Operator table

Operands are base values: a measure operand is read as `number` (7.11).

| `op` | operands | result |
|---|---|---|
| `add`, `sub` | `(number, number)`, `(ratio, ratio)` | the operands' kind |
| `mod` | `(number, number)` | `number` |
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
| `span_duration` | `(range(date))`, `(range(time))` | `number` |
| `span_calendar` | `(range(date))` | `number` |
| `calendar_year`, `calendar_month`, `calendar_week` | `(date)` | `range(date)` |

A product keeps the kind of the factor that is not a ratio, a quotient the kind of its numerator, and a power the kind of its base. A number plus or minus a ratio has no entry: it is ambiguous (`n * (100% + r)` or `n + n * r`). `shift_*` and `span_*` are typed only by the rows of 6.3 that name them: the `number` operand of a shift is the base magnitude of a measure of the matching dimension, and the `number` result of a span is wrapped as a measure of the family that the term names.

- **Rational arithmetic.** `add`, `sub`, `mul`, `div`, `mod` (floored) and `pow` with an integer exponent are exact in ℚ. `x ^ 0` is `1` for every `x`, zero included. A division by zero vetoes with `veto("division by zero")`. A result whose numerator or denominator, in lowest terms, has more than 32,768 bits vetoes with `veto("beyond the limit of exact arithmetic")`. The limit holds for every number: a literal beyond it is a rejection of the program, and a request number beyond it has the shape of no type (7.2).
- **Rounding.** `round`, `floor` and `ceil` round to an integer, or with a step `s > 0` to a whole multiple of `s`; `round` takes an exact half away from zero. A step that is not greater than zero vetoes with `veto("the step is not positive")`. Exact in ℚ, with the limit above on the result.
- **Approximate functions.** `sqrt` to `exp`, and `pow` with an exponent that is not an integer: 8.3.
- **Ordering and equality.** `lt`, `le`, `gt`, `ge` and `is` follow the ordering and the equality of 8.1.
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

**Veto.** The result is `veto("outside the domain of the function")` when the operand is outside the domain above (`0 ^ y` with `y < 0` is `veto("division by zero")`), and `veto("beyond the limit of exact arithmetic")` when the result, exact or rounded, has a numerator or a denominator of more than 32,768 bits.

**Working precision.** The digits of the result are decided from one enclosure of `f(x)` of fixed precision, at least 128 decimal places. When it does not decide case 2, the result is `veto("the precision is not enough")`. That happens only when `f(x) · 10^28` is within `10^-100` of a half, as for an operand chosen to approximate the inverse of one to some hundred digits; `tan` also where `cos(x)` is closer to zero than `10^-76`. There the outcome is the number of case 2 or this veto, decided by the fixed precision. Nothing else vetoes.

### 8.4 Dates, times and texts

- `shift_duration(d, n)`: `d` moved by `n` seconds. A calendar day moved by a duration is the instant `n` seconds after the start of the day, in its offset. `n` must be a whole number of microseconds (3.4), else `veto("the seconds are not a whole number of microseconds")`.
- `shift_calendar(d, n)`: `d` moved by `n` months, with the day clamped to the last day of the target month; an instant keeps its time of day and offset. `n` must be a whole number, else `veto("the months are not a whole number")`.
- `span_duration(range(a, b))`: the seconds from `a` to `b`, exact; of times, from where `a` stands to where `b` stands (3.4). `span_calendar(range(a, b))`: the whole months from `a` to `b`, the greatest `n` with `shift_calendar(a, n) ≤ b`.
- `to_time(d)`: the time of day of `d` with its offset, `00:00` for a calendar day.
- `calendar_year(d)`, `calendar_month(d)`, `calendar_week(d)`: the calendar year, month or week containing `d`, in `d`'s offset, as the range from its first day to the first day of the next. Weeks are ISO 8601 weeks, starting on Monday.
- `text_length(s)`: the number of code points of `s` (3.1).
- A result outside the representable dates (3.4) vetoes with `veto("the date is out of range")`.

## 9. Time

`?now` and `?effective` are implicits of type `scalar(date)` whose root binding is the term `instant`, the request's instant (7.2). A provider may bind `?effective` for a scope (5.4); `?now` is fixed (5.1). `now` is not a clock: evaluation reads no system time, and it is one date in the whole of an evaluation. The IR has no other construct for time: temporal versions are lowered by the front end (`SUGAR.md` 7). An unpinned or dynamically pinned use of a spec with versions is a selection among applications of its selectable versions, a field read through it has a common type of the versions' field types (6.3), and the measure types that meet there are of one family (3.3); a literal pin is the application of one version.

## 10. Reads and swept occurrences

### 10.1 Traces

`trace(Φ, e)` is the sequence of occurrences, each a frame and a term with its analysis, that evaluation reads for `(Φ, e)` under the order of section 7: the occurrence `(Φ, e)`, followed by the sequences of the occurrences that its rule reads (10.3), in order. Each occurrence after the first has a parent: the one whose rule read it. The occurrences whose parent is an occurrence of an entry are what its rule reads, in order: the reads of that entry in an explanation (7.1).

The explanation of a result is exactly its trace, with every place once and links to what it read, as `explain` gives it (7.1), presented in surface terms by the front end. Nothing else is part of the explanation. The message of a veto is part of it, and so is what is wrong with a key that is waited for.

### 10.2 Combinators

The analysis of a term and what it reads are given together, by combinators over analyses:

- `just(a)`, for an analysis `a`: it is `a`, and reads nothing.
- `strict(a₁ … aₙ, f)`: by 7.4. It reads `a₁` to `aⱼ`, with `aⱼ` the first veto, or all `n` when there is none.
- `dependent(a, b)`, where `b` is computed from the value of `a`: `b` when `a` is a value, and `a` otherwise. It reads `a`, then `b` when `a` is a value.
- `junction(β, a₁ … aₙ)`, with `β` absorbing: by 7.5. It reads `a₁` to `aⱼ`, with `aⱼ` the first operand with outcome `val(bool(β))`, or all `n` when there is none.
- `branch(c, b, d)`, for one condition `c` with body `b` and continuation `d`: `b` for `val(bool(true))`, `d` for `val(bool(false))`, and `c` for a veto or waiting. It reads `c`, then `b`, `d` or nothing accordingly.
- `probe(a)`: by 7.7. It reads `a`.

An argument that is the analysis of an occurrence contributes that occurrence; an argument that is itself a combinator contributes the occurrences it reads.

### 10.3 The analysis of every term

- A literal, `self`, `instant`, an application, a list literal: `just` of its value.
- `lit(n, F, u, ω̄)`: `scale`, with the owners of `ω̄`. `scale` of a unit for owners is `just` for a static unit, and otherwise `dependent(owners, scales)`: `owners` is `strict` over the owners of its sizing families, and `scales` is `strict` over the scale terms of the expansion, each in its owner's instance frame, with the result of 7.11.
- A parameter, by its place, and the place by the case of 7.8:
  1. an argument: `refine` of the argument thunk;
  2. a literal argument: `refine` of its term in the instance frame;
  3. a request value: `refine` of the place of the request value;
  4. a default term: `refine` of the default term;
  5. the empty list: `refine` of the place of the request value;
  6. missing: the place of the request value.

  `refine(a)` is `dependent(a, strict(check₁ … checkₙ, ↦ val(v)))`, and `a` when `φ` is empty, where `checkᵢ` is the analysis of `cᵢ` with `val(bool(false))` replaced as in 7.8.
- The place of a request value: `just(waits({(k, missing)}))` in case 6; `just(val(list()))` in case 5; in case 3, `just(waits({(k, shape)}))` for a value that has not the shape, `just` of its reading for a type without measures, and for a type with measures, in units that are not all static, `dependent(owners, ·)` of `strict` over the scale terms that are read, with the reading as its function.
- A result, an element binder, an implicit read: the analysis of the bound term in its frame. For the binding `root`: that of the root binding term in `Φ₀`. For a ready thunk `v`: `just(val(v))`.
- `e.l`: `dependent(e, field)`, with `field` the analysis of the term of the field `l` in the instance's frame.
- `prim(op, ē, ρ)`: `strict(ē, f)`.
- `e in F.u`: `dependent(e, scale)`.
- `range`, `lower`, `upper`, `member`, `++`, `top`, `entry`, `lookup`: `strict` over the operands.
- `and(ē)`: `junction(false, ē)`; `or(ē)`: `junction(true, ē)`.
- `choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ)`: `branch(cₙ, eₙ, branch(cₙ₋₁, eₙ₋₁, … branch(c₁, e₁, e₀)))`.
- `veto(m, T)`: `just(veto(m))`.
- `is_veto(e)`: `probe(e)`.
- A list operator other than `++` and `top`: `dependent(e, rest)` with the list `e` and `rest` by operator, over the element frames:
  - `map`: `just` of the value;
  - `filter`, `sort`, `sum`, `product`, `unique` and `index`: `strict` over the element terms;
  - `any`: `junction(true, …)`; `all`: `junction(false, …)`;
  - `find`: `branch(c₁, ℓ₁, branch(c₂, ℓ₂, … branch(cₙ, ℓₙ, just(veto("no element matches")))))`, with `ℓⱼ` the analysis of the read of `y` in `Φⱼ`;
  - `first`, `last`: the analysis of forcing the element, or `just(veto("the list is empty"))`;
  - an empty `product`: `just(veto("the list is empty"))`.

The analysis of a term whose value is an instance or a list covers which instance or list it is. Its fields and elements are terms with analyses of their own.

### 10.4 Swept occurrences

A response shows the results of the root, and the elements of the lists and the fields of the instances that they hold (`SUGAR.md` 9). The analysis of a list or of an instance does not cover its elements or its fields: they have analyses of their own (10.3). The sweep gives these too.

The **swept occurrences** under `σ` are the least set that contains the root occurrences (7.13) and, for every swept value: for `list(ℓ̄)`, each element thunk `ℓⱼ` that is a term in a frame; for `inst(i)`, the term of each field of `i` in its instance frame. A **swept value** is the value of a swept occurrence, or a ready element thunk of a swept value. The **swept places** are the places of the swept occurrences.

The set is finite. Every instance in it is the root instance, an instance made by an application in the frame of an instance of a definition listed later (6.2), an instance made by an application in a root binding term (finitely many), or a request row, and a request has finitely many keys. An instance met twice adds no occurrence.

The function `sweep` takes a plan and an accepted request, as `eval` does, and gives the answer (7.1) for the swept places. Its outlets are the entries of the swept places, each once: a result is found there by its place.

## 11. The front-end boundary

The IR is a checked format: the front end writes every annotation, and the static semantics only checks them. The front end decides:

- the families of the program: which surface declarations form one family (3.3), with its units, their scales and their declarers, the factors of its compound units, and its declarations;
- the declared types of every parameter, result and implicit parameter, unit sets and origins included, inferring them in dependency order with the IR's own typing steps (a result read through its own row parameter takes its declared type);
- the owners `ω̄` of every measure literal, the descriptor `ρ` of every primitive, `ζ` of every sum, the definition set `D̄` of every projection, and the literal arguments `κ` of every application;
- the lengths (6.3) and the ranking (6.2), which are evidence;
- the application names, and so the request keys, one per parameter of each application (7.2);
- the lowering of every surface construct, the static checks that are not part of the IR (keyed lists, constant folding, versions coverage, the selectable versions of a use), the request errors, the delivery of the caller's keys and what a response lists as used, not used and asked for, cycle-member naming, and the presentation of errors, values and units (`SUGAR.md`). Whether a value is valid is not among these: its parameter judges it (7.8).

No theorem is about the surface text: that a declaration, a unit expression or a name is written down as the author wrote it is the front end's. What follows from it is checked here: dimensions, scales, bases and the agreement of declarations.

A front-end check never replaces an IR rule: a program the front end emits is accepted or rejected by the IR alone, and the IR's checker accepts exactly the programs that section 6 accepts.

## 12. Theorems

The theorems below give the eleven guarantees about Lemma:

| # | Guarantee | Theorem |
|---|---|---|
| 1 | **Answering.** Planning and intake always answer | 0 |
| 2 | **Acceptance.** Planning accepts exactly the valid programs within the limits, and otherwise says what is wrong and where. Intake accepts exactly the requests whose keys and rows fit, within the limits: by the keys, the numbers of rows and the lengths of lists, and by no other value | 0 |
| 3 | **Termination.** A spec that plans always runs, within its bound | 0, 2 |
| 4 | **Soundness.** Every value has the type that planning gave it; a veto, and waiting, have every type | 1 |
| 5 | **Provenance.** Every veto has a site among what is read. So has every key that is waited for: not given, not of the shape, or refused by a predicate | 4 |
| 6 | **Stability.** With more data a value stays the same value, and a veto stays a veto | 7 |
| 7 | **Explanations.** An explanation is exactly what evaluation read, and that is determined by the analyses of what is read | 5 |
| 8 | **Units and owners** never mix | 1, 6 |
| 9 | **Precision.** Exact arithmetic is exact; an approximate function gives the nearest value, or vetoes | 8 |
| 10 | **Determinism.** The same program and request give the same answer | 3 |
| 11 | **List keys.** A key contains a value, no two entries of an index conflict, and a lookup finds the one that matches | 9 |

Stated for a plan of a program `P` (6.6) and an accepted request `σ` (7.2). A term that no answer for `σ` has an entry for is not spoken of.

0. **Answering.** `plan` and `intake` always answer. `plan` gives a plan exactly when the program is accepted (6.5), is not too large, and its bound is within the step limit and at most 1,073,741,823 (6.6), and otherwise the rejections of 6.6. `intake` accepts exactly the well-formed requests within the limits (7.2): those whose instant is a date and whose keys and rows fit. Of the values at the keys it decides only by the numbers of rows and the lengths of lists. `eval` always answers: it fails nowhere, takes at most the bound of its plan in steps, and its result is the answer (7.1) for the root places. `sweep` always answers, with the answer for the swept places (10.4).
1. **Type soundness.** If an occurrence `(Φ, e)` is reachable under `σ` (7.13), `Φ` is well typed for `Γ` (7.13) and `Γ ⊢ e : T`, its analysis has type `T` at `Φ`, within `λ(e)` for a list or an index type `T` (7.13): `val(v)` with `Φ ⊨ v : T` within `λ(e)`, a veto, or waiting for a non-empty set of keys (3.2). The frame of every reachable occurrence is well typed for a scope in which its term is typed: there are `Γ` and `T` with `Φ` well typed for `Γ` and `Γ ⊢ e : T` within `λ(e)`. The length is part of type soundness for every well-typed frame, reachable or not: if `Φ` is well typed for `Γ` and `Γ ⊢ e : T` within `n` (7.13), with `T` a list or an index type, then every `val(v)` that is the analysis of `(Φ, e)` is a list of at most `n` elements or an index of at most `n` entries, and an element of such a list that is an index has, when it has a value, at most one entry. Its corollaries:
   - the owner for `G` of a value of a type with origin `one(π)` has the outcome of `π`; a value of a type with origin `absent` has none;
   - an owner for `G` of a value of a type, when it has a value, is a well-typed instance of an owner of `G`, for a type `measure(F, U, O)` one that declares every unit of `dyn(U, G)`, and of one of the definitions `Ē` when `O(G) = one(π : Ē)`;
   - the length of a list or an index that a term evaluates to is at most the length of the term (6.3);
   - every scale term evaluation reads (7.11) is evaluated in an instance of a declarer of the unit, and `e in F.u` reads each in the value's own owner for that family, so it always finds them;
   - every owner of a value that a primitive gives for `meas(X, η)` is that of the operand that `from(j)` names, which every operand value with an owner for that family shares, or one that the term names for a family that no operand's type has.
2. **The answer exists.** For every accepted request there is an answer for the swept places (10.4), with at most as many entries as the bound, each of them swept or read by a later one. This follows from the ranking (6.2), the order of definitions, first-order application (1.3) and the finiteness of the request (5.5).
3. **Determinism.** Two answers for the same program and request agree on every place they share (7.1).
4. **Provenance.** Let `(Φ, e)` be an occurrence.
   - If its outcome is `veto(m)`, there is an occurrence in `trace(Φ, e)` that is one of the sites of a veto (3.2), and has exactly the message `m`.
   - If it is `waits(W)`, `W` is non-empty, and for every `δ ∈ W` there is an occurrence in `trace(Φ, e)` that is the site of `δ` (3.2): for `(k, missing)`, `k` is not given and belongs to a required parameter; for `(k, shape)`, the request gives a value at `k` that has not the shape of its parameter; for `(k, refused(m))`, the request gives a value of the shape at `k`, and a predicate with message `m` of its parameter is false for it. In each case the parameter is open in the instance whose key `k` is.
5. **Explanation faithfulness.** The analysis of a place and the places it reads, in order, are determined by the analyses of the places it reads. For an occurrence `(Φ, e)`, `explain` always answers; the places reached from it by the reads of that answer are the places of `trace(Φ, e)`, each once, with the analysis that `eval` and `sweep` give that place.
6. **Units.** Let `(Φ, e)` be as in theorem 1. It follows from theorem 1 and acceptance:
   - a measure value of a term of type `measure(F, U, O)` is of family `F`, and one of a term of type `measure(d, O)` is of dimension `d`;
   - in every entry of `trace(Φ, e)` of one of the forms `prim(op, ē, ρ)` with `op ∈ { add, sub, lt, le, gt, ge, is, round, floor, ceil }`, `range(e₁, e₂)`, `member(e, e')`, `sum` and `sort`, the measure values that the entry's rule compares or combines are all of one family, or all intermediates of one dimension; in every entry of `trace(Φ, e)` of one of the forms `entry` and `lookup`, a measure value read for a part of a key, also as an end of a range, is of the family that the type of the key (6.3) gives that part; `e in F.u` reads a value of family `F`, or an intermediate of dimension `dim(F)`; and the two ends of every range value of measures are of one family;
   - the keys that `unique` and `index` compare are covered by theorem 1: a key holds base magnitudes, and the type of its index gives the family of every part;
   - a `mul`, `div` or `pow` with a measure operand gives a number when the computed dimension is empty, and otherwise a measure of that dimension, or of a family of it, whose base magnitude is the exact product, quotient or power of the base magnitudes;
   - every scale that evaluation uses is the coefficient of an expansion, multiplied by the powers of values of declarers' scale terms in the owners of the value (7.11);
   - every declaration of a family that lists a unit gives it the unit's scale, and the declarations are connected;
   - when `lit(n, F, u, ω̄)` has a value, and `in F.u` of that value has one, it is `num(n)`.
7. **Stability.** Let `Z` be an answer for `σ`, let `σ'` have more data than `σ` for `Z` (7.2), with `σ'` accepted too, and let `(Φ, e)` have an entry in `Z` and be reachable under `σ` and under `σ'`, with `Φ` the same frame under both: made in the same way, at the same place or parameter and for the same row or element number, with the same element bindings, and so for the frames and instances these name; with `Φ` well typed for `Γ` and `Γ ⊢ e : T`. When `e` is the place of a request value, `σ` and `σ'` give the same at its key.
   - If `e` has outcome `val(v)` under `σ`, it has the same outcome under `σ'`.
   - If `e` is a veto under `σ`, it is a veto under `σ'`, of which the message may be another.

**Lemma (range order).** Every range value that a reachable occurrence yields or stores has `base(v_lo) ≤ base(v_hi)`: by range construction (7.12), request reading (7.8) and the primitive contract (8.1), the three sources of 3.1. It is not a corollary of theorem 1, as value typing (7.13) puts no order on range ends.

8. **Exact arithmetic is exact**, and an approximate function gives the result of 8.3.
9. **List keys.** Every key of an index matches some values, and no values match the keys of two of its entries. An `index` that gives a value holds the entries of every element, in order. A `lookup` that gives a value gives the instance of the entry whose key matches.

## 13. Where it is implemented and proven

- `core/src` (crate `lemma-core`): the functions `number` (of `ir::numbering`), `plan`, `intake`, `eval`, `sweep` and `explain`, written in the subset of Rust that Charon and Aeneas translate to Lean. They are the only implementation. It has four parts, each of which uses only those before it: `math` (numbers and dates, and the loops and vector helpers), `ir` (what a program is: sections 3.3, 4 and 5), `planning` (section 6) and `evaluation` (sections 7 to 10). Outside the crate, only `plan` makes a plan, and only `intake` makes what `eval` and `sweep` take: a request with the plan that accepts it. `plan` reports the rejections of 6.6; a cycle is reported as a violation of the ranking premise, and the front end names its members (`SUGAR.md` 10). Numbering writes a program, as trees in postfix order (`ir::tree`), down as what `plan` takes. It refuses a tree that is not whole: what is not exactly one tree where one belongs, and parts that nothing uses: bodies that the list operators do not have in order, each once, an owner of a parameter whose type has no measures, a scale of a unit that is not dynamic, and a literal argument that no application binds. Source spans and the presentation of errors belong to the front end.
- `core/lean`: `Generated`, the Lean made from that Rust; `Specification` and `Proofs`, in two levels. Level 2 is a model of the rules in Lean alone (`Meaning`, `Types`, `Analysis` and `Guarantees`), with its proofs. Level 3 states the rules and theorems about the generated functions, and a link relates the two.

**State on 2026-11-27.** Level 2 has the unit rules and builds with its proofs. It does not yet have every decision (`VERIFIED.md`), and none of those marked in section 1. The Rust and level 3 are of the rules before units, and the link does not build.

`VERIFIED.md` says which propositions state which theorem, and which rules of this document the Rust and the Lean do not have yet.

Trusted without proof: Charon, Aeneas, the Rust compiler and Lean's kernel.
