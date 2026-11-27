# Lemma IR

This document records the decisions about the intermediate representation (IR) of Lemma. The Lean implementation is what has to be right: this document is removed once it is. `SUGAR.md` gives the lowering of the surface language into the IR.

One mark is used. **Reading** marks a rule that interprets a decision and that no decision states: it is to be checked. What has no mark is a decision, or a rule of the earlier design that no decision has changed.

## 1. Commitments

1. **The IR comes first.** It is designed from the semantics. The surface language is sugar over it, and sugar limits what may be written.
2. **Everything is an expression.** A definition is a function: a set of named expressions, its **members**. Applying it gives an **instance**. The IR tells no data from a rule.
3. **Only a member with `given` can be supplied.** A member without it is never an argument and never a request value. This holds by construction.
4. **The IR is first-order.** Every application names its definition statically. Instances and lists are values. A definition is never a value.
5. **The IR is total.** Every accepted program evaluates every accepted request (7.2) to an answer, within the bound its plan carries (6.6). One recursion is admitted, over the rows of a request (5.5), which is well founded because a request has finitely many rows. There is no other recursion.
6. **Evaluation is deterministic.** The same program and the same request give the same outcome and the same reads for every expression.
7. **A veto is final and has an origin.** Whatever reads a veto is that veto, unless its answer does not depend on it. Nothing catches a veto. A veto names the place that raised it.
8. **No system clock, no implicit value, no offset.** The time of a computation is data, a member like any other. A date is a point on the time line and carries no offset. The calendar is a standard library (8.5), not a part of the IR. Nothing is read but members, binders and the request.
9. **Complete type soundness, always and everywhere.** No guarantee becomes weaker unless the user decides it.
10. **Acceptance is static, evaluation cannot fail.** The static semantics (6) decides acceptance without evaluating any expression. A state that no rule covers is a failure of the evaluating function, not an outcome, and theorem 1 excludes it.

## 2. Notation

- `ℚ` is the set of exact rationals.
- `x̄` is a finite sequence `x₁ … xₙ`, in order. `[e₁, …, eₙ]` is a list.
- `Γ ⊢ e : T` is the typing judgment (6.3).
- Labels are the names of members, binders, applications, measures and units. Two labels are equal when they are the same entry of the program's table of labels.
- Metavariables: `v` is a value, `out` an outcome, `K` a non-empty set of request keys, `π` a place (7.1), `m` a message, `d` a dimension, `M` what an amount is of (3.3), `op` a primitive operator.

## 3. Values and outcomes

### 3.1 Values

```
v ::= bool(b)                    b ∈ { true, false }
    | num(q)                     q ∈ ℚ
    | amt(q, M)                  an amount q of M: a dimension, or the ratio (3.3)
    | text(s)
    | date(n)                    an instant: n whole microseconds from the origin (3.4)
    | time(n)                    a standing within a day: n whole microseconds (3.4)
    | range(v_lo, v_hi)          two values of one ordered kind or of one measure, the range
                                 from v_lo inclusive to v_hi exclusive
    | list(ℓ̄)                    ordered elements, each a thunk (7.1); none of them a list or a table
    | inst(i)                    an instance (7.1)
    | keyed((i, k̄)̄)              rows: instances, each with a key
```

**Reading:** `keyed` is a table with keys (3.3). A table without keys is a list of instances.

A **key** is a sequence of parts. A part is a boolean, a text, a scalar, or a range of two scalars: the operand value of a value below, and of each end of a range.

An amount carries no unit and no rate. Which unit an expression means is written in the expression (7.11). No value carries a display unit.

`s` is a finite sequence of Unicode code points, surrogates excluded. A text literal holds no surrogate, and the number of its code points is within the limit of exact arithmetic (8.2). A request value that holds a surrogate has the wrong shape (7.2).

`num`, `text`, `date` and `time` and an amount of the ratio are of **scalar** kinds: `number`, `text`, `date`, `time` and `ratio`.

The **operand value** of a value is what the primitives and the orderings read: `operand(amt(q, M)) = num(q)`, and `operand(v) = v` for every other value. Where `M` is the ratio, the primitive reads the number as a ratio (8.2).

A range is built only by range construction (7.12), by reading a request value (7.8), and by a primitive that returns a range (8.2). All three store the ends with `operand(v_lo) ≤ operand(v_hi)`.

A list or an instance is a value even when some of its elements or members have none. Elements and members are evaluated by need.

### 3.2 Outcomes

Every expression in a frame has one **outcome**:

```
out ::= val(v)
      | veto(m, π)         there is no answer; π is the place that raised it
      | open(K)            a value is not there yet; K names the keys that are open
```

**A veto** says that there is no answer. An author's veto, a refused value and a failed calculation are the same: they differ in their message and their origin. A veto is final (7.3). No expression reads a message or an origin. A caller gets both with the result, without asking for an explanation.

A veto is raised only by:

- a primitive that vetoes (8): an occurrence of `prim`, of `sum` and `product` (their folds, 7.10), of a unit (the powers and products of its size, 7.11), and of a `given` whose supplied amount a unit sizes (7.8);
- a unit size that is not greater than zero, "the scale of the unit is not positive" (7.11);
- "the list is empty": `product`, `first` or `last` of an empty list (7.10);
- "the count is not a whole number": `top` with such a count (7.10);
- "no element matches": `find` with no matching element, or `lookup` with no matching row (7.10);
- "the key contains no value" and "duplicate key": the keyed operations (7.10);
- a `given` whose supplied value has the wrong shape (7.8);
- a `given` whose value a constraint refuses, with the constraint's message (7.8);
- the expression `veto(m, T)` (7.7).

**Open** is not an error and not a veto. Every key of `K` is of a `given` that nothing supplies and that has no fallback (7.8). A supplied value whose unit or constraint is open is open for those keys.

A request that does not fit the program or its limits is rejected before evaluation (7.2): that is no outcome, and nothing is evaluated.

### 3.3 Tables, measures and units

**Tables.** A table has constant columns, and rows. It has the structure of a list. Keys are optional: a definition may declare which of its members are its **key** (5.1). Without a key, order and duplicates remain; rows with a key, put in a table by `index`, never overlap (7.10). The columns are constants, and so are the keys that the program refers to. Other values, and other rows, may come from data. Units of measure are tables, and other tabular data are tables too.

**Reading:** a table is a list of instances of one definition: the members of the definition are its columns, and each instance is a row.

A table has the operations of a list (7.10) and, when its definition has a key, `index`, `unique` and `lookup` (7.10). It has no other.

**Measures.** A measure has one dimension, a constant. A value of a measure is an amount of it.

**Reading:** a measure has a dimension of its own, or is derived. A **derived measure** is declared from measures, each with a whole exponent, as money per duration; its dimension is the sum.

A name for a derived measure is optional. What has one dimension combines, whether or not it is named: the sum of two derived measures of one dimension is an amount of that dimension.

**Dimensions.** A **dimension** is a finite map from the measures with a dimension of their own to whole exponents other than zero, each from -1,024 to 1,024.

**Ratios.** The ratio is an ordinary measure without a dimension, distinct from numbers. It has the units `percent`, of size 1/100, and `permille`, of size 1/1000, the same everywhere. A request supplies a ratio as an amount of one of them.

**Unit tables.** Dimensions live in tables: a table of units has one constant dimension, that of its measure. Each instance has its own table of a measure, so sizes may differ per row or per use. One table never holds conflicting units. The size of a unit is how much of the measure one of it is.

- The tables of one measure share at least one unit with the same name and the same constant size, directly or through a chain of tables. So the amounts of all of them are on one scale. Any other unit may differ between tables, as a rate does.
- Every measure has a unit of constant size.
- A size is greater than zero. A size from data that is not is a veto (7.11).
- Units are proportional. An offset, as of a temperature, is an ordinary expression.
- The measure of the duration has the unit `second` of size 1, and that of the calendar period the unit `month` of size 1. The two never mix.

**Derived units.** The units of a derived measure are the combinations of the units of its factors. The IR computes the dimension and the size of a combination: the sum of the exponents, and the product of the sizes to those exponents.

- A combination needs no declared measure.
- **Reading:** a unit with a name, such as a kilonewton, is a row added to the table of the derived measure. It has no size of its own: its size is an amount of a combination of units of the factors, and the IR reads the number from that amount.
- All factors of one measure come from one table, so a derived unit takes a measure from one instance.
- A combination used as a unit of a derived measure has a dimension that is not empty.
- A unit is listed before every unit derived from it.

**Names.** The IR names every unit in full: the instance, the measure and the unit, and a conversion uses exactly the unit it names, also another instance's. A shorter name is a shorthand of the front end.

**Versions.** Units across versions of a definition are a matter of these tables: the tables of one measure in different versions share a unit as above.

### 3.4 Dates and times

A **date** is an instant, a point on the time line. It is a whole number of microseconds from the **origin**, 0001-01-01T00:00 in UTC. It carries no offset and no form: a calendar day, an instant written with an offset and an instant written in UTC are one kind, and the same point is the same date.

A **time** is a **standing**: a whole number of microseconds from the start of a day, with the offset in which it was read already taken out. `14:00` read in `+02:00` stands at 12:00, and `23:00` in `-02:00` at 25:00. A standing may lie outside the day, and is not wrapped into it. It is greater than -24 hours and less than 48 hours.

- The **representable** dates are those from the origin up to, and not including, 10000-01-01T00:00 in UTC. A primitive or a library function whose result would be another date vetoes.
- **Dates and times are ordered as numbers.** The order on each is a total preorder, and two are equal when each is at or before the other, so a date written in two offsets, and `10:00` in `+01:00` and `09:00` in UTC, are equal. Every two values of one ordered kind, and every two amounts of one measure, have an ordering.
- **An offset is data.** It is a whole number of minutes, less than 24 hours either way, an ordinary number that a calendar function takes as an operand (8.5). A value of the IR holds none.
- **The front end** writes a day or an instant with the offset it means as the instant it stands for, and a time as its standing. It keeps the form and the offset for display (`SUGAR.md`).

## 4. Types

### 4.1 Types

```
E ::= boolean | number | text | date | time | measure(M) | range(R) | inst(D̄) | row(D)
R ::= number | date | time | measure(M)                  what a range is of
T ::= E | list(E) | keyed(D̄, P̄)
M ::= ratio | d                                          d a dimension that is not empty
P ::= h | range(h)        h ::= boolean | number | text | date | time | measure(M),
                                                         the type of a part of a key
```

- `measure(M)` is an amount of `M`. A product or quotient whose dimension is empty is a `number`.
- `inst(D̄)` is an instance of one of the definitions `D̄`, a non-empty set. A selection among applications of different definitions, such as versions, has the type `inst` of all of them, and a member read through it has a common type of its types in them.
- `list(E)` is a list of elements of type `E`. An element is not a list. How long a list may be is no part of its type: it is its length (6.3), evidence that is given with the program.
- `row(D)` is a row of the instance of the scope's frame: an instance of `D` that a row member of that instance (5.5) holds. It is the type that admits recursion over rows (6.2).
- `keyed(D̄, P̄)` is a table with keys: instances of the definitions `D̄`, by the keys that those definitions declare, whose parts have the types `P̄`. It is no element of a list.
- There is no function type and no record type: a member is read by projection on an instance type.

The **ordered types** are `number`, `date`, `time` and `measure(M)`.

### 4.2 Subsumption

Subsumption `T ≼ T'` is the least relation with:

- `T ≼ T`;
- `list(E) ≼ list(E')` when `E ≼ E'`;
- `inst(D̄) ≼ inst(D̄')` when `D̄ ⊆ D̄'`, and `row(D) ≼ inst(D̄)` when `D ∈ D̄`;
- `keyed(D̄, P̄) ≼ keyed(D̄', P̄)` when `D̄ ⊆ D̄'`.

A construct that needs one type for several expressions (the branches of a `choose`, the elements of a list, the operands of `++`, the ends of a range) types them at a common type by subsumption. Amounts of different dimensions have no common type, and neither has an amount of the ratio with a number.

### 4.3 Well-formed types

A type is well formed in a scope when: the dimension of every `measure(d)` is of measures of the program with a dimension of their own, with exponents from -1,024 to 1,024, and is not empty; every `inst(D̄)` and `keyed(D̄, P̄)` names a non-empty set of definitions of the program; of the parts of a key only the last is a range, so that rows with one key but for a range are in one order; and `row(D)` occurs only when `D` is the definition of the scope.

The declared type of every member is well formed, and has no `row(D)` except as the type `list(row(D))` of a row member (5.5).

### 4.4 Constraints

A `given` carries an ordered list of constraints `(y. c, m)`, with `c` a boolean expression over the binder `y`, which stands for the value, and `m` a message. A constraint holds when `c` is `val(bool(true))`. Constraints are checked where the `given` is read (7.8). They never affect typing: the type of a constrained value is the member's declared type.

**Reading:** constraints belong to `given`, and only to it.

### 4.5 What types do not carry

A type carries no display unit, no rate, no name of a derived measure and no length.

## 5. Programs and expressions

### 5.1 Programs

```
program ::= (def̄, measures, f₀)                    f₀ the root definition
def     ::= def D (member̄) [key l̄]       the key: members of D, in order
member  ::= l : T = e
measure ::= M own | M derived (M₁^n₁ … Mₖ^nₖ)     own: a dimension of its own
```

**Reading:** measures are declared for the program. The table of a measure in a definition is a member of the definition: its rows have constant unit names, each with a size, an expression of the definition: a number for a measure of a dimension of its own, an amount of a combination of units of its factors for a derived measure. So each instance has its own table.

- Definition names are unique, and so are the labels of the members of one definition.
- Definitions are listed so that an application is of a definition listed before the one it occurs in (6.2).
- The members of a definition may read each other. The dependency relation must be well founded (6.2).
- The names of the applications in the expressions of one definition are distinct. Definitions share no expressions. So a request key belongs to one member of one application, and each version of a definition judges its own.
- A request value is read by the `given` of its member only: no other expression has it as a part.
- The definition `given` (5.4) is the only definition of the IR. It is listed first in every program, has a fixed ranking and fixed lengths, and a program may not name a definition `given`. Every other definition, those of the standard library (8.5) too, is a definition of the program.

### 5.2 Expressions

```
e ::= c                                       boolean, number, text, date or time literal
    | given φ | given φ else e                the definition `given` (5.4), with constraints φ
    | self                                    the instance of the frame
    | l | y                                   member or binder
    | e.l⟨D̄⟩ : T                              projection of member l; D̄ the definitions the
                                              operand may be an instance of
    | f[n](l̄ = ē)                             application named n
    | unit((e₁, M₁, u₁)^k₁ …)                 one of a unit: a row of a table, or a combination
    | prim(op, ē)                             primitive op (8) on the operand values
    | range(e₁, e₂) | lower(e) | upper(e) | member(e, e')
    | and(ē) | or(ē)
    | choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ) : T     default e₀, branches in order, the last true wins
    | veto(m, T)                              T the type it stands for
    | [e₁, …, eₙ] | e₁ ++ e₂
    | map(e, y. e') | filter(e, y. c) | sort(e, y. e', dir) | find(e, y. c)
    | any(e, y. c) | all(e, y. c)
    | sum(e, y. e') : T | product(e, y. e')       T the type it stands for
    | top(e, e') | first(e) | last(e)
    | unique(e) | index(e) | lookup(e, ē)
```

**Reading:** an amount written with a unit is the number times `unit(…)`, and the number of a unit in an amount is the amount divided by `unit(…)`. So a conversion needs no expression of its own.

`op(ē)` abbreviates `prim(op, ē)`. Name resolution is complete before the IR. The count, the least, the greatest and the average of a list are not IR expressions: the front end writes them with `sum`, `sort`, `first` and `choose`.

### 5.3 Application and instances

`f[n](l̄ = ē)` makes an instance of `f`:

- It binds the members `l̄`, each of which has a `given`, to the expressions `ē` of the caller's scope. A bound member is **sealed**: no request key reaches it.
- Every other member with a `given` is **open to the request**: it receives its request value or its fallback, or is open (7.8).
- Its instance's **path** is the path of the instance of the frame that evaluates the application, followed by `n`. A path is a sequence of segments, each a label or a position. An application with a member open to the request does not occur in the body of a list operator (6.1). The request key of a member `l` open to the request is the instance's path followed by `l`.

An argument that reads, directly or through other members, the member it binds is a cycle (6.2).

### 5.4 The definition `given`

`given` is a definition of its own, in the IR and not in any program. An instance of it has the members `supplied` (what the argument, the request or nothing gives), `fallback`, if there is one, and `checks`, the constraints of 4.4, and its value is read by the rules of 7.8. The expression `given` names the member it is the expression of, by its label; it is the whole expression of that member (6.4). A member `l : T = given φ [else e]` is the application of it, in the instance of the member: the instance has the path of the instance of the member followed by `l`, and a request key is that path.

**Reading:** `given` occurs only as the whole expression of a member. It is an application, and an application has a path (5.3), so no list operator's body holds one (6.1), and a place of an expression inside another has no key.

Time is no part of it: a date of a computation is a member with `given` of the type `date`, supplied like any other data. What lets several definitions read one date is an application that binds the member of each to the same expression.

### 5.5 Recursion over rows

A member of a definition `D` of the declared type `list(row(D))`, with a `given`, is a **row member**. No application binds it. Its fallback, if it has one, is the empty list. A request supplies it as rows, instances of `D` one level down the request. A member of `D` may read members of the elements of a row member, its own included. This is the recursion of commitment 5: it ends because a request has finitely many rows, and a row has rows only where the request gives them.

## 6. Static semantics

The static semantics accepts or rejects a program. It evaluates no expression.

### 6.1 Scope

A **scope** `Γ` is the current definition and the types of the binders in scope. Every name in an expression is a member of the definition, a binder in scope, a member label of another definition, a definition, a measure or a unit. An application binds distinct members of its definition, each with a `given`. A factor of `unit(…)` names a unit that the table of its measure has in every definition of the instance. `self` and the list operators with a body occur only in the scope of a definition. The binders of one definition have pairwise distinct labels. No application with a member open to the request occurs in the body of a list operator; a **closed** application, which binds every member with a `given` of its definition, may, and it makes no site (7.2). Its list operand may hold any application.

### 6.2 The ranking

That there is no cycle is shown by a **ranking**, which is no part of the program: it is evidence that the front end gives with it. The dependency graph has a node per member of every definition and per unit of every table. A member reads what its expression and its constraints read; a member with a `given` also what the arguments that bind it read; a unit what its size reads.

**Reading:** the ranking of the earlier design, over members and units. It gives a **rank** and a **layer** to every expression, and a rank to every unit. An expression is below another of the same definition when its rank is lower, or the ranks are equal and its layer is lower. A program is ranked when:

- every part of an expression is below it, and so is what a name or a projection reads in the same instance;
- a unit has a higher rank than its size, and a lower one than every expression that reads it;
- what is read in another instance has a lower rank: for a projection, the member in every definition of `D̄`; for `unique` and `index`, the members of the key in every definition of `D̄`; for a member with a `given`, the arguments that bind it;
- **recursion over rows**: for a projection `t.l` with `t` of type `row(D)`, the member has a rank that is not higher;
- **elements**: the binder of a list operator is not below the list operand; the binder of a constraint has at least the rank of its member, and the fallback and the arguments that bind the member have a lower rank.

- **named units** (**Reading**): a request value that names a unit names only one of a lower rank than the `given` of its member (7.2). So a read of a supplied amount goes to units of a lower rank, as every other read does.

Separately, an application in the expressions of a definition is of a definition listed before it.

This is the only cycle check.

### 6.3 Typing

Every judgment `Γ ⊢ e : T` holds only for a type well formed in `Γ`. Every expression has at most one type: `veto`, `choose`, a projection and a list literal carry theirs. Where a rule needs an expression of a type `T`, one of a type `T' ≼ T` serves. No types are joined.

- **Literal.** `boolean`, `number`, `text`, `date` or `time`, for a literal that a program may hold: a number is within the limit of exact arithmetic (8.2); a text holds no surrogate, and the count of its code points is within that limit; a date or a time is representable (3.4).
- **Given.** `given φ` of a member of type `T` has the type `T`, when every condition of `φ` is `boolean` with its binder of type `T`, and the fallback, if any, has the type `T`.
- **Member, binder.** The declared type of the member; the element type of the binder's list.
- **Self.** `inst([D])`, with `D` the definition of `Γ`.
- **Projection.** `e.l⟨D̄⟩ : T` when `e : inst(D̄)`, `l` is a member of every definition of `D̄`, and its type in each is a `T' ≼ T`, where `row(D')` of the callee reads as `inst([D'])`.
- **Application.** `inst([f])` when each bound expression has the declared type of its member, or is a `veto`.
- **Unit.** `unit((e₁, M₁, u₁)^k₁ …) : measure(M)` when every `eᵢ` is an instance whose definitions each have the unit `uᵢ` in their table of `Mᵢ`, the factors of one measure name one instance, and `M` is the measure of the one factor with exponent 1, or else the sum of the factors' dimensions, which is not empty. **Reading:** factors name one instance when their `eᵢ` are one path.
- **Primitive.** On booleans, numbers, texts, dates and times, and on amounts of the ratio, by the operator table (8.2). With an amount of a dimension:

| `op` | operands | type |
|---|---|---|
| `add`, `sub` | `(measure(d), measure(d))` | `measure(d)` |
| `lt`, `le`, `gt`, `ge`, `is` | `(measure(d), measure(d))` | `boolean` |
| `mul` | `measure(d)` with a `number` or a ratio, either way round | `measure(d)` |
| `div` | `measure(d)` by a `number` or a ratio | `measure(d)` |
| `mul`, `div` | two amounts of dimensions; or a `number` divided by one | the sum, for `div` the difference, of the dimensions: `number` when empty, else `measure(d)` |
| `pow` | `measure(d)`, and a literal whole number `n` | `n` times the dimension: `number` when empty, else `measure(d)` |
| `abs` | `(measure(d))` | `measure(d)` |
| `round`, `floor`, `ceil` | `measure(d)`, and an optional step `measure(d)` | `measure(d)` |
| `add`, `sub` | a `date` or a `time`, and `measure(δ)` | the kind of the first operand |
| `sub` | two dates, or two times | `measure(δ)` |

`δ` is the dimension of the duration (3.3). No other combination with an amount is typed. A ratio is not divided by a measure of a dimension. `mod`, the approximate functions and a power with another exponent take no measure of a dimension.

- **Ranges.** `range(e₁, e₂) : range(R)` when both are of `R`. `lower(e) : R` and `upper(e) : R` when `e : range(R)`. `member(e, e') : boolean` when `e : R` and `e' : range(R)`.
- **Junctions, choice, veto.** `and` and `or` of booleans are `boolean`. `choose` has the type `T` when every condition is `boolean` and every body, the default included, is of `T`. `veto(m, T) : T`.
- **Lists.** `[e₁, …, eₙ] : list(E)` when every `eᵢ : E`. `e₁ ++ e₂ : list(E)` for two lists of `E`. Let `e : list(T)` and `y : T`: `map(e, y. e') : list(E')` when `e' : E'`; `filter(e, y. c) : list(T)`, `any` and `all : boolean`, and `find : T`, when `c : boolean`; `sort(e, y. e', dir) : list(T)` when `e'` is of an ordered type; `sum(e, y. e') : T` when `e'` is of the type `T`, a `number` or a measure, which is written so that the sum of an empty list is the zero of its kind (7.10); `product(e, y. e')` is of the type of `e'`, a `number` or the ratio; `top(e, e') : list(T)` when `e' : number`; `first(e) : T` and `last(e) : T`.
- **Keys.** `unique(e) : boolean` and `index(e) : keyed(D̄, P̄)` when `e : list(inst(D̄))` and every definition of `D̄` has a key whose parts have the types `P̄`. `lookup(e, ē) : inst(D̄)` when `e : keyed(D̄, P̄)` and each `eⱼ` is of the kind of its part.

**Lengths.** A program is accepted with **lengths** `λ`, evidence like the ranking: a number for every expression and every binder of a list or a keyed type, which no list or table that it is can exceed. With `N` the greatest number of rows and elements of a request (6.6), they are right when:

- `[e₁, …, eₙ]` has at least `n`; `e₁ ++ e₂` at least `λ(e₁) + λ(e₂)`; `map`, `filter`, `sort` and `top` of `e` at least `λ(e)`;
- `index` of `e` has at least `λ(e)`;
- a `choose` has at least the length of its default and of each body;
- a read of a binder has at least the length of the binder;
- a read of a member, and a projection, have at least that of the member, in every definition of `D̄`;
- a member with a `given` of a list type has at least that of its fallback and of every argument that binds it, and at least `N` when a request can supply it (7.2); the binder of its constraints at least that of the member.

### 6.4 Program well-formedness

A program is well typed when:

1. every declared type is well formed (4.3), and every member's expression has its declared type;
2. every measure is well formed (3.3): a derived measure is declared from measures listed before it, with exponents other than zero, and its dimension is not empty;
3. every table of a measure is well formed: its unit names are distinct; every constant size is greater than zero and within the limit of exact arithmetic (8.2); every size of a row of a measure of a dimension of its own is a `number`, and of a row of a derived measure an amount of a combination of units of its factors, of the dimension of the measure; the tables of one measure are linked as 3.3 says; the measures of the duration and of the calendar period have `second` and `month` of size 1;
4. the key of a definition (5.1) names distinct members of it, in order, whose types are the types of the parts of a key (4.1), and of which only the last is a range (4.3);
5. every `given` is the whole expression of the member whose label it names (5.4);
6. every member with a `given` of an instance type has a fallback, or every application of its definition binds it and no request makes an instance of its definition;
7. scopes are as 6.1 requires.

### 6.5 Acceptance

A program is **accepted** with a ranking and lengths when it is well typed (6.4), ranked by the ranking (6.2), and the lengths are right (6.3). Acceptance depends on no request.

### 6.6 Limits, the bound and the plan

Planning takes a program, its ranking, its lengths and **limits**: the greatest number of steps of an evaluation, and the greatest number `N` of rows and of elements of other lists of a request, together. A plan holds for its limits. The **bound** of a program under the limits is a number of steps that no accepted request exceeds; it follows from the number of frames each scope can have, by the lengths. A program whose bound is above the step limit, or above 1,073,741,823, is rejected, and so is a program that is too large: one with more than 1,048,576 expressions, scopes, definitions or measures, a definition with more members than that, a `given` with more constraints, a table with more units, an expression with more operands or branches, or a length above 1,073,741,823. Of a program that is rejected, `plan` reports for every expression, definition and measure, and for the program as a whole, the first kind of premise that does not hold there: of scope, of ranking, of typing, of lengths.

**The bound.** A step evaluates one place once (7.1), so the bound is the number of places that can exist. Let `N` be the greatest number of rows and elements of a request, and `|Γ|` the number of expressions of a scope `Γ` that no list operator's body holds: of a definition, every expression of its members, of the constraints and fallback of each `given`, and of the size of each unit of its tables; of `given`, its three members (5.4). The scopes are the definitions, `given` among them, and the bodies of the list operators. The number of frames `F` of a scope is:

- of a definition `D`: 1 for the root, plus `F(Γ)` of the scope `Γ` of every application of `D` in the expressions of a definition listed after `D` (6.2), plus `N` when a member open to the request has a list of instances of `D` as its type, a row member (5.5) among them (7.2). `given` has the application in each member with a `given`, and so it is counted once, by the same rule;
- of the body of a list operator on a list expression `e` in a scope `Γ`: `F(Γ) · λ(e)`.

The **bound** is `Σ F(Γ) · |Γ|` over the scopes. **Reading:** the places of a request are no more than that, by the lengths, since a frame is made in one way only (7.1).

## 7. Dynamic semantics

### 7.1 Frames, instances, thunks and places

- A **thunk** is a ready value, or an expression with the frame it is evaluated in. Forcing a thunk gives `val(v)` for a ready value `v`, and otherwise the outcome of its expression in its frame.
- An **instance** `inst(f, p, A)` has a definition `f`, a path `p` and its arguments `A`, each a thunk.
- A **frame** `Φ = (i, B)` has an instance and binder bindings. The **instance frame** of `i` is `(i, [])`. Lookups take the nearest binding.

**Places.** A place `(Φ, e)` is an expression `e` in a frame `Φ`. Every member has a place of its own in the instance frame of every instance, and every read of the member reads it. A frame is made in exactly one way: as the root's, for the instance of an application at one place, for one row of a request, for the constraints of one member of one instance, or for one element of a list operator at one place. It is named by that. So a place is named too. Two expressions of a program are two places in one frame, also when they are written the same, and two elements or rows are two frames, also when they hold equal values. Evaluating one place, once, is one **step**.

**Answers.** An **answer** for a program, a request and a set of places is a finite sequence of entries, each a place and its outcome. Every place has at most one entry; every place that the rule of an entry's expression reads has an earlier entry; the outcome of an entry is what that rule gives from the outcomes it reads; and the places of the set have entries. By induction, two answers for the same program and request give every place they share the same outcome. Evaluation is the function `eval` from a plan and an accepted request to the answer for the root places. An answer holds no reads.

**Explanations** are given when they are asked for. The function `explain` takes a plan, an accepted request and a place, and gives the answer for that place in which every entry has its **reads**: the places its rule reads, in order. Evaluation is deterministic, so the explanation is that of the evaluation that was run.

### 7.2 The request and the root

A request is a finite map from keys to request values, for the root definition `f₀`. A request value is one of: a boolean; a number, a text, a date or a time; an amount, a number with a unit named in full; a range of two such values; a list of such values; or a row count.

**Instance sites.** Which keys a request may give is static. The sites are the root, every application in the expressions of a site's definition, and every row of a member open to the request whose type is a list of instances of one definition, `list(inst([D]))` or `list(row(D))` (a row member is the second, 5.5); each site has a path pattern, in which a row is a wildcard, and the members with a `given` that nothing binds there. A key is **of** a member when it matches a site's pattern followed by the member's label and the member can be supplied: its type contains no instance type, or it is a list of instances of one definition. A member whose type is a list of instances of several definitions can be supplied by no request. A row of such a member is an instance of its definition. At most one member has a key.

**Shape.** A request value has the shape of a type: a boolean, a number, a text, a date or a time for that type; an amount for `measure(M)` when its unit, one factor or a combination, has the measure `M`, and every factor, read in the instance it names, has a rank lower than that of the `given` of the member (6.2), so that a request cannot make a member read a unit that reads the member; two values of the shape of `R`, in either order, for `range(R)`; a list of values of the shape of `E` for `list(E)` with `E` not an instance type; a row count for a list of instances of one definition. A value with a number beyond the limit of exact arithmetic, a text with a surrogate or beyond that limit, or a date or time that is not representable has the shape of no type.

**Reading:** a request value names a unit by the path of an instance, the measure and the unit.

**Well-formed request.** The keys are distinct, every key is of a member, and every key below rows is of a row that the request has. A value of the wrong shape does not make a request ill formed: it is a veto where it is read.

A request is **accepted** by a plan when it is well formed and within the plan's limits: its row counts and the lengths of its lists add up to at most `N`. The function `intake` decides it. The theorems assume an accepted request.

**More data.** A request `σ'` has more data than `σ` for an answer when they differ only at keys that are open in that answer. Another value at a key that has a value or a veto is another question, and so is another value at a key with a fallback.

**The root.** The root instance has the path `[]` and no arguments. Its members are evaluated in its instance frame.

### 7.3 Order of reads, vetoes and open

The order in which an expression reads others is part of the semantics. Everything a rule reads, it needs. Every construct reads left to right unless its rule says otherwise. Where a rule reads an expression that is not a value and does not say otherwise, its outcome is that of the read. Each rule names the forms of the values it reads: in an accepted program and request no other form occurs (theorem 1).

**Origins.** If a rule reads a veto and gives a veto, it gives that of the first such read, with its message and origin. A veto that a rule gives otherwise has the rule's own place as origin. An operation itself knows no place: it gives a value or a message, and the rule that applies it adds the place.

**Reading:** which answers do not depend on a veto is fixed by the rules: `and`, `or`, `any` and `all` with an operand that decides them (7.5). A branch that is not chosen is not read.

### 7.4 Strict operators

A strict operator over operands `e₁ … eₙ`:

1. Read the operands in order. Stop at the first that is a veto; the outcome is that veto.
2. Otherwise, if some operands are `open(Kᵢ)`, the outcome is `open(⋃ Kᵢ)`.
3. Otherwise apply the operation to the values.

An open operand does not stop the walk: a later veto is the outcome, because no data could produce a value.

Strict are `prim`, `unit`, `range`, `lower`, `upper`, `member`, `++`, `top`, `lookup`, and the element walks of `filter`, `sort`, `sum`, `product`, `unique`, `index` and of constraints.

### 7.5 `and` and `or`

`and(e₁, …, eₙ)`: read operands up to and including the first `val(bool(false))`. If there is one, the outcome is `val(bool(false))`. Otherwise, if some operands are open, it is open for all their keys. Otherwise, if some operand is a veto, it is the first veto in order. Otherwise it is `val(bool(true))`. `or` is the dual. `any(e, y. c)` is `or` and `all(e, y. c)` is `and` over the conditions of the elements, in order.

### 7.6 `choose`

`choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ)` reads the conditions from `cₙ` down. At the first that is `val(bool(true))`, the outcome is that of its body. A condition that is a veto or open is the outcome. If every condition is false, the outcome is that of `e₀`.

### 7.7 `veto`

`veto(m, T)` is `veto(m, π)` with `π` its own place.

### 7.8 `given`

The `given` of a member `l : T` in instance `i`, with constraints `φ`, takes the first of:

1. **Bound by an argument:** the outcome of the argument.
2. **Supplied** by the request at the key of `l`: when the value has the shape of `T`, its reading; otherwise `veto`, "the value has the wrong shape", with the place of the `given` as origin.
3. **Not supplied, with a fallback:** the outcome of the fallback.
4. **Not supplied, without a fallback:** `open({k})`, with `k` the key.

Then, when that is a value `v`, the constraints are checked as a strict operator (7.4) over the checks: `cⱼ` with `y` bound to `v`. A false check is `veto(mⱼ, π)` with `π` the place of the `given`. A check that is a veto keeps its origin. An open check makes the outcome open, unless another check is a veto. When every check is true the outcome is `val(v)`.

Constraints apply alike to a bound, a supplied and a fallback value.

**A supplied value** is read so: a boolean, number, text, date or time is itself. An amount `n` with a unit is `n` times the size of the unit (7.11), by the primitive `mul`; when a size is open, the value is open, and when it vetoes, that veto. A range reads its ends and orders them (7.12). A list reads its elements, strict over them. A row count `n` is the list of the `n` rows, instances one level down the request.

### 7.9 Names, projection and application

- A literal is its value.
- A member `l` of the frame's instance: the outcome of the member's place.
- A binder: force its thunk. `self`: the instance of the frame.
- `e.l`: read `e`; for an instance, the outcome of the place of its member `l`.
- An application is `val(inst(…))` at once, its arguments bound as thunks of the caller's frame. Nothing is read.

### 7.10 Lists and keyed tables

- `[e₁, …, eₙ]` is a list of the thunks of its elements in the current frame. `e₁ ++ e₂` concatenates.
- `top(e, e')`: with a count that is a whole number of at least zero, the first elements up to the count; otherwise `veto("the count is not a whole number")`.

Every other list operator first reads its list. The element frame `Φⱼ` is the current frame with the binder bound to element `j`.

- `map`: the list of the thunks of `e'` in the `Φⱼ`. No element is read.
- `filter`: strict over the conditions; the elements whose condition is true.
- `sort`: strict over the keys; the elements ordered by the operand values of their keys, ascending or descending, equal keys keeping their order.
- `find`: reads the conditions in order; at the first true one, the outcome of the element; a veto or open condition is the outcome; when none is true, `veto("no element matches")`.
- `first`, `last`: force the element; `veto("the list is empty")` for an empty list.
- `sum`: strict over the bodies, then the left fold of `add` from zero, which is the zero of the type `T` of the expression: the number 0, or the amount 0 of its measure. The first primitive veto is the outcome.
- `product`: `veto("the list is empty")` for an empty list; otherwise as `sum`, with `mul` from one.

**Keys.** A part of a key **matches** a scalar or a boolean: a range when it contains it, and any other part when it is equal to it. A key matches values when every part matches its value. Two keys **conflict** when there are values that match both. Rows are **distinct** when no two of them conflict.

- `unique(e)`: reads the list, then for every element, in order, its instance and the members of its key, strict (7.4) over all of them; whether the rows are distinct.
- `index(e)`: reads as `unique`; the keyed table of all those rows when they are distinct, and `veto("duplicate key")` otherwise.
- `lookup(e, ē)`: the instance of the row whose key matches the values, or `veto("no element matches")`.

A key part that is a range containing no value is `veto("the key contains no value")` where `unique` or `index` reads it.

### 7.11 Units

**The size of a unit** `u` of `M` in an instance `j` is the outcome of the size of row `u` in the table of `M` of `j`, in the instance frame of `j`. A size that is not greater than zero is `veto("the scale of the unit is not positive")`.

`unit((e₁, M₁, u₁)^k₁ …)` reads the instances `eᵢ`, then the sizes, each as by a strict operator (7.4). Its value is the amount that is the product of the sizes to their exponents, by the primitives `pow` and `mul` in the order of the factors, the first primitive veto being the outcome.

An operator on amounts applies its primitive to their numbers, and gives an amount of the measure of its type (6.3), or a number.

### 7.12 Ranges

- `range(e₁, e₂)`: strict over both; the two values, the one with the greater operand value second.
- `lower(e)`, `upper(e)`: the stored end.
- `member(e, e')`: whether `operand(lo) ≤ operand(x)` and `operand(x) < operand(hi)`.

### 7.13 Typing of values, thunks and frames

A judgment of a list or a keyed type is **within** a number `n`, which no list or table that it speaks of exceeds. A scope of this section gives every binder of such a type a number.

`Φ ⊨ v : T` is the least relation with:

- `Φ ⊨ bool(b) : boolean`, and a number, text, date or time has its type;
- `Φ ⊨ amt(q, M) : measure(M)`;
- `Φ ⊨ range(v_lo, v_hi) : range(R)` when both ends are of `R`;
- `Φ ⊨ list(ℓ₁ … ℓₘ) : list(E)` within `n` when `m ≤ n` and every `ℓⱼ` is a thunk of type `E` at `Φ`;
- `Φ ⊨ keyed(…) : keyed(D̄, P̄)` within `n` when it has at most `n` rows, they are distinct, the key of each has an ordering with the key of each, its own included, and they are well-typed instances of `D̄` with keys of `P̄`;
- `Φ ⊨ inst(i) : inst(D̄)` when `i` is well typed and its definition is in `D̄`, and `Φ ⊨ inst(i) : row(D)` when moreover its definition is `D` and `i` is a row that a row member of the instance of `Φ` holds.

Keys **have an ordering** when, at every position both have, their parts do: two parts that are no ranges when both are of one kind, two ranges when their lower ends are ordered, a range and a part that is none when the lower end is ordered with it. A part that is no range has none with a range.

An outcome has type `T` at `Φ` when it is `val(v)` with `Φ ⊨ v : T`, any veto, or open for any non-empty set of keys.

A thunk has type `T` at `Φ`, within `n`, when it is a ready value of type `T`; an expression `veto(m, T')` with a well-typed frame; or an expression `e` with a frame `Φ'` well typed for `Γ'`, with `Γ' ⊢ e : T'` within `n`, where `T'` at `Φ'` **transports** to `T` at `Φ`: `T' ≼ T`, and `row(D)` moves to `row(D)` only between frames of one instance.

An instance is **well typed** when every argument binds a member with a `given` and has its type within its length.

A frame is **well typed for** a scope when the types of the scope's binders are well formed in it, its instance is a well-typed instance of the definition of the scope, and it binds each binder to a thunk of its type within its number.

**Reachable occurrences.** The **root occurrences** are the places of the members of the root instance. An occurrence is **reachable** when it is a swept occurrence (10.4), or when the rule of a reachable occurrence reads it.

## 8. Primitives

### 8.1 Interface and contract

The primitives have this interface:

- `apply(op, v̄)`: the primitive `op` on the operand values `v̄`, giving `val(v)` or `veto(m)`;
- the ordering of two operand values of one ordered kind: numbers, ratios, dates and times; on numbers and on ratios it is the order of ℚ (3.1);
- equality on booleans and on scalars of one kind: structural on booleans, numbers, ratios and texts; on dates and on times, holding exactly when each is at or before the other (3.4);

The **primitive contract** has three parts:

- **soundness**: every primitive applied to operands of the kinds the operator table (8.2) admits returns `val(v)` with `v` of the stated kind, or `veto(m)`; every range a primitive returns is `range(lo, hi)` with both ends of the stated kind and `operand(lo) ≤ operand(hi)`; the ordering is a total preorder on each ordered kind: `compare(a, a)` is `eq`, `compare(b, a)` is the reverse of `compare(a, b)`, and `a ≤ b` and `b ≤ c` give `a ≤ c`, where `≤` means that the ordering is `lt` or `eq`;
- **definition**, on operands of the kinds the operator table admits:
  - the rational arithmetic, the rounding, `abs`, `to_number` and `to_ratio` are the functions of 8.2, with their vetoes, and the approximate functions equal the definition of 8.3;
  - `lt`, `le`, `gt` and `ge` follow the ordering; `is` is the equality; `not` is negation (8.2);
  - `add` and `sub` on dates and on times are the functions of 8.4, with their vetoes;
  - `text_length` is the number of Unicode code points of its text;
- **flatness**: a primitive returns a boolean, a scalar, or a range of two scalars. It never returns a list, an instance or an amount, so a value a primitive builds holds no thunk.

### 8.2 Operator table

A primitive reads the operand values (3.1): an amount of a dimension as a `number`, an amount of the ratio as a `ratio`.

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
| `text_length` | `(text)` | `number` |
| `add`, `sub` | `(date, number)`, `(time, number)` | the kind of the first operand |
| `sub` | `(date, date)`, `(time, time)` | `number` |

A product keeps the kind of the factor that is not a ratio, a quotient the kind of its numerator, and a power the kind of its base. A number plus or minus a ratio has no entry: it is ambiguous (`n * (100% + r)` or `n + n * r`). On a date or a time the `number` operand and the `number` result are seconds: an amount of the duration is read as its number of seconds, since the unit `second` has size 1 (3.3), and the typing rows of 6.3 give them back as amounts of the duration.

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

- `add(d, n)` and `sub(d, n)` on a date or a time `d`: `d` moved by `n` seconds, later for `add`, earlier for `sub`. `n` must be a whole number of microseconds, else `veto("the seconds are not a whole number of microseconds")`. A date that is not representable (3.4) vetoes with `veto("the date is out of range")`, and a time whose standing is not within the limits of 3.4 with `veto("the time is out of range")`.
- `sub(a, b)` of two dates or of two times: the seconds from `b` to `a`, exact, negative when `a` is before `b`. Of times, from where `b` stands to where `a` stands.
- `text_length(s)`: the number of code points of `s` (3.1).

### 8.5 The standard library: the calendar

The IR has no calendar. The calendar is a standard library: definitions that the front end includes in a program that reads dates, written in the expressions of 5.2 and the primitives of 8.2. The IR checks and evaluates them as any definitions, and a program reads them by a closed application (6.1). Their meaning is the library's own, and is proven of the library in work of its own, not as a guarantee of the IR. **Reading:** this is the library, which the Lean is to hold as a program with the theorem at its end. An offset `o` is a number of minutes, whole and less than 1,440 either way, else `veto("the offset is not valid")`. The `origin` is the date 0001-01-01T00:00 in UTC.

`Calendar(at, offset)`, with `at` a `date` and `offset` a `number`, has the members:

- `local`, the seconds of `at` from the origin in the offset: `(at - origin) / unit(self, duration, second) + 60 · offset`;
- `day`, `floor(local / 86400)`, the days since 0001-01-01 of the local calendar, and `clock`, `local - 86400 · day`;
- `civil_year`, `civil_month` and `civil_day`, the Gregorian date of `day`. With `z = day + 306`, `era = floor(z / 146097)`, `doe = z - 146097 · era`, `yoe = floor((doe - floor(doe / 1460) + floor(doe / 36524) - floor(doe / 146096)) / 365)`, `doy = doe - (365 · yoe + floor(yoe / 4) - floor(yoe / 100))`, `mp = floor((5 · doy + 2) / 153)`: the day is `doy - floor((153 · mp + 2) / 5) + 1`, the month is `mp + 3` for `mp < 10` and `mp - 9` otherwise, and the year is `yoe + 400 · era`, plus 1 for a month of at most 2;
- `year`, `month` and `week`, each a `range(date)` from the first instant of the local year, month or week containing `at` up to the first instant of the next. A week starts on Monday: 0001-01-01 is a Monday, so it starts at `day - mod(day, 7)`;
- `time`, `00:00 + (clock - 60 · offset) · unit(self, duration, second)`: the time of day of `at` in the offset, as a standing (3.4).

An instant of a local day `k` and clock `σ` is `origin + (86400 · k + σ - 60 · offset) · unit(self, duration, second)`, and the days since 0001-01-01 of a Gregorian date `(y, m, d)` are `z - 306` with `y' = y` less 1 for `m ≤ 2`, `era = floor(y' / 400)`, `yoe = y' - 400 · era`, `doy = floor((153 · c + 2) / 5) + d - 1` with `c = m - 3` for `m > 2` and `m + 9` otherwise, `doe = 365 · yoe + floor(yoe / 4) - floor(yoe / 100) + doy` and `z = 146097 · era + doe`. A year is a leap year when `mod(y, 4) = 0` and `mod(y, 100) ≠ 0` or `mod(y, 400) = 0`. A month has 31 days, but 30 for April, June, September and November, and 28, or 29 in a leap year, for February.

`Shifted(at, months, offset)` has the member `date`: `at` moved by `months`, an amount of the calendar period, which is read as the number `n = months / unit(self, period, month)` and must be whole, else `veto("the months are not a whole number")`. With `civil_year` and `civil_month` those of `Calendar(at, offset)` and `t = 12 · civil_year + civil_month - 1 + n`, the year is `floor(t / 12)`, the month `t` less 12 times that, plus 1, and the day is the least of `civil_day` and the days of that month. The result is that day at `clock` in the offset.

`Spanned(between, offset)`, with `between` a `range(date)`, has the member `months`: the amount of the calendar period `n · unit(self, period, month)`, for the greatest whole `n` with `Shifted(lower, n, offset) ≤ upper`. It is the difference of `12 · civil_year + civil_month` of the two ends, or one less when that shift is after `upper`.

A result that is not representable vetoes with the message of the addition (8.4). Each definition of the library that reads `unit(self, duration, second)` or `unit(self, period, month)` has a table of the duration with the unit `second`, or of the calendar period with the unit `month`, as 3.3 requires.

**The library's theorem.** For every date and every valid offset, `civil_year`, `civil_month` and `civil_day` of `Calendar` are the Gregorian date of the local day of the date; the instant of a Gregorian date, taken in the same offset, is the date; every month has its days; `month`, `year` and `week` contain the date, and the next of each starts where it ends; `Shifted` is the date of the clamped day; `Spanned` is the greatest whole number of months that fits. Wherever a result is representable the library gives it, and otherwise a veto.

## 9. Time

The IR has no construct for time. Every date of a computation is data: a member with `given` (5.4), supplied by the request or bound by an application. The front end names them (`SUGAR.md`). Evaluation reads no system time. Versions are lowered by the front end (`SUGAR.md`).

A date is an instant and a time is a standing (3.4). The calendar is the standard library of 8.5, and an offset is a number that its definitions take.

## 10. Reads and swept occurrences

### 10.1 Traces

The **trace** of an occurrence is the sequence of occurrences that evaluation reads for it, in the order of section 7: the occurrence, followed by the traces of what its rule reads. The explanation of a result is exactly its trace, with every place once and links to what it read, presented in surface terms by the front end. Nothing else is part of the explanation.

### 10.2 What each rule reads

A literal, `self`, an application, a list literal and `veto` read nothing. A name reads its place. A projection reads its operand, then the member. A `given` reads the argument, the supplied value or the fallback that it takes, with the sizes that a supplied amount needs, then its constraints. A strict operator reads its operands up to the first veto. `and`, `or`, `any` and `all` read up to the first operand that decides. `choose` reads conditions, then at most one body. A list operator reads its list, then what 7.10 says. A unit reads its instances, then its sizes.

### 10.3 Entries

The outcome of an expression whose value is an instance or a list covers which instance or list it is. Its members and elements have outcomes of their own.

### 10.4 Swept occurrences

The **swept occurrences** are the least set that contains the root occurrences and, for every swept value: for a list, each element that is an expression in a frame; for an instance, the place of each member. A response needs these. The set is finite. The function `sweep` takes what `eval` does and gives the answer for the swept places.

## 11. The front-end boundary

The IR is a checked format: the front end writes every annotation, and the static semantics only checks them. The front end decides:

- the measures of the program, and the tables of each definition;
- the declared type of every member;
- the definition set of every projection;
- the ranking and the lengths, which are evidence;
- the application names, and so the request keys;
- the definition of the instance at every site of a request (7.2), and the application that every name stands for in its definition: evidence like the ranking, which the static semantics checks;
- the full name of every unit, from the shorthands of the surface;
- the instant of every date the surface writes, the standing of every time, the standard library in a program that reads dates, and the offset and closed application of every calendar call (8.5);
- the lowering of every surface construct, the static checks that are not part of the IR, the request errors, the delivery of the caller's keys, and the responses (`SUGAR.md`).

A front-end check never replaces an IR rule: a program the front end emits is accepted or rejected by the IR alone, and the IR's checker accepts exactly the programs that section 6 accepts. That a shorthand names the right unit is proven of the front end, in work of its own.

## 12. Theorems

| # | Guarantee | Theorem |
|---|---|---|
| 1 | **Answering.** Planning and intake always answer | 0 |
| 2 | **Acceptance.** Planning accepts exactly the valid programs within the limits, and otherwise says what is wrong and where. Intake accepts exactly the well-formed requests within the limits: by the keys, the numbers of rows and the lengths of lists, and by no other value | 0 |
| 3 | **Termination.** A program that plans always runs, within its bound | 0, 2 |
| 4 | **Soundness.** Every value has the type that planning gave it; a veto, and open, have every type | 1 |
| 5 | **Provenance.** Every veto names where it was raised, and every open key a `given` that waits for it | 4 |
| 6 | **Stability.** With more data a value stays the same value, and a veto stays a veto | 7 |
| 7 | **Explanations.** An explanation is exactly what evaluation read | 5 |
| 8 | **Units** never mix | 1, 6 |
| 9 | **Precision.** Exact arithmetic is exact; an approximate function gives the nearest value, or vetoes | 8 |
| 10 | **Determinism.** The same program and request give the same answer, origins included | 3 |
| 11 | **Keys.** A key contains a value, no two rows of a keyed table conflict, and a lookup finds the one that matches | 9 |
| 12 | **A veto is final.** Nothing catches a veto | 10 |

Stated for a plan of a program (6.6) and an accepted request (7.2).

0. **Answering.** `plan` and `intake` always answer. `plan` gives a plan exactly when the program is accepted (6.5), is not too large, and its bound is within the step limit and at most 1,073,741,823 (6.6), and otherwise the rejections of 6.6. `intake` accepts exactly the well-formed requests within the limits (7.2); of the values at the keys it decides only by the numbers of rows and the lengths of lists. `eval` always answers: it fails nowhere, takes at most the bound of its plan in steps, and its result is the answer for the root places. `sweep` always answers, with the answer for the swept places (10.4).
1. **Type soundness.** If a place `(Φ, e)` is reachable, `Φ` is well typed for `Γ` and `Γ ⊢ e : T`, its outcome has type `T` at `Φ`, within `λ(e)` for a list or a keyed type. The frame of every reachable place is well typed for a scope in which its expression is typed. The length holds for every well-typed frame, reachable or not.
2. **The answer exists.** For every accepted request there is an answer for the swept places, with at most as many entries as the bound, each of them swept or read by a later one.
3. **Determinism.** Two answers for the same program and request agree on every place they share.
4. **Provenance.**
   - **Passed on:** if the rule of a place reads a veto and gives a veto, it is that of the first vetoed read, with its message and origin.
   - **Raised:** otherwise the origin of its veto is the place itself, and the place is one that can raise the message (3.2).
   - **Found:** so the origin of every veto is in its trace, has that veto, and reads no veto that it passes on.
   - **Open:** if a place is `open(K)`, `K` is not empty, and for every key of `K` its trace has a `given` of that key that nothing supplies and that has no fallback.
5. **Explanation faithfulness.** The outcome of a place and the places it reads, in order, are determined by the outcomes of the places it reads. `explain` always answers; the places reached from it by the reads of that answer are the places of its trace, each once, with the outcome that `eval` and `sweep` give that place.
6. **Units.** For a reachable place as in theorem 1:
   - an amount of an expression of type `measure(M)` is of `M`;
   - the amounts that `add`, `sub` (a date or a time with an amount of the duration excepted), the comparisons, `round`, `floor`, `ceil`, a range, `member`, `sum`, `sort` and the keyed operations combine or compare are of one measure;
   - a `mul`, `div` or `pow` with an amount of a dimension gives a number when the computed dimension is empty, and otherwise an amount of that dimension, whose number is the exact product, quotient or power of the numbers;
   - every size that evaluation uses is that of the unit the expression or the supplied value names, read in the instance it names, is greater than zero, and for a combination is the product of such sizes to their exponents;
   - the tables of every measure are linked by units of one name and one constant size;
   - an amount written as `n` of a unit, divided by that unit, is `n`.
7. **Stability.** Let `σ'` have more data than `σ` for an answer, and let a place have an entry in it and be reachable under both. If it is a value under `σ`, it is the same value under `σ'`. If it is a veto under `σ`, it is a veto under `σ'`, of which the message and the origin may be others.

**Lemma (range order).** Every range value that a reachable place yields or stores has `operand(v_lo) ≤ operand(v_hi)`.

8. **Exact arithmetic is exact**, and an approximate function gives the result of 8.3.
9. **List keys.** Every key of a keyed table matches some values, and no values match the keys of two of its rows. An `index` that gives a value holds the rows of every element, in order. A `lookup` that gives a value gives the instance of the row whose key matches.
10. **A veto is final.** If the rule of a place reads a veto, the place is a veto, with two exceptions, both for `and`, `or`, `any` and `all`: when an operand decides it, it is that value, and otherwise, when an operand is open, it is open.

## 13. Where it is implemented and proven

`core/src` (crate `lemma-core`) and `core/lean` are of the design before this one. They do not implement this document. The code of what the design leaves unchanged, such as exact arithmetic and the approximate functions, is in `core/src/math`. The date code there is of the earlier representation of dates (3.4) and does not carry over as it is. `VERIFIED.md` describes what is in the code and the proofs.
