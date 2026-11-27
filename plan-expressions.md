# Plan: the intermediate representation

Status: for your approval. Nothing of it is built.

The Lean implementation is what has to be right. It is written anew from this design. `CORE.md` records the decisions until the Lean is right, and is then removed.

## 1. Your design

### Expressions and values

| # | Decision |
|---|---|
| D1 | The representation comes first. The surface is sugar over it, and sugar limits what may be written |
| D2 | Everything is an expression. A data and a rule are no different. A definition is a function |
| D3 | `given` has a definition of its own |
| D4 | A supplied value of the wrong shape is a veto, and so is one that a constraint refuses |
| D5 | Nothing supplied and no fallback is open. So is a supplied value whose unit or constraint is open |
| D6 | A veto carries its origin: the exact place that raised it, the expression with its instance or row. It passes on unchanged, the first one read wins, and a caller gets it without asking for an explanation |
| D7 | Complete type soundness, always and everywhere. No guarantee gets weaker unless you decide it |
| D22 | A veto is final. Whatever reads a veto is that veto, unless its answer does not depend on it. Nothing catches a veto |

### Tables

| # | Decision |
|---|---|
| D8 | Units of measure are tables, with the structure of a list. Other tables work the same way |
| D9 | Columns are constants, and so are the keys the program refers to. Other values and rows may come from data |
| D10 | Keys are optional. Without keys, order and duplicates remain. With keys, no two overlap |
| D11 | Each table has one constant dimension |
| D12 | Each instance has its own table, so sizes may differ per row or per import. One table never holds conflicting units |
| D13 | The tables of one measure share at least one unit with the same name and the same factor |
| D14 | Tables are proportional. An offset, as of a temperature, is an ordinary rule |

### Measures

| # | Decision |
|---|---|
| D15 | A measure value is an amount in a measure. A table supplies unit sizes, and converting multiplies with one |
| D16 | The representation always qualifies a unit, as in `spec.type.unit`. A shorthand is sugar of the front end, where one meaning is possible |
| D17 | A conversion uses exactly the unit it names, also another instance's |
| D18 | A value supplied in a unit names it in full, as in `10 spec.type.unit` |
| D19 | Derived measures are covered by the tables. They may be declared from measures, as `money/period`, and their units are the combinations of theirs |
| D20 | A name for a derived measure is optional. What has one dimension combines, as the sum of two measures of `money/period` |
| D21 | Ratios are an ordinary measure without a dimension, distinct from numbers, with `percent` and `permille` the same everywhere |

## 2. How I read it

This section is mine. It is derived from section 1 and is wrong wherever it departs from your intent.

### 2.1 The parts

| Part | What it is |
|---|---|
| Definition | named expressions, each with a name, a type and an expression |
| Instance | a definition applied |
| `given` | what a caller supplies for a key, or its fallback |
| Table | rows with constant columns, and keys where a row is found by name |
| Table of a measure | one row per unit: its key and its size. The table has one dimension |
| Base measure | a table that brings a dimension of its own |
| Derived measure | measures, each with an exponent. Its units are every combination of their rows |
| Measure value | an amount in a measure, whose type has a dimension |

Planning knows columns, referred keys and dimensions. It reads no size that comes from data.

### 2.2 Examples

```lemma
spec invoice

data rate: number

data money: measure
  -> unit eur: 1
  -> unit gbp: rate

rule fee: 3 gbp
```

| Key of `money` in one instance | Size |
|---|---|
| `eur` | 1 |
| `gbp` | `rate` |

`fee` is 3 times the size of `invoice.money.gbp`. Another row of `invoice` may size `gbp` differently.

The representation can hold a derived measure by its factors. This is not syntax of Lemma:

```
money  = rows:  eur size 1,  usd size 0.88
labor  = money ^ 1 * duration ^ -1
```

| `money` row | `duration` row | Size |
|---|---|---|
| `eur` | `second` | 1 |
| `eur` | `hour` | 1 / 3600 |
| `usd` | `second` | 0.88 |
| `usd` | `hour` | 0.88 / 3600 |

- The dimension is money 1, duration -1.
- A combination needs no declared measure. `labor * rent` has the dimension money 2, duration -2.
- A named unit with a coefficient of its own, such as `kilonewton`, is an added row.
- All factors of one measure come from one table.
- A factor comes before what is derived from it, exponents are within 1,024, and every measure has a unit with a constant size.

### 2.3 `given`

| What the caller supplies at the key | Result |
|---|---|
| a value of the type that the constraints accept | that value |
| a value of another shape | veto |
| a value that a constraint refuses | veto |
| a value whose unit or constraint is open | open |
| nothing, and there is a fallback | the fallback |
| nothing, and there is no fallback | open |

A term has a value, a veto, or is open. An open term names the keys that are open. A veto names its origin. A veto of a supplied value arises where the value is read, before any rule uses it, and passes on from there (D22). An author avoids a veto by stating the condition, so that what would veto is not read.

### 2.4 What follows for units

- A conversion is a multiplication or division by the size of a named unit. It needs no term of its own.
- A value remembers no rate. So there are no owners on values, no origins in types and no descriptors that keep or forget them.
- Adding is plain addition of amounts. Dimensions agree by type.
- There is no resolution of unit names in the representation.
- A response uses the named units that are available, each with its full name.
- The tables of a measure, across instances and versions, are linked by units of one name and factor, directly or through a chain (D13). Any other unit may differ, as a rate does.

### 2.5 What this replaces

| Earlier decision or guarantee | Now |
|---|---|
| An invalid value waits | A veto (D4) |
| A conversion never reads another instance's rate | It reads the unit it names (D17). That a shorthand names the right one is proven of the front end |
| A picked row value keeps its row's scale, and a forgotten owner is `several` | No owners (D15, D17) |
| Two declared measures are not added | What has one dimension combines (D20) |
| `is veto` catches any veto, as in Lemma 0.11.4 | No catching (D22). A consumer of a spec states the condition under which it does not ask. A list of options vetoes when none matches and one of them vetoes |
| Every unit that two declarations share agrees | One shared unit of one factor links them (D13) |
| A response shows every unit it can | It uses the named units that are available |
| "More data" includes correcting an invalid value | It fills open keys only. Another value at a vetoed key asks another question |

### 2.6 Terms

Each construct is in the representation only if it cannot be written with the others.

| Construct | State |
|---|---|
| Literal, name, projection, application | needed |
| `given` | needed |
| Primitive operations, `and`, `or`, `choose` | needed |
| `veto` | needed |
| `is_veto` | removed (D22) |
| Table, rows from a request, reading a row by its key, the operations on rows | needed |
| `entry`, `unique`, `index` | expected to become the table and its keys |
| Implicit parameters, the request's instant | to be justified again |
| Unit literal, magnitude, measure primitive, measure sum | removed |

### 2.7 Veto origins

The origin of a veto is the exact place that raised it (D6): the expression, with its instance, row or element. Every expression that can raise a veto is told apart from every other, also from one written the same, and rows and elements are told apart by position.

**One rule.** If a rule reads a veto and gives a veto, it gives that of the first such read, with its message and origin. A veto that a rule gives otherwise has the rule's own place as origin.

| Construct | Origin |
|---|---|
| A `veto` expression | itself |
| An operation that fails on its values | the expression that applies it |
| An operation on a vetoed operand | that of the first vetoed operand |
| `and`, `or` and their list forms, when they end in a veto | that of the first vetoed operand in order |
| `choose` or a search with a vetoed condition or body | that of the read |
| A name, a projection, an element, an implicit value | that of the read |
| A supplied value of the wrong shape, or one that cannot be sized or ordered | the place of its `given` |
| A value that a constraint refuses | the place of its `given` |
| A constraint that vetoes | that of its condition |

An operation itself knows no place: it gives a value or a message, and the rule that applies it adds the place. In the Rust a veto cannot be built without one.

**What is proven**, of every veto:

- **Passed on:** if its rule reads a veto, the outcome is that of the first vetoed read.
- **Raised:** otherwise the origin is the place itself, and that place can raise the message.
- **Found:** so the origin is among what was read, has that veto, and reads none.
- Two runs of one request agree on origins. With more data a veto stays a veto, and its message and origin may be others.

**Checks.** An auditor who gets only these statements looks for a wrong origin that satisfies them. Tests assert the exact place: two operands of one message of which only the second vetoes; both vetoing; `and` with two vetoed operands, and with a false operand after a veto; a vetoed condition of `choose`; a veto in the second row of a list; a refused fallback and a constraint that divides by zero; a division by zero passed through two expressions and a projection into another instance; the same origin in every kind of run.

## 3. Behavior that stays

The decisions on behavior made so far hold, except those of section 2.5. Among them: an invalid value never takes a fallback; times compare as instants; list lengths are evidence, not types; explanations are given when asked; every measure has a unit with a constant size; a size that is not positive vetoes; durations and calendar periods never mix; the only recursion is over request rows.

## 4. Guarantees

Answering, acceptance, termination, complete type soundness, provenance of vetoes and of open keys, stability, determinism, explanations, units that never mix, exact arithmetic and precision, list keys. New: nothing turns a veto into a value. Each is stated at least as strongly as now, but for section 2.5.

## 5. Steps

You approve each step before the next starts.

| Step | Result | You decide |
|---|---|---|
| 1 | This plan | the design |
| 2 | One short Lean file: values, types, terms, tables, `given`, each construct justified | which constructs exist |
| 3 | The evaluation and typing rules, with Lemma examples, a bill of materials and a rate card | the behavior |
| 4 | The guarantee statements | that they say what you mean |
| 5 | The proofs, and an audit that tries to refute the statements | only what proves false |
| 6 | The Rust and its proofs, then the gate | |
| 7 | `CORE.md` is removed | |

The current Lean model stays in git as it is. Arithmetic, dates and approximate functions are reused where they do not depend on what changes.

Not part of this plan: the front end and performance.
