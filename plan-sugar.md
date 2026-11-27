# Plan: lowering the surface to the new representation

Status: for your approval, with the decisions of section 5. `core/SUGAR.md` is unchanged. It describes the lowering to the earlier design.

The design of the representation is in `plan-expressions.md`.

## 1. Requirements

1. Every construct of the surface lowers to the representation, or is named as a front-end error with what to write instead.
2. Every shorthand has one stated rule. Where more than one meaning is possible, planning fails and asks for the full name.
3. The front end writes only full names. The representation resolves nothing.
4. All cases of Lemma 0.11.4 are supported, but for the forms you have dropped.
5. Each rule is written so that the front end can be proven to follow it.

## 2. What changes, by section of `SUGAR.md`

| Section | Now | New lowering |
|---|---|---|
| 1 Programs | definitions and versions | unchanged |
| 2 Data | a parameter | a member `given`, or `given else e`. Constraints belong to `given` and veto |
| 2 Units | measure families, unit sets, owners | each unit is a row of the measure's table, sized by a constant or by an expression of the declaring instance |
| 2 Compound units | compound units of a family | a derived measure with its factors. A named unit with a coefficient is an added row |
| 2 Extending a type | a unit set that adds to the parent's | the parent's rows and the added ones, for the same measure |
| 2 Options | a check that uses `is_veto` | a check that one option is equal. It holds when one matches, and vetoes when none does and one of them vetoes |
| 3 Lists | lists, and indices for keys | tables. `-> key` gives the keys, and request rows that overlap are a veto |
| 4 `uses` | arguments, with literal arguments for owned types | an application supplies `given`, with any expression. A supplied member takes no request value |
| 5 Rules | a result | a member without `given` |
| 6.1 Literals | a literal that names owners | a number times the size of a named unit, found by the one rule of section 5. A ratio unit is a row like any other |
| 6.2 Arithmetic | owner descriptors, and a family for every result | plain operations on amounts, and dimensions combine. A result that is returned, bound or listed has a measure with named units, as today |
| 6.3 Conversions | rules by owner | `x as u` keeps the amount. `x as u as number` divides by the size of the named unit. `0.25 as percent` stays `25%` |
| 6.4 Dates and ranges | spans into a family | spans are durations or calendar periods; a unit is named where a number is asked |
| 6.5 `is veto` | `is_veto` | a front-end error that says to state the condition instead |
| 7 Versions | one family for each lineage | a lineage is one measure; its tables share a unit of one name and factor. A version without a named unit vetoes a value supplied in it |
| 9 Requests | invalid values wait | the wrong shape or a refused value is a veto; open keys are only asked for. A supplied unit is bare only where it has one possible size (decision 2) |
| 9 Responses | units of the declared type, by owner | the named units that are available, each with its full name; a veto with its origin; open keys without reasons |
| 11 Gaps | two gaps about owned values | both go away: a value carries no owner |

## 3. What goes away

Unit sets, owners and origins, descriptors, literal arguments, the families chosen for results, and the rule that an argument for an owned type must be a literal.

## 4. What the lowering needs from the representation

These go into step 2 of `plan-expressions.md`.

| Need | For |
|---|---|
| An application can supply a `given`, which then takes no request value | `-> with` |
| Constraints apply to a value that is supplied, bound or a fallback | data and `-> with` |
| Keyed tables with rows from data, with range keys | `-> key`, rate cards |
| Recursion over request rows | lists of a spec inside itself |
| A named row of the table of a given instance | every unit |
| Implicit values bound for a scope | `now`, `effective`, versions, bindings that hold for rows |
| A ratio distinct from a number | ratios |
| A veto with its origin, and no probe | vetoes |

## 5. Decisions

| # | Decided |
|---|---|
| 1 | Converting a value to a bare unit, as in `a.price as usd`, uses the unit of the instance the value comes from. A value from several instances needs the full name |
| 2 | A bare unit written with a number works only where it has one possible size. Where sizes can differ, planning fails and asks for the full name, such as `shop.usd` or `lines.money.gbp`. This holds in a `-> with`, in a list and in a request alike |
| 3 | A response uses the named units that are available. There are no base units. The syntax guarantees that there are named units |
| 4 | `-> derived money/period` is not syntax of Lemma. A compound unit is written as today, as in `-> unit eur_per_hour: eur/hour` |
| 5 | The full name of a unit is import, measure and unit, as in `shop.money.usd`. `shop.usd` also works where `shop` has only one measure with a `usd` |

### The rule of decision 2

| Unit | Sizes in play | Bare unit |
|---|---|---|
| A unit of a fixed size, such as `eur: 1` | one, in every row | works |
| A size from data, from one source | one | works |
| A size from data that each row or import can have of its own | possibly many | full name |
| A fixed size that differs between two versions that are both in play | two | full name |

```lemma
data lines: line list
  -> with rate: 1.25, amount: 100 lines.money.gbp

rule at_least:
  lines -> where amount >= 100 lines.money.gbp
```

- Planning decides from the specs alone. Sizes from data that happen to be equal at evaluation still need the full name.
- A value set by `uses line -> with` is set in every row of a list of that name, so such a size has one source.
- A written row names its own unit as `lines.money.gbp`. The current `SUGAR.md` admits that form only inside a list operation, so a written row has to be added.
- The lowering decides all of this, and the request layer does so for supplied values. The representation only sees full names. It checks that the unit exists and that dimensions agree, and it converts with the unit named. That a bare unit got the right full name is part of the later proof of the front end.

### What follows

- A response shows a veto with its message and its origin in the caller's names: the instance path, the row or element, and the data or rule whose expression raised it. An origin inside something the front end made is named by the surface construct it came from.
- A spec of Lemma 0.11.4 with a bare unit whose sizes can differ gets a planning error. Where the unit has one possible size, its number is as before.
- As today, a result that is returned, bound or listed has a measure with named units; one of a dimension without them is a planning error (3).
- The front end takes the factors of a derived measure from the factors of its compound units, and writes each compound unit as a named row (4).

## 6. Steps

| Step | Result | You decide |
|---|---|---|
| 1 | This plan | the surface behavior |
| 2 | Section 4 is taken into the representation | with step 2 of `plan-expressions.md` |
| 3 | `SUGAR.md` is rewritten, after the representation's rules are approved | you read it |
| 4 | Each construct of `cli/documentation` is checked against it, and an audit looks for constructs without a rule | what the audit finds |

The proof of the front end follows later, in work of its own.
