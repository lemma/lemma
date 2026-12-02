# RFC: Violations in the Lemma IR

Status: sections 1 to 4 and 9 are adopted, implemented and proven (`VERIFIED.md`). Sections 5 to 7 (the static `may` and `must`, the query with a partial request, and their theorems) are not adopted yet. Scope: the IR only.

## 1. Summary

The IR gets one outcome without a value, `violation(S)`. It replaces `veto` and `open`. `S` lists unmet requirements and what each is about. The data an answer may need and must have can be derived from the program and narrowed by a partial request.

## 2. Motivation

| Today | Proposed |
|---|---|
| A veto names the first fault read | A violation lists every final fault read |
| The origin is a place in the IR | The subject is a member of an instance |
| A program message is a fixed label | A goal holds its arguments as values |
| With more data a veto may change its message | A final set of sources only grows |

## 3. Outcomes and sources

```
out     ::= val(v) | violation(S)
S       non-empty sources, ordered by first read, no duplicates
source  ::= (subject, requirement)
subject ::= (instance path, member, (binder, position)*)
```

The place where a violation arose belongs to the explanation.

**Subject.** The pairs name the enclosing list elements. An instance made inside a list operator takes them into its path, so two failing elements stay distinct. A member is declared as `l : T about s = e`, where `s` is a member of the same definition. A member with a `given` is about itself. A checked member of `age` is about `age`.

**Requirements:**

| Requirement | Unmet when |
|---|---|
| `present` | nothing is supplied and there is no fallback |
| `shape(T)` | a supplied value has not the shape of `T` |
| `divisorNotZero` | a division by zero |
| `stepPositive(s)` | a rounding step is not positive |
| `insideDomain(op, v̄)` | an operand is outside a function's domain |
| `withinExactLimit(op)` | a result is beyond exact arithmetic |
| `precisionEnough(op, v̄)` | the working precision cannot decide the result |
| `scalePositive(u, q)` | a unit size is not positive |
| `listNotEmpty` | `product`, `first` or `last` of an empty list |
| `countWhole(n)` | a `top` count is not a whole number of at least zero |
| `match(v̄)` | `find` or `lookup` finds nothing |
| `keyContainsValue(r)` | a key range contains no value |
| `keysDistinct(k, k')` | two keys conflict |
| `stated(g, v̄)` | the program raises goal `g` |

**`violate(g, ē, T)`** replaces `veto(m, T)`. It has type `T`. Its arguments are booleans, numbers, texts, amounts or ranges. It reads them as a strict operator does, and then gives `stated(g, v̄)`.

```
age#checked : number about age =
    choose(age; not(ge(age, 18)) ⇒ violate(minimum, [18], number))
```

## 4. Combining sources

A source is **final** when its requirement is not `present`. Every `S` is either all final or all `present`.

| Rule | Used by | Result when no value follows |
|---|---|---|
| all needed | strict operators, `violate` | the final sources if any, otherwise all |
| any may settle | `and`, `or`, `any`, `all` | the `present` sources if any, otherwise all |

- A strict operator reads every operand it can. A read that needs an earlier value, such as an element of a list, waits for that value.
- A supplied range or list reads all its parts.
- `unique` and `index` report each offending range or pair of keys.
- `choose` and `find` pass on the sources of an unmet condition.
- A fold stops at its first failing step.

**Accepted behaviour:** in `and` and `or`, missing data hides a final fault beside it. If `adult` is violated and `lives_here` is missing, `and(adult, lives_here)` reports `lives_here`. The missing operand may still settle the result.

## 5. Static may and must

```
fee = choose(mul(weight, rate); is_member ⇒ flat_fee)
```

**May** is every key that can appear as a `present` source: here all four. **Must** is keys without which there is never a value: here `is_member`.

Instances and lists are values, so the analysis first determines which applications each may come from. Applications are static, so these are known. Recursive rows are described once, as a pattern such as `lines.*.price`.

| Expression | May | Must |
|---|---|---|
| `given`, unbound, no fallback | its key | its key |
| bound `given` | the argument's | the argument's |
| `given` with fallback | its key as optional, and the fallback's | nothing |
| strict operator | union | union |
| `and`, `or` | union | intersection of the operands |
| `choose` | union | first condition read, plus what every way onward must have |
| projection | the operand's and the member's | the operand's, plus what the member must have in every possible instance |
| list operator with a body | the list's and the body's | the list's |
| `violate` | its arguments' | every key, as it never gives a value |

A supplied amount may also need the sizes of any unit it can name. These are in may.

## 6. Querying with a partial request

`may(answer, σ)` returns what may still be needed.

1. A value or a final violation needs nothing.
2. A `present` violation is followed into what can still matter:

| Expression | Followed into |
|---|---|
| `given` | its key, argument, fallback or unit sizes |
| strict operator, `and`, `or` | every operand |
| `choose` | in reading order: skip false conditions; at a `present` one take it and its body and go on; stop after a true or final one |
| list operator | the list, and the body for each known element |

A list or instance is followed through whatever reads its elements or members. An unknown row count yields its key and the row pattern.

| Supplied | `may(fee, σ)` |
|---|---|
| nothing | `is_member`, `weight`, `rate`, `flat_fee` |
| `rate = 2` | `is_member`, `weight`, `flat_fee` |
| `is_member = false` | `weight`, `rate` |
| `is_member = true` | `flat_fee` |

A member with an unsupplied fallback counts as known. Overriding it is another question. The result is an upper bound, since correlated unknown conditions are not related.

## 7. Theorems

**Definition, replacing "more data":** `σ'` **extends** `σ` when it keeps all of `σ` and adds only keys of members without a fallback. This lets a caller supply a `may` key that the answer has not yet read.

| Theorem | Statement |
|---|---|
| Soundness | a violation has every type |
| Provenance | each source is raised where its requirement fails on the values read, or passed on unchanged; `present` names an unsupplied `given` without fallback |
| Stability | under extension a value stays; a final set remains contained in the new one |
| Finality | reading a final violation gives a final one, unless another operand of `and`, `or`, `any` or `all` decides it or is `present` |
| Determinism | the same sources in the same order |
| Covering | every `present` source under an extension is in the earlier `may` set |
| Shrinking | under extension `may` gains nothing, apart from rows becoming concrete |
| Done | `may` is empty exactly when the answer is a value or final |
| Unavoidable | no extension that leaves a `must` key unsupplied gives a value |

Covering needs stability for places in branches that evaluation does not reach.

## 8. Use cases

Gained: collecting every failed requirement, by `and` over checks that are true or violate.

| Not covered | Expressed instead by |
|---|---|
| telling "either" from "both" in `S` | the explanation |
| recovering from a violation | a boolean and `choose` |
| testing presence | a fallback or a boolean member |
| a value with warnings | a separate member |
| a total over valid rows only | `filter` on a boolean |

**Rejected:**

- `constraint_violation` as a name: not every requirement is a constraint.
- A `require` expression: `choose` with `violate` does it.
- Sets mixing final and `present` sources: the caller would be asked for data that cannot help.
- `otherwise` catching final violations: it keeps stability but gives up finality.

## 9. Changes to the IR

- `Outcome` has two constructors, and `Cause` becomes the requirement.
- `Expr.veto` becomes `Expr.violate`.
- Members declare `about`.
- Paths and subjects carry binder positions.
- Strict operators no longer stop at the first veto.
- Commitment 7 becomes "a final violation is final".
- `may` and `must` become functions of the specification.

## 10. Open questions

1. Are the values listed per requirement in section 3 the right ones? They are first proposed here.
2. How does the query report optional keys?
3. Two identical requirements in one member give one source. I propose accepting this, since distinct goals separate them.
