# RFC: Violations in the Lemma IR

The [Lean definitions](lean/Specification/Ir/Query.lean) and [proved contract](VERIFIED.md) govern the IR. The core implements violations, the partial-request query and `must`. Section 5 records the original static analysis proposal. The public operations are `query` and `must`. A standalone static `may` operation remains outside the contract.

## 1. Summary

The IR gets one outcome without a value, `violation(S)`. It replaces `veto` and `open`. `S` lists unmet requirements and what each is about. The data an answer may need and must have can be derived from the program and narrowed by a partial request.

## 2. Motivation

| Earlier design | Adopted design |
|---|---|
| A veto names the first fault read | A violation lists every source read |
| The origin is a place in the IR | The subject is a member of an instance |
| A program message is a fixed label | A goal holds its arguments as values |
| With more data a veto may change its message | A violation whose sources are all final keeps them |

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
| `keysDistinct(k)` | the key `k` of a row conflicts with the key of another row |
| `stated(g, v̄)` | the program raises goal `g` |

**`violate(g, ē, T)`** replaces `veto(m, T)`. It has type `T`. Its arguments are booleans, numbers, texts, amounts or ranges. It reads them as a strict operator does, and then gives `stated(g, v̄)`.

```
age#checked : number about age =
    choose(age; not(ge(age, 18)) ⇒ violate(minimum, [18], number))
```

## 4. Combining sources

A source is **final** when its requirement is not `present`. Finality is a property of a source: one violation can hold final and `present` sources.

There is one rule: a violation lists every source it read, in the order of first read, without duplicates. No kind of source is dropped.

- A strict operator and `violate` read every operand they can. When an operand has no value, the result is the violation of all sources read.
- In `and`, `or`, `any` and `all`, an operand that decides the result still gives the value. Otherwise, when an operand has no value, the result is the violation of all sources read. If `adult` is violated and `lives_here` is missing, `and(adult, lives_here)` reports both. Supplying `lives_here = false` gives `false`.
- A read that needs an earlier value, such as an element of a list, waits for that value.
- A supplied range or list reads all its parts.
- `unique` and `index` report each offending range, and `index` each key that conflicts with the key of another row, in the order of the rows.
- `choose` and `find` pass on the sources of an unmet condition.
- A fold stops at its first failing step.

## 5. Static may and must

This table motivates the analysis. Only the `Must` relation has a dedicated operation for the accepting world. A query on an empty request still uses the widening world. Its fallback choices matter. Overriding a fallback can expose a branch hidden from that query. See [the proved empty-request guarantees and counterexample](VERIFIED.md#querying-with-an-empty-request).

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

`query` on a place of the total answer under σ returns two key graphs. In this RFC, `may(answer, σ)` denotes that query. The graphs represent key sets by paths, including patterns for unknown rows.

1. A value, or a violation without a `present` source, needs nothing.
2. A `present` violation is followed into what can still matter:

| Expression | Followed into |
|---|---|
| `given` | its key, argument, fallback or unit sizes |
| strict operator, `and`, `or` | every operand |
| `choose` | in reading order: skip false conditions; at one with a `present` source take it and its body and go on; stop after a true one or one without a `present` source |
| list operator | the list, and the body for each known element |

A list or instance is followed through whatever reads its elements or members. An unknown row count yields its key and the row pattern.

| Supplied | `needed` of `may(fee, σ)` |
|---|---|
| nothing | `is_member`, `weight`, `rate`, `flat_fee` |
| `rate = 2` | `is_member`, `weight`, `flat_fee` |
| `is_member = false` | `weight`, `rate` |
| `is_member = true` | `flat_fee` |

The result is two sets: `needed`, the keys without a value (no fallback, not supplied), and `known`, the keys with a value (supplied, or by a fallback) that the answer reads or may still read. The result is an upper bound, since correlated unknown conditions are not related.

## 7. Theorems

**Definition, replacing "more data":** `σ'` **extends** `σ` when it keeps all of `σ` and adds only keys of members without a fallback. This lets a caller supply a `may` key that the answer has not yet read.

**Definition:** the **reach** of σ is the keys that the answer reads, and the keys that a place it reads with a `present` source may still read (§6).

| Theorem | Statement |
|---|---|
| Soundness | a violation has every type |
| Provenance | each source is raised where its requirement fails on the values read, or passed on unchanged; `present` names an unsupplied `given` without fallback |
| Stability | under extension, a shared place with a value or a violation whose sources are all final keeps exactly its outcome |
| Finality | a final source read is a source of the result, unless an operand of `and`, `or`, `any` or `all` decides it |
| Determinism | the same sources in the same order |
| Covering | every `present` source under an extension names a key of the earlier `needed` set |
| Shrinking | under extension `needed` gains nothing, and `needed ∪ known` gains only keys of the reach of σ that had no value and that the extension supplies; rows becoming concrete are no gain |
| Irrelevance | a request that agrees with σ on `needed ∪ known` gives the same outcome |
| Done | `needed` is empty exactly when the answer has no `present` source |
| Unavoidable | no accepted request of the same program, precision and annotations that leaves a `must` key unsupplied gives a value at that place |

The proofs cover places of `total`, including branches that ordinary evaluation does not reach. See [the theorem index](lean/Proofs/Theorems.lean) and [exact stability](lean/Proofs/StabilityTotal.lean).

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
- Dropping `present` sources beside final ones, or final ones beside `present` ones: a key whose supply changes the answer would not be named by it.
- `otherwise` catching final violations: it keeps stability but gives up finality.

## 9. Changes to the IR

- `Outcome` has two constructors, and `Cause` becomes the requirement.
- `Expr.veto` becomes `Expr.violate`.
- Members declare `about`.
- Paths and subjects carry binder positions.
- Strict operators no longer stop at the first veto.
- Commitment 7 becomes "a final source is final".
- `query` and `must` are functions of the [specification](lean/Specification/Ir/Answering.lean).

## 10. Decisions

1. The payloads of each requirement are fixed in [Requirement](lean/Specification/Ir/Values.lean).
2. How does the query report optional keys? Decided 2026-12-03 and 2026-12-04: `may(answer, σ)` returns two sets. `needed` holds the keys without a fallback that nothing supplies; `known` holds the keys that have a value, supplied or by a fallback. Each holds the keys that the answer reads or that a `present` branch may still read. A request that agrees with σ on `needed ∪ known` gives the same outcome (Irrelevance). Under extension `needed` gains nothing, and `needed ∪ known` gains only keys of the reach of σ that had no value and that the extension supplies; rows becoming concrete are no gain (§7).
3. Identical sources appear once, in first-read order. A different subject or a different goal distinguishes sources.
