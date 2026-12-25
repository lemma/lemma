# Plan: `query` and `must` in the core

Status: approved on 25 December 2026, in progress. Based on `b53f97b3`.

## Goal

Each name is a promise, in Rust and in Lean, and the theorem behind it is about exactly the set that the code
returns. Decided by the user: `query` stays as the API of the core, and the three sets are `required`, `open` and
`known`.

| Name | Now | Promise for one rule and the data of one evaluation | Theorem |
|---|---|---|---|
| `required` | `must` | Without any one of these there is never a value, whatever else is supplied. | `Answering.mandatory_unavoidable` |
| `open` | `needed` | Has no value and can give the rule a value. Other data without a value cannot. | `Answering.dependency_bounds`, `Answering.graph_permanent_failure` |
| `known` | `known` | Has a value, supplied or by default, and the rule can use it. Changing data outside `open` and `known` doesn't change the value or its absence. | `Answering.graph_irrelevance` |

`open` and `known` are about the rule, not about the request: data that has a value but that the rule cannot use
with the data of this evaluation is not in `known`. The documentation of both names says so.

`open` can hold data that cannot give a value, as in `1 / i` with `i = 0` (`Answering.supplied_zero_query`). The
proven promise is the second sentence: nothing outside the set can.

These promises are proven. What is left: in Lean the names `Needed` and `Must` are on other sets than the ones
that the code returns, and `needed` is not yet connected to the violations.

## Scope

In scope: `engine/src/core`, `engine/verification` and the lines outside them that use a renamed item. The
implementation of the core doesn't change, and `query` still returns a pair. No existing theorem says less than
before. No new axiom and no `sorry`.

`AGENTS.md` forbids bringing back `open` in the core. That is the former outcome. The line gets the addition that
`open` as a set of data is allowed.

## Step 1. Rename

### Rust

| Now | New |
|---|---|
| `must`, `try_must`, `must_on` | `required`, `try_required`, `required_on` |
| `MustKeys`, `Musts`, `MustBuffer`, `try_must_step`, `try_must_round` | `RequiredKeys`, `Requireds`, `RequiredBuffer`, `try_required_step`, `try_required_round` |
| `needed_graph`, `try_needed_graph`, `try_needed_keys`, `needed_at` | `open_graph`, `try_open_graph`, `try_open_keys`, `open_at` |

`query`, `try_query`, the module `eval::query` and every name with `known` stay. So does `needed` in `world.rs`, the places that a step still has to read.

### Lean

| Set | Now | New |
|---|---|---|
| What `query` returns first | `GuardedDemand c A π Set.univ` | `Open c A π`, defined as exactly that |
| What `query` returns second | `Known` | `Known` |
| What `must` returns | `RequiredKey` | `Required` |
| The part of it that follows from the form of the expression | `Must` | `RequiredByForm` |
| Every missing source, also one that cannot enable a value | `SourceDemand`, with `Needed` as a second name | `SourceDemand` only |
| The semantic bounds | `SemanticNeeded`, `SemanticMust` | `SemanticOpen`, `SemanticRequired` |

Names built from `Must`, such as `MustKeys`, `MustRefines`, `mustCorrect` and `mustCost`, follow with `Required`.
Names built from `Query` stay.

The new set is `Lemma.Ir.Open`. `Lemma.Link.WorldEnsure.Open` in `Proofs/Query/WorldStep.lean` is another definition
and stays, as `Lemma.Link.WorldEnsure.Known` stays next to `Lemma.Ir.Known` today. Where a file opens both namespaces
and Lean can't tell them apart, the use gets its full name.
`open` in lower case is a keyword of Lean and can't be a name there.

### Order

1. Write the full list of old and new names, and check that no new name is taken.
2. Rename the Rust and its callers in `engine/src`, `engine/tests`, `engine/benches` and `xtask`, and compile.
3. Extract once, and apply the names in the Lean, in `xtask/src/verified.rs` and in `VERIFIED.md`.

Done when the Lean build and the Rust tests pass with the same expected values, and `Proofs/Axioms.lean` reports on
every theorem that it reports on now, under its new name.

## Step 2. Connect `open` to the violations

New theorem, for every entry `e` of a total answer:

```
(∃ k, Open c A e.place k) →
  ∃ s ∈ e.outcome.sources, s.requirement = .present ∧ ∃ k, s.keyOf = some k ∧ Open c A e.place k
```

In words: as long as anything is `open`, a violation of this result names data that is `open`.

Already proven: something `open` means that the outcome has a `present` source (`GuardedDemand.done`), and
the key of each `present` source is in `SourceDemand` (`SourceCoverage`).

To prove: at least one of those sources also meets the conditions that `Open` adds to `SourceDemand`.

1. The place can have a value. This doesn't depend on the key, so it follows from the premise.
2. For a choice with a single condition, a part that can have a value and can be read now leads to the key.
3. No repeated condition excludes the key (`LabelPass`). This is where the statement could be false: a
   violation may name an input that is excluded under both values of a repeated condition, while another
   input is still `open`.

Result: the statement is false. Decided on 25 December 2026: no theorem, also not a corrected one. With `t = true` supplied, `p`, `q` and `k` missing, and

```
s(c)  = (if c then violate else k) + (if c then k else violate)
total = (if t then s(p) else 5) + (if t then s(q) else 5)
```

the violation of `total` names `p` and `q`, and `open` is only `k` (run on the Rust). No data gives `total` a value:
`p` excludes itself in the left part, `q` in the right part, and `k` stays because each condition is checked on its
own.

Order: write the statement with `sorry`, look for a counterexample to 3 by hand, then prove 2, 3 and the
version for the result of the Rust function next to `Answering.graph_done`, and add it to `Proofs/Axioms.lean`.

If the statement is false, the counterexample goes to the user and the statement is taken out again. The Rust
is not changed to make it true.

## Step 3. `VERIFIED.md`

- The order of the edges and ends of the `query` graphs has no meaning: each graph is a set of keys. This
  closes the last open finding of the theorem review.
- `queryCorrect` and `requiredCorrect` are proven. The table still says "integrated checks pending".
- Add the theorem of step 2 and update the counts.

## Step 4. Final check

One full `cargo precommit`. Commit only with the permission of the user.

## After this plan: the periphery

Only when the core is finished do the public Rust API, Show, the JSON, the CLI, MCP, JavaScript, Elixir and the
documentation follow, with the same names: `required`, `open` and `known`. That is a separate plan. Until then
`Outcome::needed`, `missing_data` and the other public names stay as they are, and outside the core only the calls
to renamed items change.
