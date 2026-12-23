# Restore `is veto` and `is not veto` in Lemma

21 December 2026 · `lemma-core` · Design and implementation plan

For the stability counterexample, alternatives considered and implications for `query` and `must`, see [Core Work Beyond Lowering](t3-thread://v2/8ad182f9-45a8-4dec-9acd-1f138a066d31/7ba9a126-7505-4a8c-8bcf-51199bcee630) (T3 thread ID `7ba9a126-7505-4a8c-8bcf-51199bcee630`).

This plan covers the 17 violation-inspection cases from the 0.11.5 engine fixtures. Keep the current planning rejection until verified Core admits the operation. The sections below describe obligations within the [Core roadmap](PLAN.md).
Start with the mathematical specification and audit, integrate evaluator work
in phase 2 and dependency analysis and lowering in phase 3. Defer the CLI
and its response format.

## 1. Design decision

A violation is an outcome without a value. It carries a non-empty, ordered collection of sources. A source is final when its requirement differs from `present`. For these comparisons, an **established veto** is a violation whose sources are **all final**.

| Operand | `is veto` | `is not veto` |
|---|---|---|
| Value | `false` | `true` |
| Missing sources only | Original violation | Original violation |
| Final sources only | `true` | `false` |
| Mixed missing and final sources | Original violation | Original violation |

Every final requirement qualifies, including explicit vetoes, arithmetic violations, failed lookups and constraint violations. Recovery is explicit. Ordinary expressions retain their existing propagation rules.

```lemma
rule shipping_price: primary.price
  unless primary.price is veto then secondary.price
```

A primary price wins when available. Any missing source in its violation leaves the decision unresolved. An established primary veto selects the secondary price. If both providers establish vetoes, the result carries the secondary violation and the explanation retains the primary veto.

The comparison applies equally to local expressions, imported specifications and registry dependencies. It requires no cooperation from the provider.

## 2. Scope and ownership

| Component | Responsibility |
|---|---|
| Lean specification and proofs | Define the operation, prove its guarantees and audit affected theorems |
| Rust Core | Implement the operation and prove correspondence |
| Compiler | Restore lowering, typing and diagnostics |
| Runtime | Preserve evaluation, dependency analysis, explanations and artifact behaviour |
| SDKs | Verify public behaviour and compatibility |
| Documentation | Explain the semantics and migration from 0.11.5 |

The design requires no changes to registry resolution, `uses`, temporal selection or the public evaluation API.

## 3. Phase 1. Formal specification

- [x] Define [`Outcome.inspectVeto`](engine/verification/lean/Specification/Ir/Rules.lean) using source finality and [`InspectsVeto`](engine/verification/lean/Specification/Ir/Steps.lean) for its single operand read.
- [x] Prove [Boolean typing and determinism](engine/verification/lean/Proofs/Veto.lean) for every operand outcome. An unresolved violation has every type.
- [x] Prove [negation](engine/verification/lean/Proofs/QueryVeto.lean) flips just the Boolean and preserves a duplicate-free ordered violation.
- [x] Add the expression to the Core grammar, connect its step to the evaluator and prove its admission and execution rules.
- [ ] Lower `is not veto` through existing Boolean negation of the same operation. Negation propagates violations unchanged.

For an outcome `o`, define the comparison by cases.

```text
V(value(v))      = value(false)
V(violation(S))  = value(true)    if every source in S is final
V(violation(S))  = violation(S)   otherwise
IsNotVeto(o)     = negate(V(o))
```

Check the outcome variant first. A value has no sources and therefore satisfies a universal test over its sources vacuously.

**Acceptance.** The operation depends only on the current outcome. It neither searches possible completions nor consults an analyser to decide which violations to catch. Even when a strict calculation can never succeed, a mixed violation remains unresolved.

- [x] Inspect the outer outcome only in the [memo step](engine/verification/lean/Proofs/ExecutionVetoStep.lean). A list or instance that is already a value
  gives false even when evaluating an element or member would fail. The
  step observes exactly the operand in its own frame.
- [x] [Verify which entries are reached](engine/verification/lean/Proofs/VetoTrace.lean)
  in complete evaluations and explanations. Members, sibling rows and
  unselected alternatives are absent unless a requested place reaches them
  through another read path.
- [ ] Keep the distinction between an invalid constant and a valid expression
  that fails at execution. A constant division by zero remains a planning
  error. A supplied zero divisor can establish a veto.

## 4. Phase 2. Mathematical guarantees

### Stability

- [x] Extend the [stability proof](engine/verification/lean/Proofs/Stability.lean) and [total evaluation proof](engine/verification/lean/Proofs/StabilityTotal.lean). Preserve theorem 7 unchanged for swept and total evaluation.
- [x] Prove that the operation preserves the [existing stability relation](engine/verification/lean/Proofs/QueryVeto.lean) for swept and total entries. An extension retains supplied inputs and only adds keys without fallbacks. An existing value stays equal, an entirely final violation stays exactly equal, and a pending probe has established no Boolean value.
- [x] Prove nested inspection, conditional selection and [recovery](engine/verification/lean/Proofs/VetoRecovery.lean) given the memoised inspection. Include the absorbing cases for all four Boolean junctions.
- [x] Locate the operand and guard in [each evaluation and explanation](engine/verification/lean/Proofs/VetoRecovery.lean) with `IsAnswer.inspection` and `IsAnswer.recovery`.

### Final violation propagation

- [x] Revise [theorem 10, FinalIsFinal](engine/verification/lean/Specification/Ir/Theorems.lean) and its [proof](engine/verification/lean/Proofs/FinalIsFinal.lean). Preserve the existing absorbing cases for `and`, `or`, `any` and `all`. Add only the case where the explicit probe reads an entirely final violation and returns true.
- [x] Prove the [local source rule](engine/verification/lean/Proofs/Veto.lean). A comparison either preserves the operand with all its sources or consumes an all-final violation and gives true.
- [x] Prove that no other expression gains permission to consume a final source. A mixed violation retains every source in its original order.
- [x] Prove that [programs without inspection](engine/verification/lean/Proofs/VetoConservative.lean)
  cannot reach the new step or incur its storage obligation. All their read
  sources still propagate unless the existing Boolean junctions absorb them.

### Remaining guarantees

- [x] Audit determinism, type soundness, existence of answers, explanation faithfulness, provenance, source order and deduplication.
- [ ] Prove termination, allocation refusal behaviour, work and storage bounds and correctness on 32-bit and 64-bit machines.

## 5. Phase 3. Integrate `query` and `must`

### Query

```lemma
data quantity: number

rule price: veto "Product discontinued"
rule total: quantity * price
rule unavailable: total is veto
```

| Rule with quantity missing | Required semantic inputs for a value |
|---|---|
| `price` | None |
| `total` | None |
| `unavailable` | `quantity` |

Quantity cannot enable a successful total. Supplying it can establish a Boolean answer to the comparison. The probe therefore cannot simply inherit the operand's query.

- [x] Prove the exact condition for each Boolean and for an unresolved inspection.
- [x] Prove the [semantic query and must rules](engine/verification/lean/Proofs/VetoDemand.lean).
  Inspection needs the union of keys that can enable a value and keys that
  can establish an all-final failure. Each key needs a missing source and a
  completion for which it is indispensable. Inspection requires the intersection
  of the mandatory inputs for these two outcomes. Neither absence of a possible
  value nor an empty Needed set establishes a veto.
- [x] Prove the local simulation and [search witness rules](engine/verification/lean/Proofs/VetoWitnesses.lean).
  A missing source in a representative does not establish that the original
  outcome has one. Preserve both possible Boolean results when the evidence
  permits both. Reuse the existing representation when its proof suffices.

- [ ] Verify the table through the public query result. Distinguish values, all-final violations and violations containing missing sources in the analysis.
- [ ] Reuse [source demand and semantic relevance](engine/verification/lean/Specification/Ir/Query.lean). Preserve the distinction between explanation inputs and inputs that can enable a value.
- [ ] Cover reachable and unreachable branches, repeated conditions, shared references, imported instances, temporal versions, lists and recursive rows.

### Must

- [ ] Extend `CanValueFor` and `MustFor`. An operand that cannot produce a value may still establish a veto. The probe is not strict in its operand's value.
- [ ] Verify unavoidable inputs and alternatives in recovered branches. When the primary always establishes a veto and the secondary reads an open `alternative_price`, the recovered price requires `alternative_price`.
- [ ] Preserve the distinction between global necessity across successful requests and request-specific relevance. Check vacuous necessity for operands with no successful input separately from the probe.

### Proof obligations

- [ ] Re-establish Covering, SourceCoverage, Shrinking, Irrelevance, ExplanationIrrelevance, Done, Unavoidable and SourcesComplete.
- [ ] Audit empty-request guarantees and structural completeness. State precisely which probe expressions the proved fragment covers.
- [ ] Preserve polynomial complexity objectives. Avoid exhaustive assignment enumeration.
- [x] Preserve both strict-failure regressions in [missing_data_exact.rs](engine/tests/missing_data_exact.rs). Ordinary expressions must continue to exclude explanation-only inputs under the corrected query semantics.

## 6. Phase 4. Rust Core implementation

- [x] Share [the source scan](engine/src/core/eval/outcomes.rs) with the query record classifier. [Bound the extracted loop](engine/verification/lean/Proofs/Steps/Veto.lean) by one visit per source.
- [x] Implement [the checked memo step](engine/src/core/eval/steps.rs). Prove suspension, the retained operand read, shared violation identity, Boolean interning and the first refused allocation.
- [x] Dispatch the step for the new node in evaluation, explanation and abstract search.
- [x] Integrate typing, expression traversal, planning, admission and artifact validation.
  Check the encoded operation in [a runtime-only plan](engine/src/runtime/tests.rs)
  with separate missing, final and successful outcomes.
- [ ] Implement verified dependency analysis and explanation recording. Extend resource accounting and prove Rust correspondence with Lean.

Target constant additional work for a value or single source and at most linear work in the number of sources for a violation. Check whether shared storage already provides the classification before adding metadata. Never evaluate speculative completions.

## 7. Phase 5. Restore language support

- [ ] Replace the [lowering rejection](engine/src/compiler/lower.rs#L2611) with the verified operation. Keep existing precedence and Boolean typing.
- [ ] Recover the historical operand forms below. Verify parsing, formatting round trips, diagnostics and editor support.
- [ ] Check compound expressions, imported rules, nested probes and type inference for standalone veto rules. Preserve planning errors where the operand itself is invalid.

```lemma
price is veto
price is not veto
veto is price
not veto is price
(price * quantity) is veto
```

## 8. Phase 6. Explanations and provenance

The shipping example should expose the reason the secondary provider was selected. This illustrates the required information, independent of rendering.

```text
shipping_price                           €18.50
├── primary.price is veto                   true
│   └── primary.price                  violation
│       └── Destination unsupported
└── secondary.price                      €18.50
```

- [x] Prove [explanation replay](engine/verification/lean/Proofs/ExecutionVetoStep.lean) for the memo step on a larger heap and memo. It returns the original result id and records one read without interning a cell.
- [ ] Preserve the provider's original outcome, violation subjects and requirements, specification identity, effective version and source locations.
- [ ] Retain recovered violations in the existing explanation graph. A recovered value has no active violation sources.
- [ ] Preserve all ordered sources when recovery is unresolved. Verify nested recovery and replacement veto messages without a separate evaluator.

## 9. Phase 7. Regression and acceptance tests

Recover deleted tests and tests rewritten to assert rejection from [0.11.5](https://github.com/lemma/lemma/tree/cca55a762b8ac306bb52c7517d8a32ef8237c2f7). Keep historical expectations except where the new treatment of missing information deliberately changes them.

### Fundamental semantics

| Operand | Expected `is veto` |
|---|---|
| Number, Boolean false, empty text, empty list or valid instance | `false` |
| Explicit veto, division by zero or failed lookup | `true` |
| Empty-list operation that violates or arithmetic precision violation | `true` |
| Multiple final sources | `true` |
| One or more missing inputs | Original violation |
| Mixed missing and final sources | Original violation |

- [ ] Verify both polarities for every row. Invert Boolean answers only. Compare full ordered sources for propagated violations.

### Stability counterexamples

```lemma
data approved: boolean
rule prohibited: veto "Prohibited"
rule decision: approved and prohibited
rule unavailable: decision is veto
```

| Approved | Decision | Unavailable |
|---|---|---|
| Missing | Missing approval and final prohibition | Original violation |
| True | Final prohibition | `true` |
| False | `false` | `false` |

- [x] Keep the [Core regression](engine/src/core/eval/outcomes.rs) for missing approval and both absorbing Booleans. Catching any final source would return true before approval was supplied and false afterwards.
- [ ] Exercise the complete expressions through the compiler and evaluator, including `or`, `any` and `all`.
- [ ] Test the strict multiplication in phase 3. With quantity missing, retain both sources. Supplying quantity establishes true for the probe.

### Composition and boundaries

- [x] Check [provider selection and explanation replay](engine/src/core/eval/steps.rs) at the step boundary. An unresolved comparison ignores even a cached secondary. A secondary veto replaces the primary cause in the result and leaves the primary cause available in the memo.
- [ ] Cover probes of successful and unresolved probes, recovery followed by another violation, several providers, repeated reads and shared dependencies.
- [ ] Exercise local, cross-repository and registry-qualified imports, named global wrappers, pinned, unpinned and data-driven temporal selection, imported lists, recursive rows and provider-specific dynamic units. Verify identical semantics across origins.
- [ ] Confirm that invalid specifications, missing repositories, incompatible temporal interfaces, type errors, dependency cycles and invalid artifacts still fail before evaluation. Allocation refusal and internal invariant failures remain outside the operation.

## 10. Phase 8. Compatibility and release verification

- [ ] Compare restored behaviour with 0.11.5 and record every intentional difference.
- [ ] Verify direct compilation, serialized artifacts, runtime-only replay, native and WebAssembly execution and SDK behaviour. Defer CLI, HTTP and MCP checks.
- [ ] Update the language reference, learning material and migration guidance.
- [ ] Run the complete Lean build, axiom checks, kernel replay and repository precommit gate in the flake shell. Verify resource bounds and scaling.

### Intentional compatibility change

```lemma
rule taxable_income: income
  unless income is veto then 0
```

Missing income now leaves the result unresolved. Authors who intend a default income must declare a fallback. Document this change prominently, including mixed violations.

## 11. Exclusions

Exclude general exception handling, catching missing information, matching messages, selecting individual requirement categories, new outcome types, completion search, registry-specific recovery, optional dependency syntax, additional comparison synonyms, changes to ordinary propagation and selective evaluation.

## 12. Coordination and completion

Follow the [Core roadmap](PLAN.md) for implementation and verification order. Settle the semantics and theorem audit before finalising the dependency proofs. Restore compiler support once Core admits the operation.

| Existing work | Integration |
|---|---|
| P1/P2 planner safety | Preserve checked admission, traversal and diagnostic order for the unary operation |
| P5 evaluation and sharing | Prove the outcome rule first, then evaluate it using shared source storage |
| P3/P4 conditional dependencies | Integrate inspection into query, must and their proofs before enabling compiler lowering |
| Core list restoration | Verify recursive rows and multidimensional keys |
| P6 catalog reuse | Verify composition and temporal integration |
| P7 final resource bounds | Include the operation in final verification |

**Definition of done.** All historical comparison forms work under the revised semantics. Missing sources prevent premature recovery. Established values remain stable under valid extensions. Recovered violations remain explainable. Query and must satisfy their verified contracts. The revised propagation theorem accounts precisely for explicit inspection. Ordinary expressions retain their guarantees. Rust correspondence, determinism, bounded execution and supported-platform verification are complete.
