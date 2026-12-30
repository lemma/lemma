# Core proof integrity plan

Cover review findings 1–17. The [runtime plan](RUNTIME_INTEGRITY_PLAN.md) owns production paths 18–26, including the implementation of 8. This plan owns the mathematical guarantees those paths use. The two plans share one implementation and one set of proofs.

**Acceptance rule.** From a particular call, its inputs, initial state and host decisions, establish the specified answer or the first justified stop of that same execution. Preserve the existing 32-bit and 64-bit guarantees, including every sufficient condition for returning an answer. Keep distinct the mathematical existence of an answer, the guarantee that a run returns it, and the reason a run can stop.

The review demonstrated weak statements. It did not demonstrate that Rust invents allocation failures. Some findings are deliberate abstractions with existing proofs. Close each by proving the property, exposing a counterexample or identifying the existing theorem that already excludes it. Do not count a renamed predicate as a fix.

## Combined ranking from easiest to hardest

Rank estimates the effort to resolve and verify the whole group, assuming its prerequisites are available. Findings that share a fix have one rank. Original finding numbers stay unchanged.

| Rank | Findings | Work | Main reason |
|---:|---|---|---|
| 1 | 13–16 | [Decoder fallbacks](CORE_PROOF_PLAN.md#rank-1) | Existing correspondence proofs cover the four decoders. |
| 2 | 17 | [Zero work fallback](CORE_PROOF_PLAN.md#rank-2) | Use answer existence and check independence of the chosen witness. |
| 3 | 11 | [32-bit measure arithmetic](CORE_PROOF_PLAN.md#rank-3) | One conversion is the starting point. Check every use of its room premise. |
| 4 | 10 | [Encoding failure classification](CORE_PROOF_PLAN.md#rank-4) | Separate representability from index failure for each encoder. |
| 5 | 21–22 | [Ready list elements](RUNTIME_INTEGRITY_PLAN.md#rank-5) | One target rule governs three empty results. |
| 6 | 25–26 | [Public dependency paths](RUNTIME_INTEGRITY_PLAN.md#rank-6) | Reconcile aliases, inaccessible keys and symbolic rows. |
| 7 | 23 | [Deferred access panics](RUNTIME_INTEGRITY_PLAN.md#rank-7) | Carry stops through lazy access, indexing, retry and callers. |
| 8 | 24 | [Explanation projection](RUNTIME_INTEGRITY_PLAN.md#rank-8) | Preserve identities, causes and edges through several transformations. |
| 9 | 12 | [Supplied-zero query precision](CORE_PROOF_PLAN.md#rank-9) | Change viability while preserving the other dependency laws. |
| 10 | 8, 19–20 | [Unit paths and the separate memo](RUNTIME_INTEGRITY_PLAN.md#rank-10) | Preserve semantics and scaling across two request representations. |
| 11 | 7 | [Reported and physical capacity](CORE_PROOF_PLAN.md#rank-11) | Relate the shipped allocator to the formal storage model on both widths. |
| 12 | 6 | [Allocation grants](CORE_PROOF_PLAN.md#rank-12) | Check transitions between direct and checked operations across Core. |
| 13 | 5, 9 | [Index stops and work bounds](CORE_PROOF_PLAN.md#rank-13) | Identify the failing comparison across all operations while retaining completion bounds. |
| 14 | 3–4 | [Actual and phantom refusals](CORE_PROOF_PLAN.md#rank-14) | Identify the exact host call and the operation that required it. |
| 15 | 2 | [Admission histories](CORE_PROOF_PLAN.md#rank-15) | Carry one trace through planning, diagnostics and preparation. |
| 16 | 1 | [Query and required histories](CORE_PROOF_PLAN.md#rank-16) | Compose the trace across nested calls, retries, pruning and output. |
| 17 | 18 | [Deferred execution](RUNTIME_INTEGRITY_PLAN.md#rank-17) | Combine all state transitions, error paths and earlier guarantees in one session proof. |

Start the local proof checks first. Design the shared trace relation in rank 16 before implementing ranks 11–15. Prove it on a reserve and admission first. Finalize query histories after the dependency and unit changes. The runtime can establish its baseline and address the panic boundary in parallel.

## Establish the baseline and the counterexamples

- [ ] Trace the public statements in [Theorems](engine/verification/lean/Proofs/Theorems.lean) and [Runtime](engine/verification/lean/Proofs/Runtime.lean) through their checked and direct implementations. For each stop, record which arguments identify the actual call, which identify a possible host history, and which give only a sufficient bound. Check stronger companion results before changing a contract.
- [ ] Reproduce the review witnesses in Lean against the current definitions. Distinguish satisfying an abstract postcondition on a fabricated result from proving that extracted Rust returns that result. Preserve the negative examples for the original definitions and prove why each witness fails against the stronger contract.
- [ ] Keep [VERIFIED.md](engine/verification/VERIFIED.md) accurate as each claim changes. Follow the [project plan](PLAN.md) on specification first, Rust second, correspondence proofs third. Keep unfinished obligations visible and the axiom gate red until discharged.

## Rank 1

**Decoder fallbacks · Findings 13–16**

- [ ] Trace **13** `decodeReports`, **14** `decodeMemo`, **15** `decodeExplained` and **16** `decodeKeys` through [the existing decoding proofs](engine/verification/lean/Specification/Link/Answering.lean). Require a representation witness on every successful branch, including legitimate empty results. If a fallback remains reachable, make decoding failure explicit in the model and prove it impossible on valid returns. Preserve order and identity. These are Lean definitions, not four observed Rust data losses.

## Rank 2

**Zero work fallback · Finding 17**

- [ ] **17.** Trace `answerWork` through answer existence for eval, sweep and total. Prove the no-witness zero branch unreachable for each promised call. Check whether the bound depends on the choice of valid answer and prove independence or a bound uniform over witnesses. Keep existence independent of the completion proof.

## Rank 3

**32-bit measure arithmetic · Finding 11**

- [ ] **11.** Follow [dimension narrowing](engine/src/core/plan/measures.rs) into [bit_length](engine/src/core/math/naturals.rs). Establish actual reachability before calling it a runtime overflow. For conversion to a 64-bit magnitude, first investigate deciding fit from the normalized limb count without multiplying an arbitrary count by 32. Audit other consumers of the measure-room hypothesis. Discharge the extra 32-bit admission premise from checked facts or make the required checks explicit and prove correspondence. Preserve the language's program validity rules.

## Rank 4

**Encoding failure classification · Finding 10**

- [ ] **10.** Inspect the `none` branches of [encodePlan and encodeCtx](engine/verification/lean/Specification/Link/Functions.lean). Prove an encoding exists on the promised domain. Where it cannot exist, identify the specific representability or layout obstruction. Keep abstract input rejection distinct from an extracted Rust invocation returning an index stop.

## Rank 9

**Supplied-zero query precision · Finding 12**

- [ ] **12.** Preserve [supplied_zero_query](engine/verification/lean/Proofs/Veto/PublicProbes.lean) as evidence about today's analysis. It proves an extra key under the current contract. Specify a narrow improvement for unavoidable arithmetic failure under a fixed supplied zero. Prove stability under legal extensions, retain the guard when a viable route exists, and distinguish observing a failure via `is veto` from obtaining a value. Keep complete ordered causes. Establish coverage, shrinking, irrelevance, done, mandatory-input soundness, cost and Rust correspondence. No API filter. Keep the prior result scoped to the original analysis when proving the refined result.
- [ ] Exercise the two strict and indirect veto regressions in [missing_data_exact.rs](engine/tests/missing_data_exact.rs), both guard choices, an unanswered guard, a missing denominator, a supplied nonzero denominator and an overridable fallback. Replay through runtime-only artifacts. Preserve general soundness without claiming universal minimality.

## Rank 10, shared with the runtime plan

- [ ] **8.** Supply the equivalence obligations for [runtime findings 19–20](RUNTIME_INTEGRITY_PLAN.md). If rewriting is eliminated, verify the original request is used throughout. Otherwise prove the result correspondence on eligible requests before relying on the optimization.

## Rank 11

**Reported and physical capacity · Finding 7**

- [ ] **7.** Compare [Storage](engine/src/core/eval/storage.rs), [Allocation](engine/src/allocation.rs) and Lean's host predicates. The shipped adapter reports length as guaranteed room. Distinguish logical reservation, actual capacity and physical allocation. Prove the relation for spare capacity, amortized growth and exact retry. A failed speculative reserve followed by a successful exact reserve is success. A no-op cannot be reported as a physical refusal. If the extraction erases capacity, carry explicit storage evidence through the checked interface and state the remaining standard library assumptions.

## Rank 12

**Allocation grants · Finding 6**

- [ ] **6.** Keep [rustMachine](engine/verification/lean/Specification/Link/Functions.lean) explicit about its all-grant assumption. Pair the direct theorem with a checked contract quantified over admissible history-dependent decisions. Check every transition from checked to direct helpers. Prove it performs no unchecked required growth, or move the growth into the checked path. Distinguish resource refusal from a language violation.

**Done when** a caller can identify which theorem applies to each shipped entry point and what its events measure. Show that the host premises are jointly satisfiable for concrete layouts on both widths. Do not infer allocator traffic or process-wide memory safety from a logical reservation count.

## Rank 13

**Index stops and work bounds · Findings 5, 9**

- [ ] **5 and 9.** Reproduce the [single-event demand](engine/verification/lean/Specification/Ir/Execution.lean) example where an over-budget index stop satisfies a law that is always false. Keep `64 * work` as a sufficient completion bound. For each actual index stop, identify the checked quantity, machine width, safety margin and failed comparison. Distinguish a conservative guard from an actual overflow. Use [existing unbounded results](engine/verification/lean/Proofs/Unbounded) and extend only weak branches. A large estimate alone cannot be the witness.

**Done when** a stop cannot be justified solely by enlarging a bound. Prove the admission result on 32 bits without the extra caller-supplied measure assumption and retain the wide return result. Check boundary counts symbolically, including just below, at and above each threshold.

## Rank 14

**Actual and phantom refusals · Findings 3–4**

Start with [Execution](engine/verification/lean/Specification/Ir/Execution.lean), [Ends](engine/verification/lean/Proofs/Unbounded/Query.lean), [validation_returns](engine/verification/lean/Proofs/Admission/Verdict.lean), [Reached and RefusedCall](engine/verification/lean/Proofs/Asked/Machine.lean) and the existing [phantom allocator proofs](engine/verification/lean/Proofs/Review/Refusal.lean).

- [ ] **3. Refused calls.** Strengthen the conclusion from a reachable host state to the state reached by this invocation at the actual failed reservation. Relate the vector, requested count, prior capacity, host answer and state transition. Prove that all preceding checks passed, the reservation was required by the operation, and no denied slot was used. Compose histories through retries and subsequent calls without resetting the prefix.
- [ ] **4. Phantom refusals.** Retain the existing proof excluding zero-byte refusals under its positive-size premises. Add stronger distinguishing cases with equal sizes at different histories, an unrelated vector denied at another reachable state, a refusal only after the actual run ends, and a call requiring no growth. Prove that none can justify a refusal for the wrong invocation.

## Rank 15

**Admission histories · Finding 2**

- [ ] **2. Admission.** Use the same relation through validation, index rebuilding, planning, diagnostics, list validation and preparation. Show that appending an unrelated allocation of half the address space cannot justify a layout stop. The failing size must come from the operation's requested count and element size, even if the multiplication exceeds a machine word.

## Rank 16

**Query and required histories · Finding 1**

- [ ] **1. Query and required.** Show precisely why existential `writes` admits a synthetic failure. Define the events of a particular invocation independently of its verdict. Start from the extracted storage operations and their simulation. Use an observing host with an event log and prove erasing the log preserves the original computation, including its answer, heap and host state. Establish coverage of each relevant reserve, layout and index check, including the checks before a host call. A log of successful allocations alone misses these failures.

Integrate first on one checked reserve and one failing admission path. Then carry the same relation through intake, evaluation, sweep where applicable, total, explanation, query and required, including pruning and returned buffers. Reuse existing stronger proofs of concrete checks. Derive the old guarantees from the new ones where possible.

**Done when** the public conclusions connect the actual returned result and stop to the same trace, including a nonempty caller prefix. With sufficient room and grants along that trace, prove return. A host that denies unrelated operations must still allow this execution to succeed.

## Verification and handoff

Run all commands in `nix develop`. Use focused extraction for unfamiliar Rust constructs, batch related changes, and check affected Lean modules and targeted nextest cases during development. At integration, run `cargo run --locked -p xtask -- verified --fresh` with kernel replay and the declaration-wide axiom audit, `cargo precommit`, and the applicable scaling, coverage and fuzz checks per [AGENTS.md](AGENTS.md). Include native and wasm32 paths. Record failures and exact theorem names. Tests and measurements cannot discharge a proof obligation.

Hand the runtime plan the checked call contract, stop evidence, state invariants and dependency equivalence results. Report each numbered item once, including any remaining host assumptions. No unrelated language or frontend changes.
