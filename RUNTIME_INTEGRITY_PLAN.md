# Runtime integrity plan

Cover findings 18–26. Findings 8, 19 and 20 refer to one optimization. This plan owns its production implementation. The [Core proof plan](CORE_PROOF_PLAN.md) owns the proof obligations for that implementation.

**Acceptance rule.** For the same admitted program, request and target, every public result must be justified by the corresponding Core computation or a proven equivalent projection. Checked resource stops must survive the public API without a panic, fabricated empty answer or language violation. Keep selective evaluation, instance isolation, ordered causes, precise arithmetic, current program limits and the existing completion guarantees.

This scope includes the runtime and the public answer adapters. It excludes general frontend lowering verification, new language features and CLI redesign. A branch outside extraction is a review target. Its existence alone does not establish a wrong result.

Use the [combined difficulty ranking](CORE_PROOF_PLAN.md#combined-ranking-from-easiest-to-hardest) for both plans. Establish the baseline first. Decide how to expose recoverable errors at rank 7 before changing public signatures at ranks 5 and 6. Specify the session invariant at the outset and complete its proof at rank 17.

## Establish the comparison and failure boundary

- [ ] Map [Plan::evaluate](engine/src/compiler/api.rs) through [Response](engine/src/runtime/mod.rs), [trace construction](engine/src/runtime/source.rs) and [Answer](engine/src/compiler/api/answer.rs). Include ordinary roots, temporal families, applications, row fields, ready items, memo hits, repeated reads and operations following a stop.
- [ ] For each public operation name its Core target, original request, observable result, state transition and allowed resource stops. Use the existing Core calls on the original request as the comparison in tests. No second evaluator or production shadow execution.
- [ ] Compare by logical place and path, never heap ID across runs. Compare values, ordered violation sources and logical reads exactly. Compare key graphs by the keys they spell. Check mandatory-key order and preserve the distinction between all keys and an empty set. Compare explanation projections by authored identity and edges.
- [ ] Record focused baselines for a single requested rule among many, full iteration, repeated access, a 10,000-row flat list and a 10,000-level recursive component chain with and without missing costs. Separate evaluation, dependency queries and explanation. Record time, allocation count and peak live storage where measurable. Keep the existing thresholds.

## Rank 5

**Ready list elements · Findings 21–22**

[resolve_child, query_at and required_at](engine/src/runtime/mod.rs) distinguish a ready value with no place from a deferred computation with a place. [trace_at_on](engine/src/runtime/source.rs) also supplies an empty trace for the former.

- [ ] Define what the target denotes. An already available scalar can have no further reads while locating its parent list or computing its position can depend on inputs. Check the existing public contract and examples for which dependencies belong to the requested result. If the two interpretations give conflicting public answers, present a minimal case for a ruling before changing semantics.
- [ ] Establish a single verified target resolution rule for values, open, known, required and explanation. Prove the empty cases from that rule or obtain the relevant evidence from Core. Keep unknown target, out-of-bounds position, ready value and violation distinct.
- [ ] Compare literal lists, supplied scalar lists, computed lists, filtered and sorted rows, nested lists, empty lists and identical values with different origins. Check the result, known inputs, mandatory inputs and trace independently.

**Done when** each empty result follows from the target semantics. An absent place alone is insufficient justification.

## Rank 6

**Public dependency paths · Findings 25–26**

- [ ] Audit [caller_name, required and InputPaths](engine/src/compiler/api/answer.rs). Separate deliberately inaccessible internal keys from a failed public round trip. Prove every omitted key is outside the public projection. Preserve accessible aliases, numbered rows, sealed fields, duplicate elimination and the specified order. A mapping bug must remain visible.
- [ ] Reuse Core graph spelling for membership. Define finite enumeration separately from symbolic membership. A future wildcard row has no concrete position to enumerate. Preserve symbolic membership without inventing a position. Check cycles, shared nodes, bounded ranges, empty graphs and wildcard-only graphs. Use the existing [isolated graph result](engine/verification/lean/Proofs/Review/Graph.lean) and check which graph contracts it covers.
- [ ] Establish that each enumerated path resolves to a spelled key and that each caller-addressable concrete key in scope has a path. Test membership, enumeration and emptiness independently for both open and known. Distinguish an empty concrete enumeration from a set with no symbolic members.

**Done when** every returned or omitted public path has a specified reason that agrees with Core. Do not silently drop mandatory data or enumerate an unbounded set.

## Rank 7

**Deferred access panics · Finding 23**

[on_demand](engine/src/compiler/api/answer.rs) converts every `RequestError` it receives to a panic with a storage message. Trace its callers, including indexing, iteration, nested access, dependencies, explanations, formatting and serialization.

- [ ] Separate an already materialized, infallible read from an operation that can require more work. Propagate actual resource stops at the fallible boundary. Preserve the difference between absent targets, successful violations, resource stops and internal bugs. Never report every error as lack of room.
- [ ] Resolve the API constraint explicitly. Rust indexing cannot return a recoverable error in place of its borrowed output. Keep indexing only for already available results, or migrate fallible access to one explicit result-returning interface. Preserve lazy evaluation. Do not retain a panic-based compatibility path. Review the public signature and caller impact before changing it.
- [ ] Check what happens after partial writes. A failed operation must preserve a valid reusable state or return an explicit terminal failure that prevents invalid reuse. Do not cache a temporary failure as an answer. Verify retry and subsequent reads on the same instance and isolation across requests.
- [ ] Use a refusal host at each growth point, including after a prior successful call and with spare capacity. Check the original error category and previous memoized results. Tie the proof to the [actual event contract](CORE_PROOF_PLAN.md), including the exact retry after denied spare capacity.

**Done when** checked stops cross the supported answer APIs without panic, silent omission or substitution. Document the boundary of ordinary Rust allocations separately. Do not claim immunity to process-wide exhaustion.

## Rank 8

**Explanation projection · Finding 24**

- [ ] Trace [build_explanation](engine/src/compiler/api/answer/explain.rs) from the Core explanation through generated fields, read redirection and depth limiting. Separate the full trace from the authored view.
- [ ] Replace the `#written` name-prefix decision with explicit origin evidence from existing metadata where possible. Specify which synthetic steps are transparent, how an edge skips them and how omitted steps map to the displayed computation.
- [ ] Establish the projection preserves the outcome, authored identities, read order, all distinct causes, and the distinction between a recovered failure and an active failure. Include shared reads, sealed bindings, written rows, nested instances and veto inspection. Check bounded explanations against the full graph at the same depth.

**Done when** changing internal names cannot change semantic dependencies and every displayed edge has a corresponding Core path.

## Rank 10

**Unit paths and the separate memo · Findings 8, 19–20**

[unit_paths.rs](engine/src/runtime/unit_paths.rs) temporarily substitutes root paths and computes a second total memo. The known-list check applies to `shared_query`. The required-input path calls `shared_units` separately. Prove each path on its own terms.

- [ ] First measure the unmodified-request path using the current Core. Prefer sharing the positive literal size computation inside Core while keeping the original request, row identity and list consultations intact. Remove adapter mutation and the alternate memo if that achieves the required behavior and scaling.
- [ ] If a transformed representation is needed, specify eligibility before implementing it. Cover identity of the definition, positive literal sizes, actual row paths, dynamic rates, application boundaries and all consulted ancestors. Prove the original and transformed calls agree on open and known graph membership and mandatory keys, including all-keys results. The presence of ancestor lists in the known graph alone does not prove equivalence.
- [ ] Keep any derived memo bound to its exact request and context. Prove heap extension and original memo validity on success, fallback, denial and retry. Evaluation and explanation must still identify the original unit site. No mutation of the caller's live request during a call.
- [ ] Reuse the existing subset, sibling, dynamic rate, referenced leaf, both-order and refusal regressions in [unit_paths.rs](engine/src/runtime/unit_paths.rs). Compare against the original request on flat and deep fixtures. Prove the final cost and storage guarantees for the chosen implementation.

**Done when** only one production strategy remains for this optimization and no public answer depends on an unproved substitution. Preserve the recursive-list performance improvements.

## Rank 17

**Deferred execution · Finding 18**

- [ ] Reuse [Session.holds and the deferred initial state](engine/verification/lean/Proofs/Session.lean). Find which premises the adapter already establishes. Connect `Response::start`, root creation, `read_on`, `read_place`, `run_roots`, `read_all_on`, and the transition to total evaluation. Include family selection and the selected instance's identity.
- [ ] Give the stateful control flow one owner. Move any decision affecting the computation into an extracted operation or establish its correspondence to the existing session transitions. Carry the host history, heap, memo and known places through every transition, including errors.
- [ ] Prove that any returned read agrees with the corresponding entry of a valid full answer on the same request. Compare traces only for shared targets. A single selective read need not compute every other root. Prove successful reads remain stable under further reads.
- [ ] Exercise read-first, explain-first, query-first, required-first, mixed order, repeated reads and full iteration. Cover two instances with identical declarations and different bindings, plus temporal selection at a version boundary.

**Done when** the actual public sequence has a justified initial state and transitions. The eager operation remains the reference for shared results. No unconditional eager evaluation to make the comparison pass.

## Integrate and verify

- [ ] Coordinate through the [Core plan](CORE_PROOF_PLAN.md). Establish the shared stop and state contracts before finalizing runtime proofs. Implement the unit optimization once. Update [VERIFIED.md](engine/verification/VERIFIED.md) only to the extent supported by checked statements.
- [ ] Run commands through `nix develop`. Use focused nextest and Lean checks during development. Verify runtime-only replay of artifacts from the full engine, native and wasm32 paths, affected SDK callers and schema contracts. Keep existing tests and resource limits intact. Compare the same scaling fixtures from step 1.
- [ ] At the joint integration milestone run the full fresh extraction, Lean build, declaration audit, kernel replay, precommit, scaling, coverage and fuzz checks specified by [AGENTS.md](AGENTS.md). Share results for the same final revision across both plans. Report failures directly.
- [ ] Close each ID with its code path, proved statement, regression results and any remaining trusted boundary. Identify deliberate projections separately from bugs. No commit or push without authorization.
