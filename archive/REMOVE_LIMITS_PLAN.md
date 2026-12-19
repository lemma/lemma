# Remove the size limits from Lemma

## Requirement

- A spec is planned once. That plan evaluates any finite request, with any number of rows, nested to any depth. This includes rows that contain themselves, such as a part that consists of parts.
- Planning checks shape, scope, ranking, types and that a list is never missing (section 2). It does not ask how large a request may be or how many steps it may take.
- Remove execution and admission limits on steps, rows, nesting, list lengths, expression counts and storage. Do not replace them with estimates or settings. Section 3 identifies the independent language and host policies that remain.
- `evaluate` and `needed` preserve their answers. `known` describes rows at any depth. Preserve the existing guarantees and precision of `must` (section 2).

## 1. The theorem

Sections 1 and 2 define the contract for the joint work with [exact arithmetic](EXACT_ARITHMETIC_PLAN.md). Keep them fixed during implementation. Record any unresolved proof obligation explicitly.

### In words

1. **Existence and uniqueness.** Every valid spec has exactly one answer for every finite input that belongs to it.
2. **Correctness.** Every answer the Rust engine returns agrees with the specification.
3. **Safety and termination.** The Rust engine never reaches a `BUG` panic, accesses an invalid index or loops forever.
4. **Completion.** For a representable call with sufficient machine resources, the Rust engine returns the specified result. A domain violation is a returned result.

An engine that always stops fails the fourth guarantee. Planning and intake must also return their specified rejections when given representable invalid inputs with sufficient resources.

### In Lean

A valid spec:

```lean
structure Planned (P : Program) (A : Annotations) : Prop where
  hshaped : Shaped P A
  hscope  : Scoped P A
  hranked : RankedProgram P A
  htyped  : WellTyped P A
  hlists  : ListsNeverMissing P A
```

`ListsNeverMissing` is new (section 2): a list that a request can supply has a fallback.

A finite input that belongs to the spec. The first two clauses are unchanged. The third keeps "finite" and loses `≤ N`:

```lean
def Ctx.Intake (c : Ctx) : Prop :=
  (∀ k, c.req k ≠ none → c.evidence.KeyOf c.prog k) ∧
  (∀ k q l j rest, c.req k ≠ none → k = q ++ [.label l, .position j] ++ rest →
    ∃ n, c.req (q ++ [.label l]) = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n) ∧
  {k | c.req k ≠ none}.Finite

structure Setup (c : Ctx) (A : Annotations) : Prop where
  planned : Planned c.prog A
  ann     : c.ann = A
  intake  : c.Intake
```

There is an answer, and only one:

```lean
def TotalExists (c : Ctx) (A : Annotations) : Prop :=
  Setup c A → ∃ es, TotalLaw c es

-- Determinism stays as it is.
```

`EvalLaw`, `SweepLaw` and `TotalLaw` lose `es.length ≤ bound` and nothing else.

What a call to a Rust function can give:

```lean
inductive Run (α : Type) where
  | returned (a : α)
  | stopped (cause : ResourceFailure)   -- witnessed machine limitation
  | broken    -- a BUG panic, an index outside a vector, or an endless loop
```

The following is the target shape of the total evaluation clause of `Answering`. The machine description `m` includes the target width and available resources. Apply the same contract to each operation with its own inputs and law.

```lean
∀ m c A, c.δ = F.precision → Setup c A →
  let run := F.total m c A
  run ≠ .broken ∧
  (∀ es, run = .returned es → TotalLaw c es) ∧
  (∀ cause, run = .stopped cause → ResourceFailureAt m c A cause) ∧
  (InputFits m c A → Sufficient m c A → ∃ es, run = .returned es)
```

Require a separate existence theorem for sufficient resources. For any representable concrete workload that fits the target’s address space, exhibit a sufficient resource environment on that target. Also prove the width-independent statement for the abstract machine family.

```lean
∀ c A, Setup c A → ∃ m, InputFits m c A ∧ Sufficient m c A
```

Define `InputFits`, `Sufficient` and `ResourceFailureAt` independently of the return tag. Use the mathematical execution and the resources its operations actually require. This is a proof obligation only. No planner estimate or request cutoff follows from it.

A stop needs evidence of a concrete obstruction, such as an unrepresentable input, an exhausted index space or a refused allocation. Check arithmetic before overflow. An out-of-bounds access, a panic, a silent wrap or divergence is always broken. A failed optional simplification leaves an exact expression. A missing preview alone never stops evaluation. Specify how the extraction accounts for resource failures at the Rust boundary, including allocation paths that can abort. A successful-return theorem alone cannot establish that boundary.

For `eval`, `sweep`, `total`, `explain`, `query`, `must`, `intake` and `plan`, prove safety on both native and wasm32. Machine representation belongs in the completion clause. Correctness of returned answers and exclusion of broken runs hold on both widths. A resource stop is outside Lemma’s values, violations and planning diagnostics.

## 2. Rows that contain themselves

A spec can have a list of rows of itself, directly or through other specs: a part that consists of parts, for example. A request is finite, so evaluation always ends. `query` and `must` also reason about requests that could still come, and those can nest without end. No depth limit is needed for that. Each of the three results has its own reason.

### A list is never missing

A list can be empty, but never missing. Without rows in the data, its value is the empty list or the rows written in the spec. The documentation says this already (`cli/documentation/learn/lists.md`). The specification does not: it also allows a list without a fallback, which is missing like a number can be.

`ListsNeverMissing` makes it a rule: every list that a request can supply has a fallback. Planning checks it. A list that the spec itself binds is not affected, because a request cannot supply it.

### `needed`

The specification lets `needed` add only keys without a fallback. With the rule above, no list of rows is among them. So `needed` follows only the rows in the data and the rows written in the spec. The data sets the depth. The definition of `needed` does not change, apart from the limits in it.

### `known`

An amount that is not supplied yet may name a unit in a row, at any depth. The lists on the way to that row are then part of `known`, because an empty list is a value. Without a limit these are infinitely many keys.

The key graph describes them with a loop: one node for each spec, instead of one for each spec and each depth.

### `must`

A key is mandatory for a rule if every admissible input that gives the rule a value supplies that key. `must` analyses the rule across inputs. `needed` answers a different question about a particular request.

- **Optional rows.** A single input that produces a value without a row proves that none of that row's fields is mandatory. In the bill of materials, a part with only its own cost has a unit cost. No component field belongs in `must`. If a supplied component lacks its cost and the total depends on it, `needed` names that component's cost.
- **Required rows.** An omitted list can be empty even when the target rule cannot give a value for an empty list. Preserve requirements implied by the rule. Requiring some row does not by itself require a particular row's field. Check whether every successful input needs that exact key, including alternative branches and values supplied by the spec.
- **No successful input.** Preserve the existing all-keys result where the analysis establishes that no input can give a value. Include a rule that requires a row whose projected result always violates a requirement.

Prove `Unavoidable` and separately show that the analysis preserves the mandatory keys established by the existing rules under the same input semantics. Soundness alone would allow an empty result in every case. A key excluded solely because removing a limit admits a successful input without it needs an explicit witness. Do not lose a key by treating every hypothetical row as an arbitrary value.

For recursive rows, first prove which dependencies can be excluded using an input without the row. For the rest, investigate a finite fixed point over recursive dependencies if needed. Prove termination and preservation of the results before removing the existing analysis. An unresolved proof stays open without adding a bound or weakening the contract.

## 3. What goes

| Layer | Removed |
|---|---|
| Specification | `Limits`, `largest`, `longest`, `TooLarge`, `Ann.Within`, `Program.frames`, `framesOf`, `bound`, `TotalOk`, `LengthsRight`, `Accepted`'s length clause, the count in `Room.lean`, the size caps in `Representable.lean`, `World.rowLimit`, `World.depthLimit`, `Supplied.rows`, the row limit in `Consults`, the query size weights |
| Evidence | `length` and `total` in annotations, and their construction in `compiler/lower/evidence.rs` |
| Planner | `bound.rs`, `lengths.rs`, `lengths_reasons.rs`, `room.rs`, `size_reasons.rs`, `steps_reasons.rs`, and the rejections for lengths, size and steps |
| Evaluator | the total in `intake`, `rows_limit` and `depth_limit` in `query` and `must`, the code in `core/eval/query` that only serves rows that could still come (step 5), the size limit on the integer matrices in `hnf.rs` |
| Runtime | `Artifact.limits`, `ExecutionPlan.limits`, `LoadError::HostLimits`, `RequestError::TooLarge`, `HEAP_ROOM`, `fits_wasm`, `REPLAY_CELLS`, the size checks in `representation.rs`, and the 32-bit branches that exist for them |
| Artifact format | `steps`, `rows`, `length` and `total`. The format number goes up, so older artifacts are refused and must be compiled again |
| API | the `limits` argument of `compile`, `compile_plan` and `compile_histories`, the `rows` argument of the plan functions, `Plan.sized`, `plan_for_rows`, `execution_for`, and the item count in `Data` |
| Proofs | everything that only proves a size: `heapBytes`, `queryBytes`, `mustBytes`, `queryStateBytes`, `numericCapacity`, the query graph weights, `Proofs/Room`, `Proofs/Bytes`, the request room proofs |

Two public guarantees disappear with this: the byte bounds per vector, and the bound on the size of a key graph.

### What stays

- Scope, ranking, typing and unit checks, and all their reports.
- The intake checks that data belongs to the spec and that rows exist.
- The structural checks on an artifact: indices point to something, expressions are stored once, identifiers are sorted.
- `Definition.roots`, `occs`, `names`, `Program.Closed` and `Ty.Suppliable`. They sit in `Lengths.lean` but scope and typing use them. They move.

### What this plan does not touch

These also restrict something, but are not part of the agreed removal:

- The 32,768-bit limit on exact numbers. It gives a defined violation, so it is part of the answer.
- The caps on dimension and unit exponents.
- The limits on name and text length.
- `ResourceLimits` in the compiler and `max_bytes` for artifacts, which a host sets on the source or bytes it reads. Where they copy a Core limit, that part goes.

Until the caps on exponents, names, text and source go too, a spec that exceeds one is rejected. "Valid spec" in section 1 means a spec that passes them.

## 4. Order of work

### Joint milestones

1. Finish the reusable arithmetic proofs of meaning, graph sharing, traversal, interval decisions and exact export. Stop adding proofs tied to planner capacity.
2. Commit that verified foundation separately. Preserve the staged public evaluator, its regressions and its proof changes together for integration. Keep the existing public theorems buildable.
3. Prove the completion and safety contract in section 1, including a test of the statement against an implementation that always stops.
4. Establish the recursive row semantics in section 2 before replacing any dependency analysis. Prove both soundness and preservation of `must`.
5. Remove size-based admission across the specification, evidence, planner, runtime, artifact and API. Replace each safety argument before retiring its supporting bound.
6. Connect the exact arithmetic evaluator to that execution model. Keep the same precision and domain violations. Check the effect of removing limits separately from the intentional changes to exact numeric answers.
7. Verify evaluation, explanations, query and must together through the public functions. Audit assumptions and document the resulting guarantees.

### Removal details

1. **Check the two assumptions.**
   - Write the bill of materials from `cli/documentation/learn/lists.md` as a test: `evaluate`, `needed`, `known` and `must`, with parts nested 1, 10, 100 and 10,000 deep, with and without missing costs. It goes through the public API, so that a depth limit in reading the data shows up too. Expected values are worked out by hand or from the specification, not copied from the engine. What fails today stays red until the step that fixes it.
   - Read every place where the compiler creates a list that a request can supply, and confirm that it has a fallback. The two places read so far in `compiler/lower.rs` do: lists of rows, including rows of the spec itself, and lists of values. If one does not, identify the affected sources and resolve the discrepancy before relying on the invariant.
   - Pair the optional bill of materials with cases requiring a row, alternatives that use different rows, and a required projection that always fails. Include direct and indirect nesting. Check exact key membership against the semantics.
2. **Specification.** Prove the optional-row criterion, `Unavoidable` and the preservation claim in section 2 first. Then formalise the remaining requirements and remove the limits. Keep incomplete proofs visible.
3. **Evidence, planner, runtime, artifact and API.** Delete what section 3 lists. Planning checks `ListsNeverMissing`. One plan per spec, used directly by `evaluate`.
4. **Evaluation.** Remove the total from `intake`. Preserve the evaluation order. Route machine operations through the checked resource contract. Check every addition and multiplication in the Core whose safety proof relied on a limit. Where overflow is possible, make it an explicit check in the code. The workspace turns overflow checks on for its own release build, but a project that depends on the crate does not inherit that setting, and a silent overflow could give a wrong answer. Also check whether evaluation and `intake` read whole paths again for every nested row, as `query` does (step 5). List what is found here before changing it.
5. **`query` and `must`.** Remove first, then speed up what is left.
   - **Separate concrete rows from possible rows.** Follow supplied and spec-defined rows for `needed`. For `must`, implement the analysis proved in step 2. Remove only code shown to be redundant in `world.rs` and `canon.rs`. Retain the unknown element where a list depends on missing data.
   - **Paths are read again and again.** `canonicalize` reads the whole path for every nested row on it, and `root_reached` walks from the root for every new nested row. If any of this remains, each level builds on the result of the level above it.
   - **The waiting places are searched from start to end.** `push_need` scans the whole stack each time a place needs another one. Finding a place on the stack and moving it to the top must not depend on the length of the stack. The order in which places are computed stays the same.
   - **Let `known` use a loop.** First check that everything that reads a key graph, in the Core, the runtime and the packages, handles a loop. Where something walks every path, change it.
6. **Proofs.**
   - An answer exists: a place only reads places below it, and each place reads finitely many. With a finite request this makes the answer finite, without counting it.
   - The Rust functions return correct results, never end in `broken`, justify any stop and complete with sufficient resources.
   - `Covering`, `Shrinking`, `Irrelevance`, `Done` and `Stability`, restated without limits. `Unavoidable` is done in step 2.
   - The places of `needed` and `known` are ordered by the depth of the rows in the request, which is finite. This depth exists only in the proof.
   - The places of `query` and `must` are finite without the limit on how deep a value nests.
   - The graph of `known` with a loop gives exactly the keys of `Known`.
7. **Documentation.** Update `VERIFIED.md`, the "Bounded work and storage" section and the capacity claims in `EXACT_ARITHMETIC_PLAN.md`, the mention of request-sized plans in `LANGUAGE_ANALYSIS_PLAN.md`, and the changelog.

A proof that cannot be completed is reported as an open gap. It is not a reason to add a limit or to change section 1 or 2.

## 5. Done when

- [ ] One plan evaluates requests of different sizes, without planning again.
- [ ] With the arithmetic semantics held fixed, removing limits preserves values, violations, sources and reads for previously accepted requests. Check intentional arithmetic changes against the exact specification separately.
- [ ] The bill of materials test passes at every depth, for `evaluate`, `needed`, `known` and `must`.
- [ ] Every list that a request can supply has a fallback, and planning refuses a program in which one does not.
- [ ] A request that was refused only for its number of rows gets an answer.
- [ ] wasm32 loads the specs that it now refuses with "program exceeds 32-bit vector bounds".
- [ ] No removed name is left in the specification, the Core, the runtime, the API or the documentation.
- [ ] `needed` and `known` agree exactly with the specification, also for rows that contain themselves.
- [ ] `must` preserves its existing guarantees and precision. The proof covers required rows and impossible projections. Every difference caused by admitting more inputs has a concrete witness.
- [ ] Omitting components gives the part's own cost. Supplying a component with a missing required cost changes `needed` without making that field universally mandatory.
- [ ] For the bill of materials, the counted path steps and stack steps of `query` grow in proportion to the number of parts. Those of `must` do not depend on a depth. A test counts them.
- [x] Evaluation and `intake` are checked for rereading paths, and the result is listed here.
- [ ] Prove all four clauses of `Answering` for every operation. Show that an always-stopped implementation fails the contract. List any outstanding proof here and keep this item open until it is discharged.
- [ ] No test was weakened. A test that only checked a limit is removed, and listed.

## Implementation findings

### Recursive inputs

The bill of materials exercises evaluation, both dependency graphs and mandatory keys through the public runtime in [list_recursion.rs](engine/tests/lists/list_recursion.rs). Chains of 1, 10 and 100 levels pass with and without the leaf cost. Both 10,000-level cases fail with `RoomAboveLimit` during planning, before a request is built. The suite also checks mutually recursive members, a required first row, alternative lists and a projection that always fails.

[Data lowering](engine/src/compiler/lower.rs) constructs a fallback for self rows, other row lists and lists of scalar values. [Evidence lowering](engine/src/compiler/lower/evidence.rs) emits the fallback child for these declarations. A list bound by an application argument is sealed. Repository inputs retain the declaration's parts and history uses the selected list's fallback. [The finite graph criterion](engine/verification/lean/Proofs/InputLists.lean) connects the extracted site traversal, argument scan and fallback lookup to the specification. It checks which definition a request can reach and whether the last application binds the member. A list bound on every incoming path needs no fallback. [Artifact admission](engine/src/runtime/mod.rs) runs the check after Core planning for compiled and loaded programs. [The admission proof](engine/verification/lean/Proofs/Plan/ListDecision.lean) connects a successful extracted plan to the actual Rust check. It proves that acceptance is equivalent to `ListsNeverMissing` and that each rejection identifies a reachable unbound declaration. Calling the low-level `plan` function alone does not run this additional check.

[Finite requests](engine/verification/lean/Specification/Ir/Request.lean) retain key legality and enclosing rows. [Optional rows](engine/verification/lean/Proofs/QueryOptionalRows.lean) proves that a successful input omitting a row excludes every descendant from `must`. The list invariant keeps absent descendants absent under extension. [Required inputs](engine/verification/lean/Proofs/RequiredInputs.lean) shows that a finite family of successful requests suffices to witness all optional keys. Pick one success, then at most one more for each of its keys that another success omits. The [preservation proof](engine/verification/lean/Proofs/MandatoryWitness.lean) applies this to the actual `must` result. Intersecting it with the supplied keys of these witnesses preserves the order of every surviving list entry. Without a successful request the all-keys result stays intact. A successful input that contradicts an existing requirement must exceed the former request weight. This establishes what would justify losing a key. The proof does not compute witnesses or give a decision procedure.

### Paths and storage

[Input](engine/src/runtime/input.rs) accepts full paths and shared prefixes. A chain of 10,000 component rows now needs 20,001 stored segments in the prefix representation. Finishing resolves each prefix once and charges the full expanded length for amount factors. The compiler still builds flat keys and plans with forwarding, private inputs or alternative lists expand shared paths before mapping. Both 10,000-row evaluation cases still fail at planner admission. [Intake](engine/src/core/eval/intake.rs) resolves members through the site of the key and walks enclosing rows for each supplied key. [Context](engine/src/core/eval/context.rs) can repeat site resolution for sealing. [Supplied amounts](engine/src/core/eval/given.rs) also traverse paths for site, classification and instance resolution. The ordinary evaluation stack itself works on place IDs.

[Graph pruning and spelling](engine/src/core/eval/query/graph.rs) already support cycles. Pruning marks each node before following its edges. Spelling consumes one segment per iteration. The public runtime passes the graph back and the engine tests one concrete path at a time. A [regression](engine/src/core/eval/query/graph/tests.rs) keeps a three-node graph for 10,000 nested rows and removes both unreachable and nonproductive cycles. Emitting the recursive site graph in the production builder remains open.

### Answer laws

[Expression shape](engine/verification/lean/Proofs/OccurrenceShape.lean) gives each operand its annotation from the program structure alone, including synthetic size expressions. The length of an expression's operand list is independent of the number of values its execution can produce.

[Root evaluation](engine/verification/lean/Proofs/FiniteEvaluation.lean) follows finite reads in a well-founded order. For a fixed coherent assignment, [the set of places](engine/verification/lean/Proofs/FinitePlaces.lean) is finite. Applications descend in definition order. Supplied rows have finite paths and positions in the input. Each list operation creates frames only for elements in the assigned operand. The [closure proof](engine/verification/lean/Proofs/FiniteComplete.lean) constructs a sweep and a total answer without using a step cutoff. The [ranking proof](engine/verification/lean/Proofs/RankFinal.lean) builds that assignment from structural checks, finite intake and local preservation of types and ranks. The [total answer proof](engine/verification/lean/Proofs/TotalExists.lean) establishes that it is defined at every place reached through preceding entries. [Both domains](engine/verification/lean/Proofs/FiniteAnswers.lean) are finite and the answers have unique entry sets. The existing public proofs use this construction, then prove their size guarantees separately. [Structural preservation](engine/verification/lean/Proofs/TypeSound/Spec.lean) checks list elements, keyed rows and suspended expressions without a length premise. [Finite answers](engine/verification/lean/Proofs/Theorems.lean) gives evaluation, sweep and total answers for the same finite input. The sweep contains every evaluation entry, and the total answer contains every sweep entry, including the recorded reads. This is a semantic guarantee. Extending the Rust implementation to those inputs still requires checked machine operations and allocation failure handling throughout execution.

[Planner reports](engine/verification/lean/Proofs/Plan/FiniteExecution.lean) establish shape, scope, ranking and typing even when the planner reports length or step failures, provided it reports no other kind of failure. This includes a query room rejection. A blanket filter on size diagnostics would be unsound because occurrence limits can suppress checks within expressions. The structural planner must perform those checks and enforce the list fallback policy before accepting a program.

[The extracted intake loop](engine/verification/lean/Proofs/IntakeFinite.lean) returns a validation flag and a weight. For structurally valid programs with the represented request, the flag alone decides finite intake. The weight comparison accounts precisely for the additional restriction imposed by the current public function.

### Machine operations

The [resource contract](engine/verification/lean/Proofs/Execution.lean) rules out an implementation that always stops. [Checked arithmetic](engine/verification/lean/Proofs/ExecutionWord.lean) connects machine addition and multiplication to the mathematical index and byte count, even if the product overflows.

[Vector reservation](engine/verification/lean/Proofs/ExecutionStorage.lean) checks available space before requesting more and distinguishes an exhausted index, an invalid layout and an allocation refusal. [Request insertion](engine/verification/lean/Proofs/ExecutionSupply.lean) reserves the entry and the first-entry index before writing either. A failed reservation leaves both sequences unchanged. The proof covers completion with sufficient resources and preservation of the first supplied value.

The [ordinary root evaluator](engine/src/core/eval/mod.rs) uses a checked work stack on the native runtime path. The [machine proof](engine/verification/lean/Proofs/Machine/Eval.lean) covers a memo hit, a fresh root, rescheduling the caller and pushing a dependency. A failed push leaves the prior stack intact and returns a storage failure without publishing an answer. [Stack schedules](engine/verification/lean/Proofs/ExecutionSchedule.lean) track the host capacity and grants across pops and reused slots. The completion theorem uses the current admission bound on the number of pending places. Total evaluation, sweep and the other machine buffers still need separate checked growth before the admission bound can be removed.

[Admitted evaluation](engine/verification/lean/Proofs/Theorems.lean) connects the extracted planning decision, list check and intake to the checked root loop. Under the representation and allocator hypotheses, every successful call has exactly the evaluation entries, including violations and reads in order. This holds even when some other allocation sequence would fail. Sufficient stack space guarantees success. On a 64-bit machine with 24-byte pending frames, the admitted stack bound excludes index and layout overflow. A stack stop requires an actual refusal at a full stack.

[Root lookup](engine/verification/lean/Proofs/Machine/Response.lean) connects a resolved Core label to the first matching declaration, its index in the root vector and the stored memo outcome. A missing label has no matching declaration. The theorem `admitted_completion` starts with planner admission, intake and the successful checked evaluator. When the returned heap meets the initial heap bound, completing the answer retains the original root IDs, outcomes and ordered reads. This also holds after a root explanation within its replay bound. Both `query` and `must` have their semantic and vector guarantees when started from this completed memo and heap. Source label resolution and sequences of subsequent calls that mutate that heap remain outside this result.

[Restart](engine/verification/lean/Proofs/ExecutionRestart.lean) models the runtime's loop over the original path cells. Starting with an empty heap, the extracted prefix and path insertion functions preserve reconstruction, including on repeated hits. The checked loop retains that prefix. The theorem `admitted_restart` proves that replay reconstructs the admitted heap and the subsequent total traversal preserves the first run's entries, including read order. The outer Rust orchestration remains outside extraction. The theorem `checkedRootExplain` covers direct explanation replay from the returned memo under the existing replay size check.

The [runtime](engine/src/runtime/mod.rs) uses checked reservation for the root instance and its member frames before starting the evaluator. [Root storage](engine/verification/lean/Proofs/ExecutionRoots.lean) connects the checked index and the successful reservation to the number of cells used by the extracted root builder under the existing room bound.

The [host](engine/src/runtime/storage.rs) supplies actual capacity, element size and fallible growth. The extracted code assumes that these operations report the physical layout correctly, preserve the elements and grant the requested capacity on success. Aeneas models vector contents and length. It does not model the native allocator or an abort inside it. The rest of the operations that can allocate or overflow still need their own checked calls and proofs.

### Receiver and row coverage

[Concrete demand](engine/verification/lean/Proofs/ConcreteDemand.lean) proves that a widening query with list fallbacks never selects a row representative. The table stays empty. At legal input sites the keys of needed inputs match by equality. Known inputs can still include hypothetical paths to units.

[Mandatory inputs](engine/verification/lean/Proofs/Mandatory.lean) separates the structural rules from their receiver relation. An observed receiver can reuse a representative that covers it. Otherwise its own instance is available. The relation ranges over a family of finite answers. An executable finite analysis must still compute a sufficient cover and justify any loss of precision against successful requests.

[Recursive known inputs](engine/verification/lean/Proofs/RecursiveKnown.lean) combines the closure graph, a finite graph with cycles for unit sites and literal request paths. For the closure obtained at the public query, [recursive_known](engine/verification/lean/Proofs/Theorems.lean) proves that this graph spells exactly the keys obtained by allowing every finite consultation depth. Within the admitted depth it agrees with the returned Rust graph. The Rust builder still needs to emit the cyclic graph and preserve its meaning through pruning and export.

### Specification without limits (2026-12-18)

The Lean specification (`engine/verification/lean/Specification/Ir`) holds no limit: no `Limits`, no lengths or totals in the evidence (`Ann.node rank layer parts`), no bound in the laws (`EvalLaw c es`, `SweepLaw c es`, `TotalLaw c es`), no frames in the occurrences. `Accepted P A` is shape, scope, ranking and typing. `Planned P A` adds `ListsNeverMissing`. `Ctx.Intake c` is legal keys, made rows and a finite request. `Setup c A` is `Planned`, the annotations of the context and `Intake`.

[Execution.lean](engine/verification/lean/Specification/Ir/Execution.lean) has `Run.Meets run m events law`: the four clauses of section 1 for one call on one machine (never broken, sound, a stop is the first event that the machine does not meet, and the call returns when the machine meets every event). The events of a call are `demand work`: one index event of 64 times the work. [Answering.lean](engine/verification/lean/Specification/Ir/Answering.lean) states theorem 0 with these runs. `plan`, the list check and `intake` have no event, so they return on every machine. `eval`, `sweep`, `total`, `explain`, `query` and `must` meet the contract for the work of the call (`Works`), a number of the call alone. An engine that always stops does not meet it: for every call the machine of enough bits meets the one event.

[Link/Answering.lean](engine/verification/lean/Specification/Link/Answering.lean) proves `answering_of_refines`: the refinements of the Rust functions (`PlanRefines`, `ListsRefines`, `IntakeRefines`, `EvalRefines W`, `SweepRefines W`, `TotalRefines W`, `ExplainRefines W`, `QueryRefines W`, `MustRefines W`), the encodings, determinism and the existence of answers give `Answering (rustFunctions W) W`. This proof builds. The refinements themselves are open (below).

The Link statements follow the Rust as it is now. A stop of a function is `Returns work r good`: the result is good, or it is `Stop::Index` and 64 times the work is not below `2^usize::BITS`, and with enough indices it is no stop. The room of a step is `HeapStepRoom heap := cells ≤ usize::MAX / 8` (what `place_room` checks), a step reads and gives at most `usize::MAX / 64` places and elements (`StepSide.cost`), and a supplied value is within `ReqStepRoom` (what `Request::step_room` checks). `CellSmall` uses the same widths.

What is open, in the order in which it blocks the top theorem:

1. **The work of a call (`Works`) is not defined yet.** `rustWorks` must bound every count that the Rust checks: heap cells, memo entries, the stack, rows times key parts, list lengths, and the items and units of supplied values. It is fixed with the proof of the machine.
2. **Machines of one width.** The extraction models `usize` at `System.Platform.numBits` (32 or 64). `rustMachine` has that width, so the theorem is for the machine that the Rust runs on, not for every `m`. Section 1 quantifies over all machines: this difference is a gap of the extraction, not of the statement.
3. **Allocation.** A refused allocation of a `Vec` aborts the process. The extraction has no such event. Only the work stack of `try_eval_with_roots` asks its host. This is the boundary assumption of the theorem.
4. **32-bit planning.** `Program.Representable` still says `Platform64`, as before this work: the count clauses (`< 2^32`) and the planner proofs are for a 64-bit word. The rules of evaluation need `Program.Encodable` alone. Planning on wasm32 is not proven.
5. **Supplied values in the machine.** The machine steps a place through `NamedPaths::step`, which follows the paths of a supplied value once and hands `step_given` what it found (`KnownPaths`). `eval::steps::step` alone knows no path. The statements `StepRefines.given`, `Helper.pathRead`, `Helper.readsAmount`, `Helper.readsTop/Elem/Leaf` are restated with `KnownRep`. The invariant of `NamedPaths` over a run, and that a run without kept reads (`keep = false`) gives the same outcomes, have no proof yet.
6. **Query and must.** `Specification/Link/QueryReps.lean` no longer has the depth table or the suffix chains of the old graph builder. The representation of the new builder (paths index, cyclic `known` graph) and all proofs of the query Rust are to be redone. Whether the rounds of the Rust in the accepting world compute `chOfW` (what changes in every fixpoint) is unproven.
7. **Proof repair.** 733 proof modules that only served removed code are deleted (byte bounds, planner room, lengths, the bound, renaming of rows, cell growth ledgers). The `Limits` parameter is stripped from 428 of the remaining modules by script. The state of the build of `Proofs` is listed below.


#### State of the build of `Proofs` (2026-12-18)

Counted in proof modules (`.lean` files under `engine/verification/lean/Proofs`). There are 1,634. After the last build of every module whose imports all exist, 499 build. 154 import a module that is deleted. The others wait for a module that fails or for one of those 154.

Builds again, against the specification without limits:

- Type soundness (`Proofs/TypeSound/*`, `frameSoundness`), the proof that the frames are sited, the placed laws (`PlacedIn`, `PlacedLaw`), stability, determinism, the finite answers (`FiniteEvaluation`, `FiniteAnswers`, `FinitePlaces`, `FiniteComplete`) and progress (`Proofs/Progress*`).
- The cover of the places of an answer (`Proofs/Cover/*`): the part of the deleted bound proof that says which places an answer has, without the count of frames. Its namespace is still `BoundProof`.
- The heap: `Heap::intern`, `KeyTable::insert` and `Memo::push` with the growth of their slots (`Proofs/Heap/InternSlots.lean`, `Proofs/Table/Slots.lean`, `Proofs/Memo/Slots.lean`, restored without the byte counts).
- The rules of the list operators (`Proofs/Steps/Lists*`, `Proofs/Steps/Cursor*`), with lists of at most a 64th of the indices in place of the limit of `2^30`.

Two link statements changed for lists without a limit: the position of a binder of a frame (`FrameRep.cons`) and of an enclosing element (`EnclosingRep`) is any `usize` (`WordRep`), no longer below `2^32`. The positions of the keys of a request stay below `2^32` (`Ctx.Representable`). `KnownPathRep` gained the definition of the site of the path, which `units_ok` reads.

Modules that fail on their own text, in the order of work:

1. `Proofs/Steps/Given*`: `instance_at` and `classify` moved from `given.rs` to the caller (`paths.rs`), and the shape and read functions take `KnownPaths`. Done against the new Rust: the shape checks (`GivenShapeUnits`, `GivenShapeAmount`, `GivenShapeLeaf`, `GivenShapeElem`, `GivenShapeTop`) and `Helper.pathRead` (`GivenPathRead.lean`, proven from `KnownPathRep`). The proofs of the old `instance_at` and `classify` are removed (`GivenAtHelpers`, `GivenPathReadAt`, `Row`, `Sound`, `Made`, `Pending`, `Classify`); their text is at `HEAD`. To do, in this order: `reads_amount` and `amount_sizes` (`GivenAmount*`, 14 modules, which counted cells with the deleted ledgers and must count them directly), `reads_leaf`, `reads_elem`, `reads_top` (`GivenReads*`), `step_given` (`GivenStep`, `GivenCursor`, `GivenStable`, `GivenFinal`). The walk itself (`application_at`, `row_of`, `Paths::at`, `NamedPaths::find`, `NamedPaths::follow`) is proven with the machine (point 5).
2. `Proofs/Steps/StepKeyed*`, `Keyed*`, `StepLookup`, `StepChoose`, `SideAnswer`, `Proofs/F1/*`: bounds of `2^30` and `2^51` that came from the limits, to be replaced by `StepSide.cost` and `StepSide.keyedRaw`.
3. `Proofs/RankFam*`, `RankFields*`, `RankProgress`, `RankFinal`, `PlacedRank`, `TotalExists`, `StructuralAnswers`: the rank proof, which used the totals of the bound.
4. `Proofs/Reports/*`, `Proofs/Reasons/*`: reports without `InExpression` and `too_many_occurrences`.
5. `Proofs/Machine/*`: the machine against the work stack, `place_room` and `NamedPaths::step`.
6. `Proofs/Query*`, `Proofs/Query/*`: see point 6 above.
7. `Proofs/Theorems.lean` and `Proofs/Axioms.lean`: restated last.
