# Verified Lemma Core

[`Lemma.Proofs.answering`](lean/Proofs/Theorems.lean) proves `Answering rustFunctions` for the [Rust Core](../src/core). The [extraction harness](extraction/Cargo.toml) uses that source directly. Charon and Aeneas translate it into Lean.

## Contract

The [specification](lean/Specification/Ir/Answering.lean) states the conditions for each operation. On a 64-bit platform, for representable inputs meeting the operation’s planning, precision, intake and target requirements, the translated function terminates, returns successfully and agrees with the specified result. A domain violation is a result. The public theorem requires no additional query or resource proofs from callers.

On wasm32 the runtime checks the program at admission and the request before execution. The [planner proof](lean/Proofs/Plan/WidthBinders.lean) assumes the runtime's representation and storage checks and a successful scan of nested list bodies.

[Prepared request execution](lean/Proofs/Query/RoomLedgerRequestWorld.lean) starts with encoded data for a planned program and an accepted request, the checked input sizes, and a heap containing only request paths. Under those hypotheses and a successful request budget check, Lean proves that preparation and intake succeed, intake preserves the heap, and the translated `eval.total` terminates with the specified answer. [Heap writes](lean/Proofs/Query/SearchRangePlacedAdmission.lean) cover every operator, including the keyed list operations.

For each entry in that answer, the proof bounds heap cells, renamer entries, physical records, class edges and reached entries at compatible points in either dependency traversal, assuming the execution ledger holds there. The [search proof](lean/Proofs/Query/RoomLedgerRequestGivenRun.lean) covers direct searches with an empty initial memo, valid representatives and enough room for the operator's charge. These bounds do not establish end-to-end success of dependency queries or explanations on wasm32. The complete `answering` theorem covers 64-bit hosts.

The isolated request planner limits each supplied-read count to the smaller of the static count and one eighth of the request cost. The [table proof](lean/Proofs/Room/RequestReadTable.lean) covers every definition and label. The [search charges](lean/Proofs/Query/RoomLedgerRequestGiven.lean) distinguish supplied data from a missing input with a fallback. The [retained key proof](lean/Proofs/Machine/MustRetained.lean) counts paths copied into the result.

Run `node engine/verification/wasm/smoke.mjs` from the workspace root in the Nix shell. Add `--release` to check the optimized WebAssembly module. The test compiles an artifact natively and loads the same bytes in a runtime-only WebAssembly module. Both hosts check repeated rows, counts above the 32-bit index range, explanations, dependency graphs, mandatory keys and repeated requests. The test also checks rejection when a program or input exceeds the narrow host's limits.

- Planning and intake check the program and request. The [representability limits](lean/Specification/Ir/Representable.lean) apply before those checks.
- Evaluation, sweep, total and explanation agree with their semantic laws. A swept place occurs in the total answer.
- [Arithmetic](lean/Proofs/Math) follows the specified exact and approximate operations at the implementation precision. [Rational access](lean/Proofs/Math/RationalAccess.lean) recovers the stored fraction without further rounding.
- Dependency graphs and mandatory keys agree with the [query relations](lean/Specification/Ir/Query.lean).

## Dependency guarantees

[Query.lean](lean/Specification/Ir/Query.lean) defines the sets. Graph membership agrees exactly with these definitions. The analysis treats unknown conditions independently, so it can include keys that correlated conditions would rule out.

- `Needed` follows remaining sources of missing data to unbound, unsupplied inputs without a fallback. It is empty exactly when the outcome has no `present` source. A final violation can therefore be done.
- `Known` contains keys in the reach that are supplied or have a fallback. A fallback can itself depend on missing data.
- `Must` is calculated in the accepting world. Leaving a reported key unsupplied prevents a value in any accepted request for the same program, annotations and precision at that place. The converse is not a theorem.

An [extension](lean/Specification/Ir/Theorems.lean) keeps supplied values and adds only inputs without fallbacks. At a shared place, a value or a violation with only final sources stays exactly the same. Every later `present` source is covered by the earlier `Needed`. Under extension `Needed` can only shrink. The union with `Known` can gain only newly supplied keys in the earlier reach that had no value. Independently of extension, agreement on the earlier union suffices for the same outcome at a shared place under the hypotheses of `Irrelevance`.

### Querying with an empty request

For a planned, representable program with representable annotations and limits at the implementation precision, the empty request passes intake. Every root member occurs in its total. To compare other targets across requests, check that the same expression and frame occur in both totals. A row created by supplying data may have no corresponding place in the empty total.

[The public theorems](lean/Proofs/Theorems.lean) give two useful guarantees at a shared target.

- Under extension, empty `Needed` covers every later need and every later `present` source. The semantic empty `Reach` covers both later graphs.
- For any accepted representable request, including fallback overrides, supplying none of the keys spelled by either empty graph preserves the outcome.

The empty graphs can miss reads. In [the junction counterexample](lean/Proofs/QueryEmptyCex.lean), `x and false` reads an input `x` that has no fallback. Neither empty graph contains `x`. Supplying it adds it to `Known` while the result stays false. Even empty `Reach` can miss a branch enabled by overriding a fallback.

[EmptyQuery.static_union](lean/Proofs/QueryEmpty.lean) characterizes possible needs and reach across all accepted representable requests. It suffices to consider requests retaining only fallback overrides and their enclosing row counts. This is a semantic characterization. The public query returns two graphs for one request.

### Graph size

Graph size counts nodes and edges. For the actual graphs returned by Rust at a place in the total answer, [query_graph_weight_with_paths](lean/Proofs/Theorems.lean) proves

```text
size(Needed) + size(Known) ≤ F(program, annotations) × queryWeight + 4 × suppliedPathWeight
```

[The input weight](lean/Specification/Ir/Query.lean) sums the lengths in segments of distinct supplied keys and row keys named by supplied values within the allowed row depth. Repeated factors share a charge. This conservative measure includes unread values and row keys in ill-shaped values. It can be determined from the input before running the query.

Neither charge uses a fixed machine-size ceiling. Rust calls still require representability. For arbitrary semantic requests, [KeyGraphsWithPaths](lean/Proofs/QueryGraphsWithPaths.lean) proves the same guarantee by constructing exact graphs with a stronger coefficient of two for supplied paths. Its program-dependent catalogue can be large. Rust does not enumerate it.

The [counterexample to a bound using query weight alone](lean/Proofs/QueryGraphsPlan.lean) explains why the supplied paths count separately for arbitrary semantic requests.

## Memory and trust boundaries

`heapBytes`, `queryBytes`, `mustBytes` and `queryStateBytes` bound individual vectors at the states specified by each theorem. The [vector model](lean/Specification/Link/Functions.lean) assumes 64-bit layouts and a capacity growth policy. The proofs do not establish an aggregate memory ceiling, exhaustiveness of the allocation inventory or availability of host memory.

The trusted boundary includes the mathematical specification, Charon, Aeneas, the Rust compiler and Lean’s kernel. Parsing, source lowering, artifact decoding, runtime input mapping and result presentation are outside the translation.

## Reproduce the verification

From the repository root, run `nix develop -c cargo run -p xtask -- verified`. The gate translates the complete Core, builds the specification and proofs, and checks [the public theorem dependencies](lean/Proofs/Axioms.lean). It rejects unfinished proofs, warnings outside generated code, opaque or axiomatic translations, and axioms other than `propext`, `Classical.choice` and `Quot.sound`.
