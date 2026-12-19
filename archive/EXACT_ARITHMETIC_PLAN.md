# Exact arithmetic and explanations

Preserve exact mathematical values across rule boundaries, including calculations that depend on supplied data. Keep arithmetic in the verified Core. The compiler lowers the expressions the user wrote. The runtime and SDKs expose the resulting values without recomputing them.

The first application is `exp(log(factor))`. The current evaluator can return a different fraction even for `factor = 5`. The [verified scope](#what-is-guaranteed-today) distinguishes working guarantees from the design below.

## Architecture decision

**A number passed between rules is a mathematical value.** A compact fraction is sufficient for `1 / 3`. For `log(5)`, the value must retain the operation and its exact operand. A later rule can then evaluate `exp` without trying to recover information from decimal digits. The same mechanism must support powers, roots and compositions of functions.

Use one numeric model in verified Core. Keep the existing rational, quadratic and biquadratic arithmetic as efficient representations and decision procedures. Add a shared, immutable graph of exact numeric operations for values that those forms cannot express economically. Adding an operation should require a domain rule, a mathematical meaning and proofs for its consumers. It should not require another family of heap cells, key types and SDK representations.

The diagram shows the proposed flow for `data factor: number`, `rule rate: log factor` and `rule recovered: exp rate` with `factor = 5`.

```text
Authored reads                     Exact numeric values
factor                             n0 = 5
rate       → factor                n1 = log(n0)
recovered  → rate                  n0 = 5

Optional preview of n1             ≈ 1.6094379124341003746007593332
```

The result can reuse the fraction while the explanation still shows both operations. Evaluating with explanations disabled must give the same answer. The inverse works for a literal, a named rule, a forwarded argument and a selected list element because each carries the value. No consumer searches for a matching source expression, consults an explanation or guesses from a rounded value.

### Representation and lifetime

- In the [Lean value model](engine/verification/lean/Specification/Ir/Values.lean), give exact expressions a real denotation and specify their validity independently of heap IDs. Keep the distinction between plain numbers, ratios and measured magnitudes. Type, dimension and unit rules apply before simplification.
- In the [Core heap](engine/src/core/eval/heap.rs), keep the rational fast path. A general numeric node stores a closed operation tag, its ordered operand handles and any exact parameters. Children already exist in the same execution. Reusing an existing node requires matching the entire structural key, including parameters. Hash collisions must be checked.
- Share values within one execution. Never use an offset from one heap in another. Prove that heap growth, memo reuse, renaming, replay and copying preserve denotation. When a result outlives its execution, retain its backing storage or export its reachable nodes once with local references. Do not retain request data in a reusable plan.
- Numeric nodes contain no rule names, row identities, source spans or read lists. Those belong to the existing evaluation and explanation machinery. Equal values from different rows can share storage while retaining independent inputs, violations and explanations.
- Keep the [compiler](engine/src/compiler/lower.rs) responsible for lowering authored operations. The runtime, CLI and SDKs may request a preview and render it. All numerical evaluation, simplification and certification stay in Core.

### How an operation runs

1. Evaluate exactly the operands the language demands, in order. Preserve existing behavior for untaken branches, missing data and violations. A rewrite cannot erase a required read.
2. Check types, dimensions and mathematical domains. Reject a known invalid input with its existing requirement and subject. A required sign, zero or domain decision that cannot be certified yields `precisionNotEnough`.
3. Try the applicable exact operation and proved reductions in a deterministic order. Reuse an existing operand when justified. For example, `exp(log(x))` returns the original positive `x` only after a successful logarithm. `log(exp(x))` needs a separately proved rule. An explicit rounding step between the two breaks the identity.
4. If optional reduction runs out of work or a specialized form cannot represent an otherwise supported result, retain the exact operation on its operands. Reserve space for this outcome before attempting optional work. A mandatory fraction limit, such as the 32,768-bit limit on a required rational result, still yields `beyondExact`. Do not defer an operation to evade that contract.
5. Produce digits only for a requested preview or an operation whose semantics require a rounded value. Explicit rounding returns a new mathematical value. A preview is optional and cannot change subsequent computation.

For an exact `log` node, the domain check is mandatory and computing its decimal preview is optional. This changes the [current primitive contract](engine/verification/lean/Specification/Ir/Primitives.lean), where a failed approximation can prevent a value. Preserve failures of required decisions and all input violations. Establish the new rule in Lean before changing the Rust return path. Record which operations remain approximation-only during implementation. Never silently treat their output as an exact expression for the original function.

### Equality, ordering and hashing

Structural identity is sufficient evidence of equality for valid values of the same kind. Different structures can denote the same number. Use exact arithmetic and proved identities first, then certified enclosures of the whole expression with a bounded refinement schedule. Disjoint intervals can prove order. Overlap alone cannot prove equality. For rounding, certify that the entire enclosure selects a single result under the specified tie rule, or prove the boundary case exactly.

The [ordering helpers](engine/src/core/eval/orders.rs) and [list operators](engine/src/core/eval/lists.rs) rely on a total order for valid keys. A general expression introduces a third possibility when the required relation cannot be decided. Model that case explicitly in [Lean](engine/verification/lean/Specification/Ir/Rules.lean) and Rust before such values can reach these operators.

| Consumer | Required behavior |
|---|---|
| Comparisons, branches, ranges and membership | Propagate an undecided required comparison as a precision violation. Never turn it into false, equal or an unswapped range. |
| Sorting, minimum and maximum | Preserve stable tie behavior. Establish the specified order or return the violation without a partial result. |
| Unique, index, lookup and range conflicts | Equal mathematical keys must meet even if represented differently. A failed comparison cannot become a miss, duplicate or conflict. |
| Unit scales and conversions | Certify positivity, dimensional compatibility and required division checks. Preserve the exact magnitude through conversion. |

Keep structural hashes private to interning. For user keys, retain the current fast index where equal values provably hash alike. For mixed representations, use a common certified key where available. Otherwise use a deterministic candidate search that includes every potentially equal key. Bound its worst case and test adversarial collisions before enabling it. An unresolved comparison matters only when necessary to determine the specified answer. Define the decision order in the specification so cache hits, traversal order and hash layout cannot change whether a result is available.

### Termination and storage

- Follow the [joint execution contract](REMOVE_LIMITS_PLAN.md#1-the-theorem). Keep the 32,768-bit exact-number rule and its defined violation. A host resource failure has a separate machine-level cause. Neither permits substituting a rounded value.
- Prove termination from the finite graph, earlier operands and decreasing rewrite measures. Use iterative traversal and memoize by node and requested precision. Prove sharing, index validity, preservation across heap growth and safe export. Count work for the actual graph without imposing a maximum graph size.
- Preserve the existing verified entry points during the transition. Add no new arithmetic obligation based on planner headroom. Connect every required allocation and index calculation to the common checked machine operations, including temporary buffers and the unreduced result. Prove completion when the input fits and resources suffice.
- Test a chain `xₙ₊₁ = xₙ + xₙ` with an unreduced symbolic input. The number of stored nodes and edges and the structured export must grow at most linearly in the number of rules. Measure coefficient growth, arithmetic cost and preview cost separately.

## Public contract to deliver

Treat preservation, simplification and decision as three separate guarantees.

| Guarantee | Required behavior | Limit |
|---|---|---|
| Preserve an exact value | Carry the exact fraction or symbolic expression through subsequent computations, rule boundaries and explanations. | Applies to operations documented as exact, within their mathematical domain and exact-number limits. An explicitly requested rounding operation changes the value. A display preview never does. |
| Simplify a value | Apply each documented identity when its domain and resource conditions hold. Preserve required reads and violations. | Equivalent expressions need not have the same representation. An unreduced expression can still be exact. |
| Decide a question | Every returned equality, ordering or rounding decision must be mathematically correct. | If the available proof or numerical bounds cannot settle a required decision, return `precisionNotEnough`. An unavailable optional preview leaves the exact value intact. |

For example, `√2 > 1.4142135623730950488016887242` must be true even though the two previews agree. Overlapping bounds prove neither equality nor inequality. The same rule applies to comparisons inside sorting, ranges, uniqueness and keyed lookup. A failed simplification alone is never evidence that two values differ.

Decimal previews use the nearest multiple of `10⁻²⁸`, with ties toward positive infinity as specified by [`rounded`](engine/verification/lean/Specification/Ir/Primitives.lean). An explicit `round` uses the requested step and breaks ties away from zero. At `−5 × 10⁻²⁹` the preview therefore shows zero, while rounding to a step of `10⁻²⁸` produces `−10⁻²⁸`. A scaled preview applies the scale to the exact value before selecting digits.

### Target behavior by operation

| Operation family | Exact result | What must be established |
|---|---|---|
| Add, subtract, multiply, divide, absolute value, number and ratio conversion | Reduced fraction, specialized form or exact application to operands | Dimension and kind rules, a nonzero divisor and any required sign decision. Preserve the existing rational limits. |
| Square roots and powers | An exact root or power, reduced where proved | Real domain, exponent restrictions and dimensions. Cover `√2 × √8 = 4`, `(√2 + √3) × (√2 − √3) = −1` and `∛2 × ∛4 = 2` separately. |
| Logarithm and exponential | A function applied to its exact argument, or a proved reduction | `exp(log(x)) = x` for positive exact `x` and `log(exp(x)) = x` for supported real `x`. An intermediate result need not have a decimal preview. |
| Trigonometric functions and their inverses | An exact application or a proved special value | Domain, poles and principal branch. For example, `asin(sin(x))` cannot return `x` unconditionally. |
| Modulo, explicit round, floor and ceiling | The result specified by the operator, including the requested step | Divisor or step checks, quotient boundaries, sign and tie policy. These operations are part of evaluation even if no preview is requested. |
| Relational operators and equality | A Boolean when certified | An unresolved required decision yields a violation. No approximate equality tolerance is introduced. |

The operation set is finite. A general representation makes it possible to keep combinations of supported operations exact without promising a complete algebra system or a decision procedure for all real equalities.

Before advertising an operation or identity as guaranteed, document its input domain, exact or approximate result, resource limits and failure behavior. Require a Lean proof linked to the extracted Rust implementation and public evaluator tests covering success, domain violations and applicable limits. For approximation-only operations, state the certified error or rounding guarantee explicitly. No guarantee of exact recovery applies after information has been discarded.

## Explanation contract

Show the authored calculation and the exact value of each evaluated step. When a decimal approximation is requested, display it alongside the exact value with `≈`. Use `=` only for equality. Keep explanation construction on demand.

```lemma
spec reconstruction

data amount: number

rule x:
  sqrt amount + 2

rule y:
  sqrt amount

rule z:
  (x - 2) * y
```

With `amount` supplied as `2`, the explanation should convey the following information.

```text
z = 2
  (x - 2) * y
    x - 2 = √2 ≈ 1.4142135623730950488016887242
      x = 2 + √2 ≈ 3.4142135623730950488016887242
        sqrt amount = √2 ≈ 1.4142135623730950488016887242
          amount = 2
        2
      2
    y = √2 ≈ 1.4142135623730950488016887242
      sqrt amount = √2 ≈ 1.4142135623730950488016887242
        amount = 2
```

The example illustrates a rendering. The explanation graph may share evaluated steps. Keep both operand references, their order, instance and row identities, and the original source locations. Sharing a normalized number must never merge distinct evaluation steps. Do not insert algebraic rewrites into the graph as if the user wrote them.

- Keep exact rationals accessible as fractions. For example, show `1/3` exactly even when a decimal preview is requested.
- Expose exact symbolic values and optional approximations separately in structured results. Consumers must be able to tell which is which without parsing display text. A decimal preview of an exact value never becomes an input to a later rule.
- Use the existing 28-decimal-place rounding policy for previews. Certify the rounding of the whole value. If rounding cannot be certified within the budget, keep the exact value and make the unavailable preview explicit.
- If an operation yields only a certified approximation, label it accordingly. Never present it as an exact symbolic result. Preserve violations and their original subjects and requirements.
- Bound rendering work for shared expressions. Reuse references instead of expanding a shared graph into an exponentially large tree.

## Implementation sequence

Use the [joint milestones](REMOVE_LIMITS_PLAN.md#joint-milestones) for sequencing. Finish stages 1 and 2 below, then checkpoint the verified foundation. Keep the evaluator changes, tests and proof adaptations together while the execution contract, recursive row semantics and removal of size-based admission are implemented. Integrate stages 3 through 6 against that contract. Each stage must keep the existing public theorems buildable. Introduce the model and prove its laws before switching the public evaluator. Do not expose a new value through a producer until every consumer can handle it. Keep a single Rust implementation in the extraction harness.

1. **Specify the shared model.** Inventory every numeric [primitive](engine/src/core/primitives.rs) and consumer. For each, record its domain, mathematical result, required decisions, reduction guarantees, limit behavior and preview policy. Separate precision for previews from precision for required decisions. Specify the change to ordering, equality and key matching. Prove agreement with the existing rational and radical results on their supported domains.
2. **Prove representation and cost.** Define the heap refinement for a finite acyclic graph, then implement the matching Core storage. Prove validity, preservation across heap extensions, safe interning and copying, and termination on finite graphs. Demonstrate sharing and stable IDs within an execution. Keep independent requests isolated.
3. **Prepare consumers.** Implement certified comparison and rounding, violation propagation, unit operations, ordered ranges, stable sorting and [keyed access](engine/src/core/eval/keyed.rs). Cover evaluation, abstract steps, query, must, replay and explanation. Check that the same decision on the same inputs is independent of request history and preview requests. Include the structured output and preview APIs in this stage.
4. **Enable logarithms and exponentials together.** Start with positive exact rational inputs to `log`. Preserve the exact argument on a general operation node. Prove both inverse rules on their documented domains, including across named rules. Cover `exp(log(x)) + 0`, `log(exp(x))`, two distinct rates with the same preview, and an intervening operation that prevents cancellation. Verify ordinary subsequent arithmetic such as `exp(log(1.04) * 28 / 365)`. Require successful end-to-end checks before claiming support.
5. **Extend the operation set.** Apply the same node, domain and decision rules to rational powers, higher roots, mixed radicals, trigonometric and inverse trigonometric functions. Establish each identity separately. Cover `∛2 × ∛4 = 2` and an expression with three independent square roots. Respect the [real power and domain conventions](engine/verification/lean/Specification/Ir/Primitives.lean), including negative bases, zero and fractional exponents. Prove the relevant principal-value restrictions before introducing trigonometric inverse reductions.
6. **Verify the complete path.** Regenerate Charon/Aeneas output from Core. Run the full verification gate and audit assumptions. Recheck [answering, query, must and explanations](engine/verification/lean/Proofs/Theorems.lean) against the new semantics. Verify native and wasm32 behavior, source and artifact execution, CLI and SDK serialization, and benchmarks. Publish a guarantee only for the checked domain and layers.

## Acceptance checks

### Values and decisions

- [x] For both literal and supplied inputs, the reconstruction rule returns the original nonnegative fraction when the documented intermediate bounds hold. For `2`, the tests check both symbolic intermediates and both decimal previews.
- [ ] The [nested exponential](engine/tests/explanation_complete_narration.rs) returns exactly `5` and retains both authored calls. The [cross-rule cases](engine/tests/transitive_normalization.rs) recover `1 + 10⁻³⁰` and `1 + 10⁻³¹` separately. A plain `exp 0` remains `1`. Reversing evaluation order and repeating in independent rows produces the same results.
- [ ] Missing, zero and negative arguments to `log` keep their requirements and subjects. Untaken branches introduce no reads. Explicitly rounding `log(1 + 10⁻³⁰)` to zero before `exp` produces one. Merely requesting its preview preserves the original exact result.
- [ ] Equal expressions with different structures work as keys. Distinct expressions with matching previews remain distinguishable. Test near ties, exact ties, overlapping ranges, symmetric comparisons, transitivity, stable sorting, uniqueness, index conflicts and lookup misses. Exercise the undecided path deliberately.
- [ ] The [arithmetic](engine/tests/math_ops.rs), [decimal storage](engine/tests/decimal_storage_pipeline.rs), [strict semantics](engine/tests/normalization_strict_semantics.rs) and unit conversion cases validate values, exact components and violations independently of display strings.

### Explanation, portability and resources

- [x] Verify operand order and rule references in [explanations](engine/tests/explanation_provenance_oracles.rs), including across spec instances and repeated rows. Compare results, ordered violation sources and dependency answers before and after explanation and preview requests.
- [ ] Structured output is lossless and grows linearly with reachable nodes and edges plus their payloads. A reader can distinguish a fraction, a symbolic value, an unavailable preview and an explicitly approximate result. No process-local heap IDs escape. Source and portable artifacts produce equivalent results under the same arithmetic semantics. Review artifact versioning before changing those semantics.
- [ ] The [shipping allocation regression](engine/tests/eval_allocations.rs) keeps its existing threshold. Measure time, allocations and bytes for rational, symbolic and shared-expression workloads, with evaluation, explanation and previews measured separately. Include adversarial cases near the coefficient and refinement limits.
- [ ] The verified Rust evaluator, explanation and query theorems use the new specification without additional caller assumptions. Check termination, safety, witnessed resource failures, completion and axiom reports. Record which public interfaces remain covered by integration tests rather than formal refinement.

## What is guaranteed today

### Numeric graph model

The [Core store](engine/src/core/eval/numeric.rs) interns a graph of numeric operations. Each leaf refers to an existing numeric heap cell. A rational power stores its exact exponent by heap ID. Every lookup checks the full structural key, including operand order. The [Lean model](engine/verification/lean/Specification/Ir/NumericGraph.lean) assigns each valid graph one sequence of real magnitudes.

The [storage proof](engine/verification/lean/Proofs/Heap/NumericMeaning.lean) connects the extracted Rust operations to those magnitudes. Given valid operands, a successful domain check and space for a fresh node, an insertion preserves every earlier handle. Repeating an existing node leaves the store unchanged. A compatible heap extension preserves all meanings, including fractions, ratios, measured amounts and the two specialized radical forms. Both inverse lookups recover the original operand. In particular, two logarithms whose 28-place previews both equal zero retain separate handles and each recovers its own input.

For a chain of `n` shared doublings, the extracted calls store at most `n` additional nodes and the result denotes `2ⁿ × x`. The [space proof](engine/verification/lean/Proofs/Heap/NumericRoom.lean) charges at most one leaf per heap cell and one index entry per node. The index has at most the larger of 16 slots and four times the node count. Its three vector bounds cover 32-bit and 64-bit targets under the layout and growth assumptions.

The [recording proof](engine/verification/lean/Proofs/Heap/NumericRecord.lean) covers the extracted write, including both direct inverse reductions. Any prefix can be replayed in source order using destination handles. Given space for at most one new node per source node and destination cells representing the same leaves and rational exponents, the recorded handles preserve every copied magnitude.

Under current size-based admission, [numericCapacity](engine/verification/lean/Proofs/Theorems.lean) allows one checked graph write per completed memo entry for `eval`, `sweep` and `total`. At every prefix, a fresh write fits before insertion. The bound uses the admitted maximum of 33,554,431 entries and the target word size for the index. A first use can also introduce a leaf before the operation. For a heap whose cell vector fits the target, distinct leaves use the heap cell count, leaving one operation per entry. Given the memo representation, that allowance and the domain check, recording either inverse pair on a rational returns its original heap cell. A separate bound avoids counting operations by entry. If every stored operation has a result cell bearing its handle and no leaf is an operation cell, the graph has at most as many nodes as heap cells. The cell vector allowance then covers the next graph insertion. The evaluator still needs to establish the cell correspondence or produce the schedule, account for operations with multiple intermediate results and cover the abstract query passes. Cross-execution copying and structured export still need implementations.

The [enclosure proofs](engine/verification/lean/Proofs/Math/NumericBounds.lean) convert the existing Rust logarithm and exponential error bounds to rational intervals before decimal rounding. The intervals at Core’s working precision distinguish the logarithms of `1 + 10⁻³¹` and `1 + 10⁻³⁰`. A scaled logarithm followed by an exponential can be rounded from certified endpoint bounds without rounding the logarithm first. For a chain of rational multiplications and divisions of a logarithm, the graph proof identifies the final exponential with a real power of the original positive input. A common logarithm or exponential preserves operand ordering. Equal endpoint results certify floor, ceiling and explicit nearest rounding at a positive step, including ties away from zero. These are mathematical proofs. The Rust consumers still need to establish the hypotheses for their actual calls. General interval construction, decisions for all consumers and public evaluation of these graphs remain open.

### Public evaluator

The [public Core evaluator](engine/verification/lean/Proofs/Theorems.lean) preserves a rational or symbolic square root across named rule reads. The theorem `exact_reconstruction` covers an admitted program with `x = √d + a`, `y = √d` and a root `z = (x − a) × y`. For a nonnegative literal or supplied fraction `d` and a rational offset `a` within the exact limit, `z` returns the original fraction. When the root is rational, the root and its sum with the offset must also fit. The explanation returns that same result and reads the subtraction and `y` in order.

The [proof](engine/verification/lean/Proofs/ExactEvaluation.lean) starts at Core expressions. [Engine tests](engine/tests/transitive_normalization.rs) exercise source lowering, data mapping, previews and the serialized explanation. Those layers are outside this theorem.

The [primitive specification](engine/verification/lean/Specification/Ir/Primitives.lean) still permits rounded results for transcendental operations. For example, `exp(log(5)) + 0` yields `4.9999999999999999999999999999`. The logarithm has already been rounded when the exponential reads it. Exact cancellation requires preserving the original argument and proving the inverse identity on its domain.

The [logarithm proof](engine/verification/lean/Proofs/Math/Logarithm.lean) shows why the rounded value cannot identify the original argument. Both `1 + 10⁻³⁰` and `1 + 10⁻³¹` give a logarithm preview of zero. No function of that preview alone can reconstruct both inputs. A plain `exp 0` must still return one.

The [read proof](engine/verification/lean/Proofs/LogarithmRead.lean) identifies the original positive argument in the evaluated answer, including through chains of named rules in their defining frames. It proves that the argument is available. The exponential primitive still receives only the rounded operand. The inverse identity remains open in the public evaluator.

In the staged evaluator, Lean checks the two extracted calls in sequence. For every valid positive fraction with space for the writes, the logarithm produces an operand for the exponential, and the exponential recovers the original real value. This includes fractions whose logarithms display as zero. The same proof applies to other positive operands when the sign is certified. The proof concerns the arithmetic calls. Integration still has to show that rule evaluation, memo storage, copying, explanations and export preserve those operands and that execution accounts for the required resources.

The staged proofs also cover inverse trigonometric operations, rational and real powers, multiplication and the intermediate expression for stepped rounding and modulo. For real powers of negative bases, a failed sign or rationality decision cannot by itself justify a domain violation. For unmeasured numeric operands, the extracted dispatcher checks the step sign before it rounds. A nonpositive step reports the original step operand. An unresolved sign produces a precision violation with both operand IDs. Lean also checks the five comparisons against real order whenever the evaluator can certify an order.

The positive logarithm and exponential round trip reaches both extracted primitive calls in arbitrary frames and contexts. Its exact handle survives any intervening heap extension that preserves the numeric graph as a prefix.

In the staged evaluator, applying a ratio or a dimension to a graph handle or a fraction preserves its magnitude. Changing a radical's dimension preserves its stored coefficients. The measured operand loop reads the original graph node and reconstructs its type separately, even after compatible heap growth. For a graph scalar and a dimensioned single or paired radical, the extracted primitive and planner agree on multiplication and division in either order. The proof covers the nonzero dimension, its inverse for a scalar divided by a quantity, and the original operand IDs on precision failure. It assumes the 64-bit platform, representable exponents, a valid graph and sufficient room for this primitive.

A successful staged scalar arithmetic result preserves the earlier expression nodes and the heap invariant. Lean derives preservation of their mathematical values from the actual stored nodes and cells. A later exponential can recover the original positive input of a logarithm across such an intervening operation. Existing comparisons, sorting decisions and keyed lookup modes remain valid. Keys containing expression handles, including range endpoints, require direct comparison. The index builder records that choice on insertion.

The staged logarithm, exponential, scalar addition, subtraction, multiplication, division and comparison proofs reach the stored violation. The subject belongs to the calling frame. A logarithm of a known nonpositive number reports a domain violation and a known zero divisor reports division by zero. An unresolved sign or comparison retains the original arguments in order in the precision requirement. The stored graph is unchanged on these failure paths.

For a range with at least one symbolic endpoint, the staged proof covers both a rule and a supplied range after their endpoint reads succeed. With a valid expression graph and space for the result, the evaluator stores the two original IDs in certified order or reports a precision violation at the caller with both original IDs in input order. The proof preserves the exact magnitudes and both unit walks’ reads. Replaying a range in a compatible heap preserves its result.

The machine still needs to carry these guarantees across every intervening rule. The complete measured dispatch, explanations and public export remain open.

### Specialized arithmetic and storage

The [extracted Rust arithmetic proofs](engine/verification/lean/Proofs/Math/LinkQuadratic.lean) cover a narrower interface. For valid rational inputs, the [quadratic operations](engine/src/core/math/quadratic.rs) represent `a + b√d` for nonnegative rational `d`.

- For every admitted `d ≥ 0` and rational offset `a` within the exact limit, the sequence `((√d + a) − a) × √d` succeeds and returns the original Rust fraction with zero radical coefficient. A negative radicand is rejected.
- Addition, subtraction and multiplication use a common radicand. The proofs specify which coefficients and intermediate products must fit. Each reduced numerator magnitude and denominator is limited to 32,768 bits. Even a small final value can have products that exceed this limit.
- Comparisons work across different radicands. Every returned Boolean agrees with real-number ordering. Two successful comparisons in opposite directions decide equality. Insufficient workspace can leave a comparison undecided. Two successful comparisons at the rounding boundaries can certify a proposed preview. This does not guarantee that a preview can always be produced.
- The [change of basis proof](engine/verification/lean/Proofs/Math/QuadraticBasis.lean) covers rewriting a nonzero radical in another positive basis when the reduced ratio fits, has a rational square root and the rescaled coefficient fits. It also covers rational terms and zero radicands. The extracted operations reduce `√8 × √2` to the rational `4` by first expressing `√8` as `2√2`.

The [two-root operations](engine/src/core/math/biquadratic.rs) store four rational coefficients for `1`, `√d`, `√e` and `√d × √e`. The [Rust refinement proofs](engine/verification/lean/Proofs/Math/Biquadratic.lean) cover both the cancellation and retention of mixed terms.

- For admitted nonnegative rational `d` and `e`, both `√d + √e` and `√d − √e` are representable. Their product reduces to the rational `d − e` exactly when that reduced difference fits. This includes `(√2 + √3) × (√2 − √3) = −1`.
- Squaring `√2 + √3` retains the mixed term, giving `5 + 2√2√3`. General multiplication requires the same ordered pair of radicands and enough room for every intermediate coefficient. The reduction only drops the second root when its radicand or both components of its coefficient are zero.
- This representation gives no general guarantee for expressions containing three or more independent roots. The arithmetic proofs alone do not establish preservation across public rule evaluations.

The [Core storage operations](engine/src/core/eval/exact.rs) intern the rational components in the evaluation heap. The [storage proofs](engine/verification/lean/Proofs/Heap/Exact.lean) require a well-formed heap and valid components. A single-root write needs four free indices and adds at most three cells. A two-root write needs seven free indices and adds at most six cells. Existing components can be shared. Reading from the same heap after any extension returns the original Rust structure exactly.

The storage proof follows both `√d + a` and `√d` through later heap writes and recovers the original fraction `d` with zero radical coefficient.

The [square-root classifier](engine/src/core/math/quadratic.rs) is shared by the evaluator’s [numerical preview](engine/src/core/math/approximate.rs) and exact changes of basis. The [classification proof](engine/verification/lean/Proofs/Math/ApproximateElementary.lean) covers every valid rational input. Negative inputs yield `OutsideDomain`. If both parts of the reduced fraction are squares, the result is their exact rational root. Otherwise the classifier retains the original numerator and denominator as the radicand. No digits are rounded during classification.

The [heap proof](engine/verification/lean/Proofs/Heap/ExactRoot.lean) connects this decision to the stored input. Every successful preview of an irrational root is the nearest multiple of `10⁻²⁸` and differs from the root. This matters even at zero. For instance, the positive square root of `1 / 2^32767` has a zero preview. Subsequent exact arithmetic uses the stored radical even when its decimal preview is zero.

### Traversal and interval storage

The [traversal model](engine/verification/lean/Proofs/Math/NumericTraversal.lean) visits operands before their parent. For a graph of `n` nodes, the number of steps already taken plus the remaining stack length never exceeds `1 + 3n`. The traversal can finish within that budget from any valid prefix. Its completed set contains precisely the nodes reachable from the requested result.

The [interval cache proof](engine/verification/lean/Proofs/Heap/NumericCache.lean) connects this model to the extracted key table. If each interval inserted encloses its node’s exact value, every operand lookup at the parent’s finish step succeeds and the final vector entry encloses the requested result. The [storage and decision proofs](engine/verification/lean/Proofs/Heap/NumericDecisions.lean) also cover stack encoding, the query space bounds for a graph backed by heap cells, and exact export of reachable nodes. Connecting each step of the extracted evaluator to these invariants remains necessary.
