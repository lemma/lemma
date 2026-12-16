# Exact arithmetic and explanations

Preserve exact mathematical values across rule boundaries, including calculations that depend on supplied data. Keep arithmetic in the verified Core. The compiler lowers the expressions the user wrote. The runtime and SDKs expose the resulting values without recomputing them.

## Explanation contract

Show the authored calculation and the exact value of each evaluated step. When a decimal approximation is requested, display it alongside the exact value with `≈`. Use `=` only for equality. Keep explanation construction on demand.

```lemma
spec reconstruction
data amount: number
rule x: sqrt amount + 2
rule y: sqrt amount
rule z: (x - 2) * y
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

1. **Specify the number model in Lean.** Define the mathematical meaning of rational and symbolic values, the supported exact operations and the limits on computation. Specify equality, ordering, hashing, rounding and the treatment of undecidable comparisons before changing Rust. Keep exact rational arithmetic and its existing size limits.
2. **Preserve symbolic values in Core.** Keep the rational fast path. Intern immutable, acyclic numerical expressions separately from evaluation provenance. Carry them through memoization, calls, rows, lists and unit conversions. Account for node growth, temporary buffers and rendering on both native and wasm32 targets.
3. **Normalize within a fixed budget.** Combine rational coefficients, collect and cancel like terms, simplify radicals and powers, and recognize valid inverse identities. Start with the reconstruction fixture, then cover `sqrt(2) * sqrt(8)`, `(sqrt(2) + sqrt(3)) * (sqrt(2) - sqrt(3))` and `exp(log(5))`. Keep a shared exact expression when normalization cannot reduce it further. Preserve required reads, domain checks and violations before applying identities.
4. **Certify decisions.** Use exact comparisons where available and bounded refinement of enclosures otherwise. Overlapping intervals alone never establish equality. Return the existing `precisionNotEnough` violation when a required numerical decision cannot be certified. Test comparisons, thresholds, ranges, rounding, sorting, uniqueness and keyed lookup together.
5. **Expose the values.** Connect the same evaluated value to results and explanation steps in the Rust API, CLI and SDKs. Define the structured encoding and check it across consumers. Keep decimal rendering optional and independent of evaluation.
6. **Verify and measure.** Update the Lean specification and Rust refinement proofs together. Prove the supported identities, certified rounding and comparison decisions, preservation of evaluation dependencies, and agreement between explanations and results. Check termination and storage bounds. Regenerate the translation, run the verification gate and compare native and wasm32 results. Benchmark rational workloads and adversarial shared expressions.

## Acceptance checks

- [ ] With both literal and supplied inputs, `z` equals the original nonnegative amount exactly whenever the intermediate operations are within the supported bounds. For `2`, check the exact rational result, both symbolic intermediates and both decimal previews.
- [ ] The multiplication still reads the subtraction and `y`. The subtraction still reads `x` and the literal. Check step identities and values directly, including across spec instances and repeated rows.
- [ ] An omitted amount retains the missing-input requirement. A negative amount retains the square-root domain violation. Neither case simplifies to a value. Untaken branches introduce no reads.
- [ ] Reading the result before and after requesting explanations, with previews enabled and disabled, gives identical values, violations and dependency answers.
- [ ] A threshold comparison uses the internal mathematical value even when two distinct values have the same displayed decimal. A comparison that exhausts its decision budget never guesses.
- [ ] The existing [arithmetic](engine/tests/math_ops.rs), [cross-rule](engine/tests/transitive_normalization.rs), [provenance](engine/tests/explanation_provenance_oracles.rs) and [narration](engine/tests/explanation_complete_narration.rs) regressions pass. Extend [decimal storage tests](engine/tests/decimal_storage_pipeline.rs) to check the exact symbolic value and the independently certified preview.
- [ ] Rational-only workloads retain their allocation profile. Sharing repeated subexpressions keeps evaluation and explanation storage within the admitted bounds.
