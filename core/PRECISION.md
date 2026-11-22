# Plan: deterministic approximate arithmetic

Status: planned, not started. Scope: `core/` only. `engine/` is not touched: it is deleted once the specifications are complete.

## Requirements

1. Same spec and same data give the same number on every platform, build and dependency version.
2. The approximate result of a primitive is defined by Lemma (`CORE.md` 8 and the Lean model), not by the internals or the version of a third-party library.
3. Every approximate result is the correctly rounded value at 28 decimal digits, or a `computation` veto. Nothing in between.
4. The veto boundary is stated in the specification. It is not a side effect of a library's range.

## Current state (`core/src`)

- Exact `+`, `-`, `*`, `/`, `mod` and integer `^` are exact in ℚ (`rational.rs`, `rational_operation`). A result whose numerator or denominator exceeds `MAX_RATIONAL_BITS` (2^15 bits) vetoes.
- `^` with a result that is not rational falls back to `rust_decimal` (`rational_operation_with_fallback`, `approximate_rational_operation`): both operands become `Decimal` (28 digits, about 7.9e28 at most), the library computes `sqrt` or `checked_powd`, and the result becomes ℚ again.
- Consequences: the digits depend on the pinned `rust_decimal` version; the veto boundary is `Decimal` overflow, narrower than the 2^15-bit limit; operands are rounded to 28 digits before the power; the tests only check agreement to about 1e-27.
- `sqrt`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `log` and `exp` are listed in `CORE.md` 8 but have no `Op` in `term.rs`; `elaborate.rs` has a `todo!` for them.
- Lean: scalars are abstract. `PrimSound`, `PrimFlat` and `Prim.Ordered` are hypotheses; no primitive is translated yet (`VERIFIED.md`, proof 4). `Oracle.lean` implements `+`, `-`, `*`, `/` and comparisons over exact rationals for numbers only.

## Steps

1. Specify the approximation in `CORE.md` 8 as a function on ℚ: fixed algorithm in rational and big-integer arithmetic, fixed result scale (28 decimal digits), fixed rounding rule (correct rounding, an exact half away from zero as `round` does), stated domain and veto conditions.
2. State the veto boundary as the 2^15-bit limit on the exact operands and result, so the approximate path never vetoes earlier than exact arithmetic.
3. Implement it in `core/src` on `RationalInteger` and `BigInt`. Remove `rust_decimal` from the evaluation path; it may stay for literal parsing and output.
4. Golden values: a fixed table of inputs and exact outputs, checked by Rust tests and by the Lean oracle. Include the boundaries: exactly representable results, ties, operands beyond `Decimal` range, the bit limit, negative bases.
5. Model the function in Lean as a primitive that meets `PrimSound`, and extend `Oracle.lean` to `mod`, `^` and rounding. Determinism then follows from it being a function.
6. Specify the same way, then implement, `sqrt`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `log` and `exp`, and replace the `todo!` in `elaborate.rs`.

## Sequencing

Belongs with proof 4 of `VERIFIED.md` (primitives). Start after the checker and evaluator proofs that are in progress. Steps 1 and 2 can be written earlier: they only touch `CORE.md`.

## Decision (confirmed)

Correct rounding at 28 digits is the contract. Rejected alternative: taking `rust_decimal`'s current results as the specification and pinning the crate. It is cheaper but leaves the contract undefined in Lean, ties results to a crate version, and keeps the veto boundary at `Decimal` overflow.
