module
public import Proofs.Math.LinkExact
public import Proofs.Math.LinkApproximate
public import Proofs.Math.Vectors

/-! The link of `engine/src/core/math` to the exact numbers of `Specification.Ir.Primitives`,
in two files.

`Proofs/Math/LinkExact.lean`: `Rational.toQ`, `Rational.Valid`, and for valid operands every
function of `math::rationals` returns, with the exact result when it fits and `TooLarge` when it
does not (`rationals_add_ok`, ..., `rationals_power_ok`), and what `Exact.res` reads of it
(`Exact.Is.res`, `stepped_eq`, `divided_eq`).

`Proofs/Math/LinkApproximate.lean`: `δRust`, the `Precision` of the Rust, `faithful_δRust`, and for
every approximate function that it returns and what `Ir.approximate δRust` says
(`approximate_sqrt_ok`, ..., `approximate_power_ok`).

`Proofs.Math.Vectors.lean`: the specification of `math::vectors`. -/
