import LemmaVerified.Basic
import LemmaVerified.Rules

/-! Numbers within the limit of exact arithmetic (`core/src/rationals.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open Rules

@[step]
theorem is_exact_spec (r : rationals.Rational) :
    rationals.is_exact r ⦃ b => b = true ↔ Exact r ⦄ := by
  sorry

end Lemma.Proofs
