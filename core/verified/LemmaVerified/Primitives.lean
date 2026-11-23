import LemmaVerified.Table
import LemmaVerified.Numbers
import LemmaVerified.Planning

/-! The primitives (`core/src/primitives.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs Rules

/-- 8: `apply` on values of the kinds the operator takes. -/
theorem apply_spec (U : Universe) (op : Operator) (vs : Slice Value) {ts : List Ty} {T : Ty}
    (hv : List.Forall₂ ValueIs vs.val ts) (hr : Row op ts T) :
    primitives.apply op vs ⦃ o => WfOutcome U o ∧ OutcomeIs o T ∧
      Rules.apply op (vs.val.map val) = some (out o) ⦄ := by
  sorry

end Lemma.Proofs
