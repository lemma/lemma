module
public import Proofs.Math.Basic

/-! The vector with one more element (`core/ir/src/math/vectors.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

@[step]
theorem pushed_spec {α : Type} (v : alloc.vec.Vec α) (a : α) (h : v.val.length < Usize.max) :
    math.vectors.pushed v a ⦃ r => r.val = v.val ++ [a] ⦄ := by
  unfold math.vectors.pushed
  step as ⟨r, hr⟩
  exact hr

end Lemma.Proofs
