import Aeneas

/-! Facts about the Aeneas library used throughout. -/

open Aeneas Aeneas.Std Result WP

namespace Lemma.Proofs

theorem spec_imp_exists {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) :
    ∃ v, x = ok v ∧ P v := by
  cases hx : x <;> simp_all

@[simp] theorem deref_val {T : Type} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

/-- An index of a vector is a `Usize`. -/
theorem exists_index {T : Type} (v : alloc.vec.Vec T) {n : Nat} (h : n < v.val.length) :
    ∃ u : Usize, u.val = n := by
  have hm : v.val.length ≤ Usize.max := v.property
  exact ⟨UScalar.ofNatCore n (by scalar_tac), by simp⟩

end Lemma.Proofs
