module
public import Proofs.Steps.GivenAt

/-! The parts of the proof that `instance_at` is sound (it gives an instance that
`InstanceAt` finds in the memo, whenever it ends): partial correctness of loops, and the functions
that the loop calls, for a cell that is known to stand for a value. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem gv_sub1 (x : Usize) (h : 1 ≤ x.val) :
    ∃ z, x - 1#usize = ok z ∧ z.val = x.val - 1 := by
  have : x - 1#usize ⦃ z => z.val = x.val - 1 ⦄ := by
    step as ⟨z, hz⟩
    simpa using hz
  exact s1_spec_exists this

theorem gv_push_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  have : alloc.vec.Vec.push v x ⦃ w => w.val = v.val ++ [x] ⦄ := by
    step as ⟨w, hw⟩
    simpa using hw
  exact s1_spec_exists this

end Lemma.Link
