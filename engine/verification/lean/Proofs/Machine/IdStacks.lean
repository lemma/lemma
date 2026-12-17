module
public import Proofs.Machine.Stacks

/-! The stack of numbers (`engine/src/core/eval/stacks.rs`), as the stack of
places in `Stacks.lean`. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Lemma.Machine

/-- The numbers of the stack, the bottom first. -/
def idsOf (s : eval.stacks.IdStack) : List Usize := s.items.val.take s.top.val

/-- The items in use are among the items, and the vector holds at most `B` of them. -/
def IdStackOk (s : eval.stacks.IdStack) (B : Nat) : Prop :=
  s.top.val ≤ s.items.val.length ∧ s.items.val.length ≤ B

theorem idstack_new : eval.stacks.IdStack.new ⦃ s => idsOf s = [] ∧ s.top.val = 0 ∧
    s.items.val = [] ⦄ := by
  simp [eval.stacks.IdStack.new, idsOf, alloc.vec.Vec.new]

theorem idstack_is_empty (s : eval.stacks.IdStack) :
    eval.stacks.IdStack.is_empty s ⦃ b => b = decide (s.top.val = 0) ⦄ := by
  unfold eval.stacks.IdStack.is_empty
  simp [WP.spec_ok, UScalar.eq_equiv]

theorem idstack_pop (s : eval.stacks.IdStack) (B : Nat) (hok : IdStackOk s B)
    (hne : s.top.val ≠ 0) :
    eval.stacks.IdStack.pop s ⦃ r => IdStackOk r.2 B ∧ r.2.items = s.items ∧
      r.2.top.val + 1 = s.top.val ∧ idsOf s = idsOf r.2 ++ [r.1] ⦄ := by
  unfold eval.stacks.IdStack.pop
  step as ⟨i, hi⟩
  step as ⟨x, hx⟩
  simp only [idsOf]
  have hl : s.top.val ≤ s.items.val.length := hok.1
  have h2 : s.top.val = i.val + 1 := by omega
  refine ⟨⟨by simp only; omega, hok.2⟩, h2.symm, ?_⟩
  rw [h2, List.take_add_one, List.getElem?_eq_getElem (by omega), hx]
  simp

theorem idstack_push_fits (s : eval.stacks.IdStack) (B : Nat) (x : Usize)
    (hok : IdStackOk s B) (hlt : s.top.val < B) (hB : B ≤ Usize.max) :
    eval.stacks.IdStack.push s x ⦃ r => IdStackOk r B ∧ r.top.val = s.top.val + 1 ∧
      idsOf r = idsOf s ++ [x] ⦄ := by
  unfold eval.stacks.IdStack.push
  by_cases hc : s.top < alloc.vec.Vec.len s.items
  · have hc' : s.top.val < s.items.val.length := by simpa using hc
    simp only [hc, ite_true, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨y, h1, h2⟩
    obtain ⟨y1, y2⟩ := y
    dsimp only at h2 ⊢
    subst h2
    step as ⟨i, hi⟩
    have hv : (s.items.set s.top x).val = s.items.val.set s.top.val x := by simp
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [hv, List.length_set]; omega
    · simp only [hv, List.length_set]; exact hok.2
    · simpa using hi
    · simp only [idsOf, hv, hi]
      exact take_set_succ _ _ _ hc'
  · have hc' : s.items.val.length ≤ s.top.val := by simpa using hc
    have he : s.top.val = s.items.val.length := le_antisymm hok.1 hc'
    simp only [hc, ite_false]
    step with alloc.vec.Vec.push_spec s.items x (by scalar_tac) as ⟨v, hv⟩
    step as ⟨i, hi⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [hv, List.length_append, List.length_singleton]; omega
    · simp only [hv, List.length_append, List.length_singleton]; omega
    · simpa using hi
    · simp only [idsOf, hv, hi, he]
      simp

theorem idstack_push (s : eval.stacks.IdStack) (B : Nat) (x : Usize)
    (hok : IdStackOk s B) (hlt : s.top.val < B) (hB : B < Usize.max) :
    eval.stacks.IdStack.push s x ⦃ r => IdStackOk r B ∧ r.top.val = s.top.val + 1 ∧
      idsOf r = idsOf s ++ [x] ⦄ :=
  idstack_push_fits s B x hok hlt hB.le

end Lemma.Machine
