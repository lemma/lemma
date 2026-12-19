module
public import Proofs.Math.Basic

/-! The stack of places of the machine (`engine/src/core/eval/stacks.rs`): a vector of items, each a place
and its cursor, and the number of items in use. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Lemma.Machine

/-- The items of the stack, each a place and its cursor, the bottom first. -/
def stackOf (s : eval.stacks.PlaceStack) : List eval.stacks.Pending := s.items.val.take s.top.val

/-- The items in use are among the items, and the vector holds at most `B` of them. -/
def StackOk (s : eval.stacks.PlaceStack) (B : Nat) : Prop :=
  s.top.val ≤ s.items.val.length ∧ s.items.val.length ≤ B

theorem stack_new : eval.stacks.PlaceStack.new ⦃ s => stackOf s = [] ∧ s.top.val = 0 ∧ s.items.val = [] ⦄ := by
  simp [eval.stacks.PlaceStack.new, stackOf, alloc.vec.Vec.new]

theorem stack_is_empty (s : eval.stacks.PlaceStack) :
    eval.stacks.PlaceStack.is_empty s ⦃ b => b = decide (s.top.val = 0) ⦄ := by
  unfold eval.stacks.PlaceStack.is_empty
  simp [WP.spec_ok, UScalar.eq_equiv]

theorem stack_pop (s : eval.stacks.PlaceStack) (B : Nat) (hok : StackOk s B)
    (hne : s.top.val ≠ 0) :
    eval.stacks.PlaceStack.pop s ⦃ r => r.2.items = s.items ∧ r.2.top.val + 1 = s.top.val ∧
      stackOf s = stackOf r.2 ++ [r.1] ⦄ := by
  unfold eval.stacks.PlaceStack.pop
  step as ⟨i, hi⟩
  step as ⟨x, hx⟩
  simp only [stackOf]
  have hl : s.top.val ≤ s.items.val.length := hok.1
  have h2 : s.top.val = i.val + 1 := by omega
  refine ⟨h2.symm, ?_⟩
  rw [h2, List.take_add_one, List.getElem?_eq_getElem (by omega), hx]
  simp

theorem take_set_succ {α : Type} (l : List α) (n : Nat) (p : α) (h : n < l.length) :
    (l.set n p).take (n + 1) = l.take n ++ [p] := by
  rw [List.set_eq_take_append_cons_drop]
  simp only [h, ite_true, List.take_append]
  have : (List.take n l).length = n := by simp; omega
  simp [this]

/-- A push adds the item on top; the stack is below `B` before, and below what a `usize` counts. -/
theorem stack_push_room (s : eval.stacks.PlaceStack) (B : Nat) (p : eval.stacks.Pending)
    (hok : StackOk s B) (hlt : s.top.val < B) (hroom : s.top.val < Usize.max) :
    eval.stacks.PlaceStack.push s p ⦃ r => StackOk r B ∧ r.top.val = s.top.val + 1 ∧
      stackOf r = stackOf s ++ [p] ⦄ := by
  unfold eval.stacks.PlaceStack.push
  by_cases hc : s.top < alloc.vec.Vec.len s.items
  · have hc' : s.top.val < s.items.val.length := by simpa using hc
    simp only [hc, ite_true, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨x, h1, h2⟩
    obtain ⟨x1, x2⟩ := x
    dsimp only at h2 ⊢
    subst h2
    step as ⟨i, hi⟩
    have hv : (s.items.set s.top p).val = s.items.val.set s.top.val p := by simp
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [hv, List.length_set]; omega
    · simp only [hv, List.length_set]; exact hok.2
    · simpa using hi
    · simp only [stackOf, hv, hi]
      exact take_set_succ _ _ _ hc'
  · have hc' : s.items.val.length ≤ s.top.val := by simpa using hc
    have he : s.top.val = s.items.val.length := le_antisymm hok.1 hc'
    simp only [hc, ite_false]
    step with alloc.vec.Vec.push_spec s.items p (by scalar_tac) as ⟨v, hv⟩
    step as ⟨i, hi⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [hv, List.length_append, List.length_singleton]; omega
    · simp only [hv, List.length_append, List.length_singleton]; omega
    · simpa using hi
    · simp only [stackOf, hv, hi, he]
      simp

/-- A push adds the item on top; the stack is below `B` before. -/
theorem stack_push_fits (s : eval.stacks.PlaceStack) (B : Nat) (p : eval.stacks.Pending)
    (hok : StackOk s B) (hlt : s.top.val < B) (hB : B ≤ Usize.max) :
    eval.stacks.PlaceStack.push s p ⦃ r => StackOk r B ∧ r.top.val = s.top.val + 1 ∧
      stackOf r = stackOf s ++ [p] ⦄ :=
  stack_push_room s B p hok hlt (by omega)

theorem stack_push (s : eval.stacks.PlaceStack) (B : Nat) (p : eval.stacks.Pending)
    (hok : StackOk s B) (hlt : s.top.val < B) (hB : B < Usize.max) :
    eval.stacks.PlaceStack.push s p ⦃ r => StackOk r B ∧ r.top.val = s.top.val + 1 ∧
      stackOf r = stackOf s ++ [p] ⦄ :=
  stack_push_fits s B p hok hlt hB.le

end Lemma.Machine
