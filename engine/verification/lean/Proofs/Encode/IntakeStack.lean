module
public import Proofs.Encode.IntakeParts

/-! The stack of ids (`engine/src/core/eval/stacks.rs`): its contents are the first `top` items of its
vector. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- The items in use. -/
def stackItems (s : eval.stacks.IdStack) : List Usize := s.items.val.take s.top.val

/-- The stack is well formed: `top` is within the vector. -/
def StackOk (s : eval.stacks.IdStack) : Prop := s.top.val ≤ s.items.val.length

theorem idx_mut_eq {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length)
    (x : α) :
    (do let (_, b) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i
        ok (b x)) = ok (v.set i x) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  simp only [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize]
  simp [h]

theorem stack_push_storage (s : eval.stacks.IdStack) (x : Usize) (hs : StackOk s)
    (hb : s.top.val < Usize.max) :
    eval.stacks.IdStack.push s x ⦃ r => StackOk r ∧ stackItems r = stackItems s ++ [x] ∧
      r.top.val = s.top.val + 1 ∧
      r.items.val.length = max s.items.val.length (s.top.val + 1) ⦄ := by
  have hs' : s.top.val ≤ s.items.val.length := hs
  unfold eval.stacks.IdStack.push
  by_cases hc : s.top < alloc.vec.Vec.len s.items
  · have hc' : s.top.val < s.items.val.length := by simpa [alloc.vec.Vec.len] using hc
    simp only [hc, ↓reduceIte]
    rw [idx_mut_eq _ _ hc']
    step as ⟨t, ht⟩
    simp only [StackOk, stackItems, ht, alloc.vec.Vec.set, alloc.vec.Vec.from_val]
    refine ⟨by simp; omega, ?_, trivial, by simp; omega⟩
    rw [List.take_add_one, List.getElem?_set_self (by omega)]
    simp [List.take_set_of_le (le_refl _)]
  · have hc' : s.top.val = s.items.val.length := by
      simp [alloc.vec.Vec.len] at hc; omega
    simp only [hc, ↓reduceIte]
    step as ⟨v, hv⟩
    step as ⟨t, ht⟩
    simp only [StackOk, stackItems, hv, ht]
    refine ⟨?_, ?_, trivial, by simp; omega⟩
    · simp; omega
    · rw [hc']; simp

theorem stack_push_spec (s : eval.stacks.IdStack) (x : Usize) (hs : StackOk s)
    (hb : s.top.val < Usize.max) :
    eval.stacks.IdStack.push s x ⦃ r => StackOk r ∧ stackItems r = stackItems s ++ [x] ∧
      r.top.val = s.top.val + 1 ⦄ := by
  refine spec_mono (stack_push_storage s x hs hb) ?_
  exact fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩

theorem stack_pop_spec (s : eval.stacks.IdStack) (hs : StackOk s) (h0 : 0 < s.top.val) :
    eval.stacks.IdStack.pop s ⦃ r => StackOk r.2 ∧ r.2.items = s.items ∧
      stackItems s = stackItems r.2 ++ [r.1] ∧ r.2.top.val + 1 = s.top.val ⦄ := by
  have hs' : s.top.val ≤ s.items.val.length := hs
  unfold eval.stacks.IdStack.pop
  step as ⟨i, hi⟩
  step as ⟨x, hx⟩
  simp only [StackOk, stackItems, hi]
  refine ⟨by omega, ?_, by omega⟩
  rw [hx]
  have : s.top.val = (s.top.val - 1) + 1 := by omega
  conv_lhs => rw [this, List.take_add_one, List.getElem?_eq_getElem (by omega)]
  simp [hi]

abbrev directSearch := Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer

/-- The loop that pushes the parts of a node, the last first. -/
theorem push_parts_spec (node : ir.program.Node) (stack : eval.stacks.IdStack) (parts : alloc.vec.Vec Usize) (i : Usize)
    (view : ids parts = partsOutside node) (hs : StackOk stack) (hi : i.val ≤ parts.val.length)
    (hb : stack.top.val + i.val ≤ Usize.max) :
    eval.context.ApplicationSearch.push_parts directSearch stack node i () ⦃ q =>
      q.1 = .Ok () ∧ let r := q.2.1;
      StackOk r ∧ stackItems r = stackItems stack ++ (parts.val.take i.val).reverse ∧
        r.top.val = stack.top.val + i.val ⦄ := by
  unfold eval.context.ApplicationSearch.push_parts eval.context.ApplicationSearch.push_parts_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.stacks.IdStack × Lemma.plan.occurrences.Direct × Usize) => q.2.2.val)
    (inv := fun q => StackOk q.1 ∧ q.2.2.val ≤ parts.val.length ∧
      q.1.top.val + q.2.2.val ≤ Usize.max ∧
      stackItems q.1 ++ (parts.val.take q.2.2.val).reverse =
        stackItems stack ++ (parts.val.take i.val).reverse ∧
      q.1.top.val + q.2.2.val = stack.top.val + i.val)
  · rintro ⟨st, ⟨⟩, j⟩ ⟨hst, hj, hbj, he, ht⟩
    simp only at hst hj hbj he ht ⊢
    unfold eval.context.ApplicationSearch.push_parts_loop.body
    by_cases hc : j > 0#usize
    · have hj0 : 0 < j.val := by simpa using hc
      simp only [hc, ↓reduceIte]
      step as ⟨j1, hj1⟩
      have bound : j1.val < parts.val.length := by omega
      let x := parts.val[j1.val]
      have hx : parts.val[j1.val]? = some x := List.getElem?_eq_getElem bound
      rw [outside_read view j1 hx,bind_ok]
      have hpush := stack_push_spec st x hst (by omega)
      simp only [Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer.push]
      obtain ⟨st',run,hst',hitems,htop⟩ := spec_imp_exists hpush
      simp only [run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
      have hl : (List.take (j1.val + 1) parts.val) = List.take j1.val parts.val ++ [x] := by
        rw [List.take_add_one,hx]; simp
      have hjj : j.val = j1.val + 1 := by omega
      refine ⟨hst', by omega, by omega, ?_, by omega, by omega⟩
      rw [hitems]
      have : stackItems st ++ [x] ++ (List.take j1.val parts.val).reverse =
          stackItems st ++ (List.take j.val parts.val).reverse := by
        rw [hjj, hl]; simp
      rw [this, he]
    · simp only [hc, ↓reduceIte, spec_ok]
      have : j.val = 0 := by scalar_tac
      refine ⟨trivial,hst, ?_, ?_⟩
      · rw [← he, this]; simp
      · omega
  · exact ⟨hs, hi, hb, rfl, rfl⟩

end Lemma.Link.Encode
