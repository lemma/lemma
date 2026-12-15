module
public import Proofs.Heap.Slots

/-! The two stack operands and the general operand builder give the same result. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open HeapSpec

theorem applied_to_eq (heap : eval.heap.Heap) (op : ir.syntax.Op) (vs : Slice Usize) :
    eval.outcomes.applied_to heap op vs = (do
      let o ← eval.outcomes.operands_of heap vs
      match o with
      | none => ok .Undefined
      | some operands => primitives.apply op (alloc.vec.Vec.deref operands)) := by
  unfold eval.outcomes.applied_to
  by_cases h : Slice.len vs = 1#usize
  · have hlen : vs.val.length = 1 := by
      have := congrArg UScalar.val h
      simpa using this
    obtain ⟨x, hxy⟩ := List.length_eq_one_iff.mp hlen
    have hx := slice_index_ok (v := vs) (u := 0#usize) (x := x) (by simp [hxy])
    unfold eval.outcomes.operands_of eval.outcomes.operands_of_loop
    rw [loop.eq_1]
    have ha : (0#usize : Usize) < 1#usize := by scalar_tac
    have hi : (0#usize : Usize) + 1#usize = ok (1#usize : Usize) := by
      obtain ⟨z, hz, hv⟩ := usize_add_ok (x := 0#usize) (y := 1#usize) (by scalar_tac)
      rw [hz, usize_ext (a := z) (b := 1#usize) (by scalar_tac)]
    simp only [eval.outcomes.operands_of_loop.body, h, ha, ↓reduceIte, hx, hi, bind_ok, Std.bind_assoc]
    congr 1; funext a
    cases a with
    | none => simp only [bind_ok]
    | some a =>
      obtain ⟨ops, has, hval⟩ := spec_imp_exists (alloc.vec.Vec.push_spec
        (alloc.vec.Vec.new primitives.Operand) a (by simp [alloc.vec.Vec.new]; scalar_tac))
      simp only [has, bind_ok]
      rw [loop.eq_1]
      have he : alloc.vec.Vec.deref ops = Array.to_slice (Array.make 1#usize [a]) := by
        apply Slice.ext
        simpa [alloc.vec.Vec.deref, Array.make, Array.to_slice, alloc.vec.Vec.new] using hval
      simp [he, lift]
  simp only [h, ↓reduceIte]
  by_cases h : Slice.len vs = 2#usize
  · have hlen : vs.val.length = 2 := by
      have := congrArg UScalar.val h
      simpa using this
    obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp hlen
    have hx := slice_index_ok (v := vs) (u := 0#usize) (x := x) (by simp [hxy])
    have hy := slice_index_ok (v := vs) (u := 1#usize) (x := y) (by simp [hxy])
    unfold eval.outcomes.operands_of eval.outcomes.operands_of_loop
    rw [loop.eq_1]
    have ha : (0#usize : Usize) < 2#usize := by scalar_tac
    have hb : (1#usize : Usize) < 2#usize := by scalar_tac
    have hi : (0#usize : Usize) + 1#usize = ok (1#usize : Usize) := by
      obtain ⟨z, hz, hv⟩ := usize_add_ok (x := 0#usize) (y := 1#usize) (by scalar_tac)
      rw [hz, usize_ext (a := z) (b := 1#usize) (by scalar_tac)]
    have hj : (1#usize : Usize) + 1#usize = ok (2#usize : Usize) := by
      obtain ⟨z, hz, hv⟩ := usize_add_ok (x := 1#usize) (y := 1#usize) (by scalar_tac)
      rw [hz, usize_ext (a := z) (b := 2#usize) (by scalar_tac)]
    simp only [eval.outcomes.operands_of_loop.body, h, ha, ↓reduceIte, hx, hi, bind_ok, Std.bind_assoc]
    congr 1; funext a
    cases a with
    | none => simp only [bind_ok]
    | some a =>
      obtain ⟨ops, has, hval⟩ := spec_imp_exists (alloc.vec.Vec.push_spec
        (alloc.vec.Vec.new primitives.Operand) a (by simp [alloc.vec.Vec.new]; scalar_tac))
      simp only [has, bind_ok]
      rw [loop.eq_1]
      simp only [hb, ↓reduceIte, hy, hj, bind_ok, Std.bind_assoc]
      congr 1; funext b
      cases b with
      | none => simp only [bind_ok]
      | some b =>
        obtain ⟨bs, hbs, hval'⟩ := spec_imp_exists (alloc.vec.Vec.push_spec ops b
          (by simp [hval, alloc.vec.Vec.new]; scalar_tac))
        simp only [hbs, bind_ok]
        rw [loop.eq_1]
        have he : alloc.vec.Vec.deref bs = Array.to_slice (Array.make 2#usize [a,b]) := by
          apply Slice.ext
          simpa [alloc.vec.Vec.deref, Array.make, Array.to_slice, hval, alloc.vec.Vec.new] using hval'
        simp [he, lift]
  · simp only [h, ↓reduceIte]
    congr 1
end Lemma.Link
