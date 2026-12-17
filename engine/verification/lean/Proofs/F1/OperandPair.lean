module
public import Proofs.Heap.Slots
public import Proofs.Heap.Bind
public import Proofs.Steps.KeyedBasics

/-! The two stack operands and the general operand builder give the same result. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open HeapSpec

def PairSlots (heap : eval.heap.Heap) (vs : Slice Usize) : Prop :=
  ∀ x y, vs.val = [x,y] → ∃ a b,
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) heap.cells x = ok a ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) heap.cells y = ok b

theorem pair_slots_of_call {heap op vs result}
    (call : eval.outcomes.applied_to heap op vs = ok result) : PairSlots heap vs := by
  intro x y hxy
  have n : Slice.len vs = 2#usize := by apply usize_ext; simp [hxy]
  have hx := slice_index_ok (v := vs) (u := 0#usize) (x := x) (by simp [hxy])
  have hy := slice_index_ok (v := vs) (u := 1#usize) (x := y) (by simp [hxy])
  have ne : (2#usize : Usize) ≠ 1#usize := by decide
  simp only [eval.outcomes.applied_to,n,ne,ite_false,ite_true,hx,hy,bind_ok] at call
  obtain ⟨a,ha,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨b,hb,_⟩ := (bind_eq_ok ..).mp call
  exact ⟨a,b,ha,hb⟩

private def operandPair (heap : eval.heap.Heap) (op : ir.syntax.Op) (x y : Usize) :
    Result primitives.Applied := do
  let left ← eval.cells.operand_of heap x
  match left with
  | none => ok .Undefined
  | some a =>
    let right ← eval.cells.operand_of heap y
    match right with
    | none => ok .Undefined
    | some b => primitives.apply op (Array.to_slice (Array.make 2#usize [a,b]))

private theorem apply_pair (op : ir.syntax.Op) (lhs rhs : primitives.Operand) :
    primitives.apply op (Array.to_slice (Array.make 2#usize [lhs,rhs])) =
      primitives.binary op lhs rhs := by
  let ops := Array.to_slice (Array.make 2#usize [lhs,rhs])
  have len : Slice.len ops = 2#usize := by apply usize_ext; simp [ops,Array.to_slice,Array.make]
  have first := slice_index_ok (v := ops) (u := 0#usize) (x := lhs) (by simp [ops,Array.to_slice,Array.make])
  have second := slice_index_ok (v := ops) (u := 1#usize) (x := rhs) (by simp [ops,Array.to_slice,Array.make])
  change primitives.apply op ops = _
  have ne : (2#usize : Usize) ≠ 1#usize := by decide
  simp only [primitives.apply,len,ne,ite_false,ite_true,first,second,bind_ok]

private theorem borrowed_text (heap : eval.heap.Heap) (op : ir.syntax.Op) (x y : Usize)
    (a b : eval.heap.Span)
    (ha : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) heap.cells x = ok (.Text a))
    (hb : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) heap.cells y = ok (.Text b)) :
    (do
      let s ← heap.words_of a
      let t ← heap.words_of b
      primitives.texts op s t) = operandPair heap op x y := by
  simp only [operandPair,eval.cells.operand_of,ha,hb,bind_ok,Std.bind_assoc]
  congr 1; funext s
  obtain ⟨l,hl,el⟩ := spec_imp_exists (kd_copy_words_spec s)
  simp only [hl,bind_ok]
  congr 1; funext t
  obtain ⟨r,hr,er⟩ := spec_imp_exists (kd_copy_words_spec t)
  have left : alloc.vec.Vec.deref l = s := by apply Slice.ext; simpa [alloc.vec.Vec.deref] using el
  have right : alloc.vec.Vec.deref r = t := by apply Slice.ext; simpa [alloc.vec.Vec.deref] using er
  simp only [hr,bind_ok]
  rw [← left,← right]
  generalize hlop : (primitives.Operand.mk (.Text l) (alloc.vec.Vec.new _)) = lhs
  generalize hrop : (primitives.Operand.mk (.Text r) (alloc.vec.Vec.new _)) = rhs
  rw [apply_pair]
  rw [← hlop, ← hrop]
  rfl

private theorem pair_at (heap : eval.heap.Heap) (op : ir.syntax.Op) {vs : Slice Usize}
    {x y : Usize} (hxy : vs.val = [x,y]) (slots : PairSlots heap vs) :
    eval.outcomes.applied_to heap op vs = operandPair heap op x y := by
  obtain ⟨a,b,getA,getB⟩ := slots x y hxy
  have n : Slice.len vs = 2#usize := by apply usize_ext; simp [hxy]
  have hx := slice_index_ok (v := vs) (u := 0#usize) (x := x) (by simp [hxy])
  have hy := slice_index_ok (v := vs) (u := 1#usize) (x := y) (by simp [hxy])
  have ne : (2#usize : Usize) ≠ 1#usize := by decide
  simp only [eval.outcomes.applied_to,n,ne,ite_false,ite_true,hx,hy,bind_ok,getA,getB]
  cases a
  case Text a =>
    cases b
    case Text b => exact borrowed_text heap op x y a b getA getB
    all_goals simp only [operandPair,lift,bind_ok]; rfl
  all_goals simp only [operandPair,lift,bind_ok]; rfl

theorem applied_pair {heap : eval.heap.Heap} (op : ir.syntax.Op) {vs : Slice Usize}
    {x y : Usize} {u v : primitives.Operand} (hxy : vs.val = [x,y])
    (hu : eval.cells.operand_of heap x = ok (some u))
    (hv : eval.cells.operand_of heap y = ok (some v)) :
    eval.outcomes.applied_to heap op vs = primitives.binary op u v := by
  have slots : PairSlots heap vs := by
    intro i j h
    rw [hxy,List.cons.injEq,List.cons.injEq] at h
    obtain ⟨rfl,rfl,_⟩ := h
    unfold eval.cells.operand_of at hu hv
    obtain ⟨a,ha,_⟩ := (bind_eq_ok ..).mp hu
    obtain ⟨b,hb,_⟩ := (bind_eq_ok ..).mp hv
    exact ⟨a,b,ha,hb⟩
  rw [pair_at heap op hxy slots]
  simp only [operandPair,hu,hv,bind_ok,apply_pair]

theorem applied_to_eq (heap : eval.heap.Heap) (op : ir.syntax.Op) (vs : Slice Usize)
    (slots : PairSlots heap vs) :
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
    trans operandPair heap op x y
    · have ne : (2#usize : Usize) ≠ 1#usize := by decide
      simpa only [eval.outcomes.applied_to,h,ne,ite_false,ite_true] using pair_at heap op hxy slots
    unfold operandPair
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
        simp [he]
  · simp only [h, ↓reduceIte]
    congr 1
end Lemma.Link
