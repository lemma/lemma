module
public import Proofs.Heap.Slots
public import Proofs.Steps.StepRaise
public import Proofs.Heap.Bind
public import Proofs.Steps.KeyedBasics
public import Proofs.Primitives.Dimensions

/-! A scalar operation reads only the positions of its arity. Two text inputs
can borrow their cells and still give the same result as reading both operands. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open HeapSpec

def PairSlots (heap : eval.heap.Heap) (vs : Slice Usize) : Prop :=
  ∀ x y, vs.val = [x,y] → ∃ a b,
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) heap.cells x = ok a ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) heap.cells y = ok b

theorem pair_slots {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {vs : Slice Usize} {xs : List Ir.Value} (hvs : ValuesRep nodes heap vs xs) :
    PairSlots heap vs := by
    intro x y hxy
    have ax := s1_values_lt hvs x.val (by simp [hxy])
    have ay := s1_values_lt hvs y.val (by simp [hxy])
    exact ⟨_,_,HeapSpec.vec_index_ok (List.getElem?_eq_getElem ax),HeapSpec.vec_index_ok (List.getElem?_eq_getElem ay)⟩

def operandPair (heap : eval.heap.Heap) (op : ir.syntax.Op) (x y : Usize) :
    Result primitives.Applied := do
  let left ← eval.cells.operand_of heap x
  match left with
  | none => ok .Undefined
  | some a =>
    let right ← eval.cells.operand_of heap y
    match right with
    | none => ok .Undefined
    | some b => primitives.apply op (Array.to_slice (Array.make 2#usize [a,b]))

theorem apply_one (op : ir.syntax.Op) (x : primitives.Operand) :
    primitives.apply op (Array.to_slice (Array.make 1#usize [x])) =
      primitives.unary op x := by
  let ops := Array.to_slice (Array.make 1#usize [x])
  have len : Slice.len ops = 1#usize := by apply usize_ext; rfl
  have first := slice_index_ok (v := ops) (u := 0#usize) (x := x) (by rfl)
  change primitives.apply op ops = _
  simp only [primitives.apply,len,ite_true,first,bind_ok]

theorem applied_other (h : eval.heap.Heap) (op : ir.syntax.Op) {vs : Slice Usize}
    (one : vs.val.length ≠ 1) (two : vs.val.length ≠ 2) :
    eval.outcomes.applied_to h op vs = ok .Undefined := by
  have h1 : vs.len ≠ 1#usize := by intro he; exact one (by simpa using congrArg UScalar.val he)
  have h2 : vs.len ≠ 2#usize := by intro he; exact two (by simpa using congrArg UScalar.val he)
  simp [eval.outcomes.applied_to,eval.outcomes.try_applied_to,h1,h2,plan.types.copied,uncurry]

def readOne {M : Type} (limbs : plan.premises.TableBuffer M U32)
    (dims : plan.premises.TableBuffer M (Usize × I64)) (h : eval.heap.Heap)
    (op : ir.syntax.Op) (x : Usize) (state : M) : CopyTrace.Call primitives.Applied M := do
  let (r,t) ← eval.cells.try_operand_of limbs dims h x state
  let first ← core.result.Result.Insts.CoreOpsTry.branch r
  match first with
  | .Continue val =>
    match val with
    | none => ok (.Ok .Undefined,t)
    | some a => primitives.try_unary limbs dims t op a
  | .Break e =>
    let reason ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      primitives.Applied (core.convert.FromSame eval.storage.Stop) e
    ok (reason,t)

theorem try_one_at {M : Type} (limbs : plan.premises.TableBuffer M U32)
    (dims : plan.premises.TableBuffer M (Usize × I64)) (h : eval.heap.Heap)
    (op : ir.syntax.Op) {vs : Slice Usize} (state : M)
    {x : Usize} (one : vs.val = [x]) {a : eval.heap.Cell}
    (get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) h.cells x = ok a) :
    eval.outcomes.try_applied_to limbs dims h op vs state =
      match a with
      | .Text span => do
        let s ← h.words_of span
        let answer ← primitives.text op s
        ok (.Ok answer,state)
      | _ => readOne limbs dims h op x state := by
  have len : Slice.len vs = 1#usize := by apply usize_ext; simp [one]
  have first := slice_index_ok (v := vs) (u := 0#usize) (x := x) (by simp [one])
  simp only [eval.outcomes.try_applied_to,len,ite_true,first,get,bind_ok]
  cases a <;> rfl

theorem applied_one (h : eval.heap.Heap) (op : ir.syntax.Op) {vs : Slice Usize} {x : Usize}
    (one : vs.val = [x]) (slot : x.val < h.cells.val.length) :
    eval.outcomes.applied_to h op vs = (do
      let arg ← eval.cells.operand_of h x
      match arg with
      | none => ok .Undefined
      | some a => primitives.apply op (Array.to_slice (Array.make 1#usize [a]))) := by
  have get := HeapSpec.vec_index_ok (v := h.cells) (u := x) (List.getElem?_eq_getElem slot)
  unfold eval.outcomes.applied_to
  rw [try_one_at _ _ _ _ _ one get]
  split
  · rename_i ht eq
    simp only [eval.cells.operand_of,eval.cells.try_operand_of,get,ht,bind_ok,Std.bind_assoc]
    congr 1
    funext s
    obtain ⟨words,hw,read⟩ := fresh_slice_checked core.marker.CopyU32 s
    have copy := CopyTrace.direct_ok (read (prior := []) (state := ()) (CopyTrace.direct_fresh _ 4) trivial)
    have same : alloc.vec.Vec.deref words = s := by apply Slice.ext; simpa [alloc.vec.Vec.deref] using hw
    simp only [copy,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
    rw [apply_one]
    simp [primitives.unary,primitives.try_unary,same,Std.bind_assoc,plan.types.copied,uncurry]
  simp only [readOne,eval.cells.operand_of,Std.bind_assoc,uncurry]
  congr 1
  funext t
  obtain ⟨r,⟨⟩⟩ := t
  cases r with
  | Err => simp [plan.types.copied,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | Ok a => cases a <;> simp [plan.types.copied,core.result.Result.Insts.CoreOpsTry.branch,
      apply_one,primitives.unary,uncurry]

theorem apply_pair (op : ir.syntax.Op) (lhs rhs : primitives.Operand) :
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
  simp only [operandPair,eval.cells.operand_of,eval.cells.try_operand_of,ha,hb,bind_ok,Std.bind_assoc]
  congr 1; funext s
  obtain ⟨l,el,leftCall⟩ := fresh_slice_checked core.marker.CopyU32 s
  have hl := CopyTrace.direct_ok (leftCall (prior := []) (state := ()) (CopyTrace.direct_fresh _ 4) trivial)
  simp only [hl,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
  congr 1; funext t
  obtain ⟨r,er,rightCall⟩ := fresh_slice_checked core.marker.CopyU32 t
  have hr := CopyTrace.direct_ok (rightCall (prior := []) (state := ()) (CopyTrace.direct_fresh _ 4) trivial)
  have left : alloc.vec.Vec.deref l = s := by apply Slice.ext; simpa [alloc.vec.Vec.deref] using el
  have right : alloc.vec.Vec.deref r = t := by apply Slice.ext; simpa [alloc.vec.Vec.deref] using er
  simp only [hr,bind_ok]
  rw [← left,← right]
  generalize hlop : (primitives.Operand.mk (.Text l) (alloc.vec.Vec.new _)) = lhs
  generalize hrop : (primitives.Operand.mk (.Text r) (alloc.vec.Vec.new _)) = rhs
  rw [apply_pair]
  rw [← hlop, ← hrop]
  simp [primitives.binary,primitives.try_binary,Std.bind_assoc,uncurry,plan.types.copied]

theorem try_pair_at {M : Type} (limbs : plan.premises.TableBuffer M U32)
    (dims : plan.premises.TableBuffer M (Usize × I64)) (h : eval.heap.Heap)
    (op : ir.syntax.Op) {vs : Slice Usize} (state : M)
    {x y : Usize} (hxy : vs.val = [x,y]) {a b : eval.heap.Cell}
    (getA : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) h.cells x = ok a)
    (getB : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) h.cells y = ok b) :
    eval.outcomes.try_applied_to limbs dims h op vs state =
      match a,b with
      | .Text l,.Text r => do
        let s ← h.words_of l
        let t ← h.words_of r
        let v ← primitives.texts op s t
        ok (.Ok v,state)
      | _,_ => eval.outcomes.try_read_pair limbs dims h op x y state := by
  have n : Slice.len vs = 2#usize := by apply usize_ext; simp [hxy]
  have hx := slice_index_ok (v := vs) (u := 0#usize) (x := x) (by simp [hxy])
  have hy := slice_index_ok (v := vs) (u := 1#usize) (x := y) (by simp [hxy])
  have ne : (2#usize : Usize) ≠ 1#usize := by decide
  simp only [eval.outcomes.try_applied_to,n,ne,bne_self_eq_false,Bool.false_eq_true,ite_false,
    hx,hy,bind_ok,getA,getB]
  cases a
  case Text l => cases b <;> rfl
  all_goals rfl

theorem pair_at (heap : eval.heap.Heap) (op : ir.syntax.Op) {vs : Slice Usize}
    {x y : Usize} (hxy : vs.val = [x,y]) (slots : PairSlots heap vs) :
    eval.outcomes.applied_to heap op vs = operandPair heap op x y := by
  obtain ⟨a,b,getA,getB⟩ := slots x y hxy
  unfold eval.outcomes.applied_to
  rw [try_pair_at _ _ _ _ _ hxy getA getB]
  split
  · rename_i l r getA getB
    rw [← borrowed_text heap op x y l r getA getB]
    simp [Std.bind_assoc,uncurry,plan.types.copied]
  · simp only [eval.outcomes.try_read_pair,operandPair,eval.cells.operand_of,Std.bind_assoc,uncurry]
    congr 1
    funext t
    obtain ⟨r,⟨⟩⟩ := t
    cases r with
    | Err => simp [plan.types.copied,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    | Ok val =>
      cases val with
      | none => simp [core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
      | some a =>
        simp only [plan.types.copied,bind_ok,Std.bind_assoc,core.result.Result.Insts.CoreOpsTry.branch]
        congr 1
        funext t
        obtain ⟨r,⟨⟩⟩ := t
        cases r with
        | Err => simp [
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
        | Ok val =>
          cases val with
          | none => simp
          | some b => simp [plan.types.copied,apply_pair,primitives.binary,uncurry]

theorem applied_pair {heap : eval.heap.Heap} (op : ir.syntax.Op) {vs : Slice Usize}
    {x y : Usize} {u v : primitives.Operand} (hxy : vs.val = [x,y])
    (hu : eval.cells.operand_of heap x = ok (some u))
    (hv : eval.cells.operand_of heap y = ok (some v)) :
    eval.outcomes.applied_to heap op vs = primitives.binary op u v := by
  have slots : PairSlots heap vs := by
    intro i j h
    rw [hxy,List.cons.injEq,List.cons.injEq] at h
    obtain ⟨rfl,rfl,_⟩ := h
    simp only [eval.cells.operand_of,eval.cells.try_operand_of,Std.bind_assoc] at hu hv
    obtain ⟨a,ha,_⟩ := (bind_eq_ok ..).mp hu
    obtain ⟨b,hb,_⟩ := (bind_eq_ok ..).mp hv
    exact ⟨a,b,ha,hb⟩
  rw [pair_at heap op hxy slots]
  simp only [operandPair,hu,hv,bind_ok,apply_pair]

end Lemma.Link
