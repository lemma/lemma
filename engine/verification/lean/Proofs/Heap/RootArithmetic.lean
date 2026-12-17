module
public import Proofs.F1.OperandPair
public import Proofs.Heap.ExactOperand
public import Proofs.Primitives.RootArithmetic

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.ExactHeap

open Lists Quadratic

variable {nodes : List ir.program.Node} {h : eval.heap.Heap}

private theorem read_num_operand {i : Usize} {r : math.rationals.Rational}
    (hr : Rational.Valid r) (slot : ValueRep nodes h i.val (.num (Rational.toQ r))) :
    eval.cells.operand_of h i = ok (some (scalar (.Num r))) := by
  cases slot with
  | num hc hn hv he =>
    obtain ⟨s,hs,eq⟩ := spec_imp_exists (rational_spec h hn)
    subst s
    have same := Rational.Valid.unique hv hr he
    simp only [eval.cells.operand_of,given_index_cell h i _ hc,hs,bind_ok,scalar,same]

private theorem root_at {r : math.rationals.Rational} {x : math.quadratic.Quadratic}
    {i : Usize} (slot : eval.cells.operand_of h i = ok (some (scalar (.Num r))))
    (call : primitives.square_root r = ok (.Done (scalar (.Radical x)))) :
    eval.outcomes.applied_to h .Sqrt (Array.to_slice (Array.make 1#usize [i])) =
      ok (.Done (scalar (.Radical x))) := by
  let vs := Array.to_slice (Array.make 1#usize [i])
  let ops := Array.to_slice (Array.make 1#usize [scalar (.Num r)])
  have n : Slice.len vs = 1#usize := by apply usize_ext; simp [vs,Array.to_slice,Array.make]
  have ix := slice_index_ok (v := vs) (u := 0#usize) (x := i) (by simp [vs,Array.to_slice,Array.make])
  have m : Slice.len ops = 1#usize := by apply usize_ext; simp [ops,Array.to_slice,Array.make]
  have j := slice_index_ok (v := ops) (u := 0#usize) (x := scalar (.Num r))
    (by simp [ops,Array.to_slice,Array.make])
  obtain ⟨one,hone,_,_⟩ := rationals_one_ok
  change eval.outcomes.applied_to h .Sqrt vs = _
  simp only [eval.outcomes.applied_to,n,ite_true,ix,bind_ok,slot,lift]
  change primitives.apply .Sqrt ops = _
  simp only [primitives.apply,m,ite_true,j,bind_ok,primitives.unary,scalar,primitives.number,
    hone,primitives.function]
  exact call

private theorem prim_done (ctx : eval.context.Ctx) (frame : Usize)
    {op : ir.syntax.Op} {vs : Slice Usize} {o : primitives.Operand}
    {i : Usize} {w : eval.heap.Heap}
    (run : eval.outcomes.applied_to h op vs = ok (.Done o))
    (store : eval.cells.value_of_operand h o = ok (i,w)) :
    eval.outcomes.prim_out ctx h frame op vs = ok (some (.Val i),w) := by
  simp only [eval.outcomes.prim_out,eval.outcomes.apply_primitive,run,store,bind_ok,uncurry_apply_pair]

/-- Two independent square roots, addition, subtraction and multiplication
at their actual heap indices. Each call may have its own evaluation frame. -/
theorem root_arithmetic (ctx : eval.context.Ctx) (f g j k l : Usize)
    {r offset : math.rationals.Rational} (hr : Rational.Valid r) (ho : Rational.Valid offset)
    (irr : Irrational √(Rational.toQ r : ℝ)) {ri oi : Usize}
    (rad : ValueRep nodes h ri.val (.num (Rational.toQ r)))
    (off : ValueRep nodes h oi.val (.num (Rational.toQ offset)))
    (hw : WfHeap nodes h) (room : h.cells.val.length + 18 ≤ Usize.max) :
    ∃ a x y b z h₁ h₂ h₃ h₄ h₅,
      eval.outcomes.prim_out ctx h f .Sqrt (Array.to_slice (Array.make 1#usize [ri])) =
        ok (some (.Val a),h₁) ∧
      eval.outcomes.prim_out ctx h₁ g .Add (Array.to_slice (Array.make 2#usize [a,oi])) =
        ok (some (.Val x),h₂) ∧
      eval.outcomes.prim_out ctx h₂ j .Sqrt (Array.to_slice (Array.make 1#usize [ri])) =
        ok (some (.Val y),h₃) ∧
      eval.outcomes.prim_out ctx h₃ k .Sub (Array.to_slice (Array.make 2#usize [x,oi])) =
        ok (some (.Val b),h₄) ∧
      eval.outcomes.prim_out ctx h₄ l .Mul (Array.to_slice (Array.make 2#usize [b,y])) =
        ok (some (.Val z),h₅) ∧
      Grew nodes h h₅ 17 ∧ ValueRep nodes h₅ z.val (.num (Rational.toQ r)) ∧
      ∀ w, HeapExtends h₅ w → eval.cells.operand_of w z = ok (some (scalar (.Num r))) := by
  obtain ⟨shifted,root,sqrt,add,sub,mul,vx,vy⟩ := binary_reconstruction hr ho irr
  obtain ⟨a,h₁,sa,g₁,ra⟩ := quadratic_operand vy (alloc.vec.Vec.new _) (by simp) hw (by omega)
  have l₁ := g₁.2.2.1
  obtain ⟨x,h₂,sx,g₂,rx⟩ := quadratic_operand vx (alloc.vec.Vec.new _) (by simp) g₁.2.1 (by omega)
  have l₂ := g₂.2.2.1
  obtain ⟨y,h₃,sy,g₃,ry⟩ := quadratic_operand vy (alloc.vec.Vec.new _) (by simp) g₂.2.1 (by omega)
  have l₃ := g₃.2.2.1
  obtain ⟨b,h₄,sb,g₄,rb⟩ := quadratic_operand vy (alloc.vec.Vec.new _) (by simp) g₃.2.1 (by omega)
  have l₄ := g₄.2.2.1
  obtain ⟨⟨z,h₅⟩,sz,g₅,vz⟩ := spec_imp_exists
    (value_num_spec h₄ r _ g₄.2.1 (by omega) hr rfl)
  have store : eval.cells.value_of_operand h₄ (scalar (.Num r)) = ok (z,h₅) := by
    simp [eval.cells.value_of_operand,scalar,alloc.vec.Vec.is_empty,sz]
  have ext := g₁.trans g₂
  refine ⟨a,x,y,b,z,h₁,h₂,h₃,h₄,h₅,
    prim_done ctx f (root_at (read_num_operand hr rad) sqrt) sa,
    prim_done ctx g ?_ sx,
    prim_done ctx j (root_at (read_num_operand hr (heapExtends_value ext.1 rad)) sqrt) sy,
    prim_done ctx k ?_ sb,prim_done ctx l ?_ store,
    ((ext.trans g₃).trans g₄).trans g₅,vz,fun w he => read_num_operand hr (heapExtends_value he vz)⟩
  · rw [applied_pair .Add (x := a) (y := oi) rfl (ra h₁ (heapExtends_refl _))
      (read_num_operand ho (heapExtends_value g₁.1 off))]
    exact add
  · rw [applied_pair .Sub (x := x) (y := oi) rfl (rx h₃ g₃.1)
      (read_num_operand ho (heapExtends_value (ext.trans g₃).1 off))]
    exact sub
  · rw [applied_pair .Mul (x := b) (y := y) rfl (rb h₄ (heapExtends_refl _)) (ry h₄ g₄.1)]
    exact mul

/-- Starting with a fresh heap, the result of (√2 + 2 - 2) × √2 is the
original Rust fraction. This includes both square-root calls. -/
theorem root_two (ctx : eval.context.Ctx) (f g j k l : Usize) :
    ∃ r h₀ h a x y b z i h₁ h₂ h₃ h₄ h₅,
      math.rationals.from_i64 2#i64 = ok r ∧ Rational.toQ r = 2 ∧
      eval.heap.Heap.new = ok h₀ ∧ eval.cells.value_num h₀ r = ok (i,h) ∧
      eval.outcomes.prim_out ctx h f .Sqrt (Array.to_slice (Array.make 1#usize [i])) =
        ok (some (.Val a),h₁) ∧
      eval.outcomes.prim_out ctx h₁ g .Add (Array.to_slice (Array.make 2#usize [a,i])) =
        ok (some (.Val x),h₂) ∧
      eval.outcomes.prim_out ctx h₂ j .Sqrt (Array.to_slice (Array.make 1#usize [i])) =
        ok (some (.Val y),h₃) ∧
      eval.outcomes.prim_out ctx h₃ k .Sub (Array.to_slice (Array.make 2#usize [x,i])) =
        ok (some (.Val b),h₄) ∧
      eval.outcomes.prim_out ctx h₄ l .Mul (Array.to_slice (Array.make 2#usize [b,y])) =
        ok (some (.Val z),h₅) ∧
      eval.cells.operand_of h₅ z = ok (some (scalar (.Num r))) := by
  obtain ⟨r,init,vr,er⟩ := rationals_from_i64_ok 2#i64
  have two : Rational.toQ r = 2 := by rw [er]; norm_num
  have hi : Irrational √(Rational.toQ r : ℝ) := by simpa [two] using irrational_sqrt_two
  obtain ⟨h₀,empty,start,_,wf⟩ := heap_new_spec
  have space := usize_large
  have len : h₀.cells.val.length = 1 := by rw [start]; rfl
  obtain ⟨⟨i,h⟩,store,grew,slot⟩ := spec_imp_exists
    (value_num_spec h₀ r _ (wf ctx.program.exprs.nodes.val) (by omega) vr rfl)
  have size : h.cells.val.length ≤ h₀.cells.val.length + 1 := grew.2.2.1
  obtain ⟨a,x,y,b,z,h₁,h₂,h₃,h₄,h₅,s,t,u,v,w,_,_,read⟩ :=
    root_arithmetic (h := h) ctx f g j k l vr vr hi (ri := i) (oi := i) slot slot grew.2.1 (by omega)
  exact ⟨r,h₀,h,a,x,y,b,z,i,h₁,h₂,h₃,h₄,h₅,init,two,empty,store,s,t,u,v,w,
    read h₅ (heapExtends_refl _)⟩

end Lemma.Link.ExactHeap
