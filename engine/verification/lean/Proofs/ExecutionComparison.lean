module
public import Proofs.ExecutionOrder
public import Proofs.F1.Operands
public import Proofs.F1.OperandPair

/-! A defined binary comparison can use the order of the stored cells.
The case for amounts is conditional on the dimension check in the primitive.
Text equality uses the order of the original word slices. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval

variable {op : ir.syntax.Op} {r : primitives.Applied} {o : Option math.orders.Order}

private theorem order_unique {x y : math.orders.Order} {z : Ordering}
    (hx : OrderingRep x z) (hy : OrderingRep y z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp [OrderingRep] at *

private theorem direct_wrap (x : Result primitives.Applied) (r : primitives.Applied) :
    (do
      let (r,_) ← (do
        let v ← x
        ok ((core.result.Result.Ok v : core.result.Result primitives.Applied eval.storage.Stop), ()))
      plan.types.copied r) = ok r ↔ x = ok r := by
  constructor
  · intro h
    obtain ⟨v,pair,copy⟩ := (bind_eq_ok ..).mp h
    obtain ⟨y,call,eq⟩ := (bind_eq_ok ..).mp pair
    simp only [ok.injEq] at eq
    subst v
    rw [call]
    simpa [uncurry,plan.types.copied] using copy
  · intro h
    simp [h,uncurry,plan.types.copied]

private theorem compared_direct {x y : math.rationals.Rational} {ord : math.orders.Order}
    (cmp : math.rationals.compare x y = ok ord) :
    math.rationals.try_compare
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32) () x y =
      ok (.Ok ord,()) := by
  unfold math.rationals.compare at cmp
  obtain ⟨⟨r,⟨⟩⟩,call,out⟩ := (bind_eq_ok ..).mp cmp
  cases r <;> simp [uncurry] at out
  subst ord
  exact call

private theorem observed_order {x y : math.rationals.Rational}
    (hx : Rational.Valid x) (hy : Rational.Valid y)
    (test : KdOptOrd o (some (compare (Rational.toQ x) (Rational.toQ y)))) :
    ∃ ord, o = some ord ∧ math.rationals.compare x y = ok ord := by
  obtain ⟨ord,cmp,rep⟩ := spec_imp_exists (kd_rational_compare hx hy)
  cases o with
  | none => contradiction
  | some p => exact ⟨ord,congrArg some (order_unique test rep),cmp⟩

private theorem tested {ord : math.orders.Order} (active : compares op.toIr)
    (call : primitives.compared op ord = ok r) :
    ∃ v b, r = .Done v ∧ v.sc = .Bool b := by
  cases op <;> simp only [ir.syntax.Op.toIr,compares,Bool.false_eq_true] at active
  all_goals
    cases ord <;> simp [primitives.compared,primitives.holds,primitives.is_equal,
      math.orders.is_less,math.orders.is_greater] at call <;> subst r <;> exact ⟨_,_,rfl,rfl⟩

private theorem same_test {b : Bool} {z : Ordering} (h : b = true ↔ z = .eq)
    (test : KdOptOrd o (some z)) :
    ∃ ord, o = some ord ∧ primitives.compared .Is ord = primitives.holds b := by
  cases o with
  | none => contradiction
  | some p =>
    refine ⟨p,rfl,?_⟩
    rw [← kd_orderingRep_iff.mp test] at h
    cases b <;> cases p <;> simp [kdToOrd] at h <;> simp [primitives.compared,primitives.is_equal]

theorem compared_operands {x y : primitives.Operand}
    (active : compares op.toIr) (a : x.Ok) (b : y.Ok)
    (result : primitives.binary op x y = ok r) (defined : r ≠ .Undefined)
    (test : KdOptOrd o (x.sc.toIr.cmp y.sc.toIr)) :
    ∃ ord, o = some ord ∧ primitives.compared op ord = ok r := by
  have ops : op = .Lt ∨ op = .Le ∨ op = .Gt ∨ op = .Ge ∨ op = .Is := by
    cases op <;> simp_all only [ir.syntax.Op.toIr,compares,Bool.false_eq_true] <;> simp
  have vx := a.1
  have vy := b.1
  cases ex : x.sc <;> cases ey : y.sc <;>
    simp only [ex,ey,primitives.binary,primitives.try_binary,uncurry,bind_ok,
      primitives.Sc.toIr,Sc.cmp] at result test vx vy
  case Num.Num p q =>
    obtain ⟨ord,rfl,cmp⟩ := observed_order vx vy test
    refine ⟨ord,rfl,?_⟩
    obtain ⟨same,dim,eq⟩ := spec_imp_exists (same_dimension_spec (a := x.dimension.deref) (b := y.dimension.deref)
      (by simpa using a.2.1) (by simpa using b.2.1))
    have calls := compared_direct cmp
    rcases ops with rfl | rfl | rfl | rfl | rfl <;>
      simp only [primitives.try_numbers,dim,bind_ok] at result
    all_goals
      cases same
      · simp only [Bool.false_eq_true,↓reduceIte,bind_ok,uncurry,plan.types.copied] at result
        exact (defined (ok_injective result).symm).elim
      · simpa only [ite_true,calls,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
          direct_wrap] using result
  case Ratio.Ratio p q =>
    obtain ⟨ord,rfl,cmp⟩ := observed_order vx vy test
    refine ⟨ord,rfl,?_⟩
    have calls := compared_direct cmp
    rcases ops with rfl | rfl | rfl | rfl | rfl <;>
      simpa only [primitives.try_ratios,calls,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,direct_wrap] using result
  case Text.Text xs ys =>
    obtain ⟨t,text,meaning⟩ := spec_imp_exists (same_text_spec xs.deref ys.deref)
    rw [deref_val,deref_val] at meaning
    rcases ops with rfl | rfl | rfl | rfl | rfl <;>
      simp only [primitives.texts,text,bind_ok,direct_wrap,uncurry] at result
    all_goals try exact (defined (ok_injective result).symm).elim
    obtain ⟨ord,found,cmp⟩ := same_test (meaning.trans Std.compare_eq_iff_eq.symm) test
    exact ⟨ord,found,cmp.trans result⟩
  case Bool.Bool x y =>
    rcases ops with rfl | rfl | rfl | rfl | rfl <;>
      simp only [direct_wrap,bind_ok,uncurry] at result
    all_goals try exact (defined (ok_injective result).symm).elim
    obtain ⟨ord,found,cmp⟩ := same_test (b := decide (x = y))
      (decide_eq_true_iff.trans Std.compare_eq_iff_eq.symm) test
    exact ⟨ord,found,cmp.trans result⟩
  all_goals
    rcases ops with rfl | rfl | rfl | rfl | rfl <;>
      simp only [primitives.try_number_and_ratio,primitives.try_ratio_and_number,bind_ok,uncurry,
        plan.types.copied] at result <;>
      exact (defined (ok_injective result).symm).elim

private theorem compare_values {h : heap.Heap} {nodes : List ir.program.Node}
    {a b : Usize} {x y : Value}
    (active : compares op.toIr) (left : ValueRep nodes h a.val x)
    (right : ValueRep nodes h b.val y) (test : KdOptOrd o (opCmp x y))
    (result : outcomes.applied_to h op (Array.to_slice (Array.make 2#usize [a,b])) = ok r)
    (defined : r ≠ .Undefined) :
    ∃ ord, o = some ord ∧ primitives.compared op ord = ok r := by
  let vs := Array.to_slice (Array.make 2#usize [a,b])
  have reps : ValuesRep nodes h vs [x,y] := .cons left (.cons right .nil)
  obtain ⟨u,first,part⟩ := F1.operand_of_checked (v := a) left
  obtain ⟨v,second,rest⟩ := F1.operand_of_checked (v := b) right
  rw [pair_at h op (vs := vs) (x := a) (y := b) rfl (pair_slots reps)] at result
  simp only [operandPair,first.direct,second.direct,bind_ok] at result
  cases hx : Ir.view x with
  | none =>
    simp only [hx] at part
    simp [part] at result
    exact (defined result.symm).elim
  | some p =>
  simp only [hx] at part
  obtain ⟨lhs,rfl,_,viewX,hu,rfl,_⟩ := part
  cases hy : Ir.view y with
  | none =>
    simp only [hy] at rest
    simp [rest] at result
    exact (defined result.symm).elim
  | some t =>
  simp only [hy] at rest
  obtain ⟨rhs,rfl,_,viewY,hv,rfl,_⟩ := rest
  simp only [apply_pair] at result
  apply compared_operands active hu hv result defined
  simpa [opCmp,scOf,viewX,viewY,primitives.Operand.view] using test

theorem compared_cell {h out : heap.Heap} {nodes : List ir.program.Node}
    {a b : Usize} {x y : Value} {ctx : context.Ctx} {frame : Usize} {answer : outcome.Outcome}
    (active : compares op.toIr) (left : ValueRep nodes h a.val x)
    (right : ValueRep nodes h b.val y) (test : KdOptOrd o (opCmp x y))
    (ordinary : outcomes.prim_out ctx h frame op (Array.to_slice (Array.make 2#usize [a,b])) =
      ok (some answer,out)) :
    ∃ ord v bool id, o = some ord ∧ primitives.compared op ord = ok (.Done v) ∧
      v.sc = .Bool bool ∧ h.intern (.Bool bool) = ok (id,out) ∧ answer = .Val id := by
  simp only [outcomes.prim_out,primitive_call,Std.bind_assoc] at ordinary
  obtain ⟨r,applied,rest⟩ := (bind_eq_ok ..).mp ordinary
  have defined : r ≠ .Undefined := by
    intro eq
    simp [eq,uncurry] at rest
  obtain ⟨ord,found,cmp⟩ := compare_values active left right test applied defined
  obtain ⟨v,t,rfl,sc⟩ := tested active cmp
  simp only [primitive_value,sc,cells.value_bool,Std.bind_assoc,bind_ok,uncurry] at rest
  obtain ⟨⟨id,dst⟩,make,finish⟩ := (bind_eq_ok ..).mp rest
  simp at finish
  obtain ⟨rfl,rfl⟩ := finish
  exact ⟨ord,v,t,id,found,cmp,sc,make,rfl⟩

end Lemma.Ir.Execution
