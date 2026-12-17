module
public import Proofs.Primitives.NumericOrder
public import Proofs.Primitives.Families
public import Proofs.Math.ExactComparison

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.RadicalOrder

def Comparison (op : ir.syntax.Op) : Prop :=
  op = .Lt ∨ op = .Le ∨ op = .Gt ∨ op = .Ge ∨ op = .Is

theorem symbolic_comparison {op : ir.syntax.Op} (hop : Comparison op)
    {x y : primitives.Operand} (vx : x.sc.Valid) (nx : x.sc.IsNum)
    (vy : y.sc.Valid) (ny : y.sc.IsNum) :
    ∃ a b, scalarKey x.sc.toIr = .number a ∧ scalarKey y.sc.toIr = .number b ∧
      (primitives.symbolic_binary op x y ⦃ r => r.Rep (Ir.compareReal op.toIr a b) ⦄) := by
  obtain ⟨a,b,o,ea,eb,call,ord⟩ := numeric_order vx nx vy ny
  refine ⟨a,b,ea,eb,?_⟩
  rcases hop with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [primitives.symbolic_binary,call,bind_ok,ite_true]
    exact compared_spec _ ord

private theorem cmp_values {x y : primitives.Operand} (hx : x.Ok) (hy : y.Ok)
    {a b : ℝ} (ea : scalarKey x.sc.toIr = .number a) (eb : scalarKey y.sc.toIr = .number b) :
    Ir.opCmp x.toValue y.toValue = some (compare a b) := by
  simp only [Ir.opCmp,Ir.scOf,primitives.Operand.view_toValue hx,
    primitives.Operand.view_toValue hy,primitives.Operand.view,Option.map_some,
    Option.bind_eq_bind,Option.bind,← scalarKey_cmp,ea,eb,ScalarKey.cmp]

private theorem view_dimension {v : Ir.Value} {E : Ir.Elem} (h : v.OfElem E)
    {s : Ir.Sc} {d : Ir.Dimension} (hv : Ir.view v = some (s,d)) :
    d = match E.kind? with | some (.dim e) => e | _ => 0 := by
  cases v with
  | amt q m =>
    cases m <;> cases E <;> simp [Ir.Value.OfElem,Ir.view] at h hv <;>
      simp [← h.1, ← hv.2,Ir.Elem.kind?]
  | radical x r =>
    cases E <;> simp [Ir.Value.OfElem,Ir.view] at h hv
    · exact hv.2.symm.trans h.1
    · rename_i m
      cases m <;> simp [Ir.Value.OfElem] at h
      exact hv.2.symm.trans h.1
  | bool _ | num _ | text _ =>
    cases E <;> simp [Ir.Value.OfElem,Ir.view] at h hv
    exact hv.2.symm
  | _ => simp [Ir.view] at hv

theorem binary_comparison (δ : Ir.Precision) {op : ir.syntax.Op} (hop : Comparison op)
    {x y : primitives.Operand} (hx : x.Ok) (hy : y.Ok)
    (nx : x.sc.IsNum) (ny : y.sc.IsNum)
    (mixed : ¬ ∃ p q, x.sc = .Num p ∧ y.sc = .Num q)
    {E : Ir.Elem} (kind : E.Ordered) (tx : x.toValue.OfElem E) (ty : y.toValue.OfElem E) :
    primitives.binary op x y ⦃ r => r.Rep (Ir.Op.apply δ op.toIr [x.toValue,y.toValue]) ⦄ := by
  have dims : dimOf x.dimension.val = dimOf y.dimension.val :=
    (view_dimension tx (primitives.Operand.view_toValue hx)).trans
      (view_dimension ty (primitives.Operand.view_toValue hy)).symm
  have dispatch : primitives.binary op x y = primitives.checked_symbolic op x y := by
    unfold primitives.binary
    cases ex : x.sc <;> cases ey : y.sc <;>
      simp [ex,ey,primitives.Sc.IsNum] at nx ny mixed ⊢
  obtain ⟨a,b,ea,eb,result⟩ := symbolic_comparison hop hx.1 nx hy.1 ny
  have checked : primitives.checked_symbolic op x y = primitives.symbolic_binary op x y := by
    rcases hop with rfl | rfl | rfl | rfl | rfl <;>
      simp only [primitives.checked_symbolic,same_dimension_true hx.2.1 hy.2.1 dims,bind_ok,ite_true]
  rw [dispatch,checked]
  have cmp := cmp_values hx hy ea eb
  obtain ⟨ordered,eq⟩ := Ir.comparisonsDefined δ E _ _ tx ty
  obtain ⟨lt,le,gt,ge⟩ := ordered kind
  specialize eq (by unfold Ir.Elem.HasOrder; tauto)
  suffices same : Ir.Op.apply δ op.toIr [x.toValue,y.toValue] = Ir.compareReal op.toIr a b by
    rw [same]; exact result
  rcases hop with rfl | rfl | rfl | rfl | rfl <;>
    simp [ir.syntax.Op.toIr,lt,le,gt,ge,eq,cmp,Ir.compareReal,Ir.holds,
      compare_lt_iff_lt,compare_gt_iff_gt,le_iff_lt_or_eq]; simp [eq_comm]

end Lemma.Link.RadicalOrder
