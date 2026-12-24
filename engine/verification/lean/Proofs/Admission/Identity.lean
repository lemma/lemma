module
public import Proofs.Admission.Index
public import Proofs.Heap.RepInj
public import Proofs.Heap.Complete

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec

variable {ns : List ir.program.Node}

private theorem by_node {i j : Nat} {n m : ir.program.Node}
    (nd : ns.Nodup) (left : ns[i]? = some n) (right : ns[j]? = some m)
    (same : n = m) : i = j :=
  (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp left).choose nd).mp
    (left.trans ((congrArg some same).trans right.symm))

private theorem child {i j : Usize} {e : Expr}
    (ih : ∀ k, ExprRep ns k e → i.val = k) (rep : ExprRep ns j.val e) : i = j :=
  UScalar.eq_of_val_eq (ih _ rep)

private theorem children {a b : alloc.vec.Vec Usize} {es : List Expr}
    (ih : ∀ l, List.Forall₂ (ExprRep ns) l es → ids a = l)
    (rep : List.Forall₂ (ExprRep ns) (ids b) es) : a = b :=
  alloc.vec.Vec.ext a b (List.map_injective_iff.mpr
    (fun (x y : Usize) (h : x.val = y.val) => UScalar.eq_of_val_eq h) (ih _ rep))

private theorem argument_eq {a b : ir.program.Argument}
    (l : a.label = b.label) (e : a.expr = b.expr) : a = b := by
  cases a; cases b; congr

private theorem factor_eq {a b : ir.program.Factor}
    (i : a.instance = b.instance) (m : a.measure = b.measure)
    (u : a.unit = b.unit) (z : a.exponent = b.exponent) : a = b := by
  cases a; cases b; congr

private theorem branch_eq {a b : ir.program.Branch}
    (c : a.condition = b.condition) (v : a.value = b.value) : a = b := by
  cases a; cases b; congr

private theorem exponent_eq {a b : I64} {z : Int} (ha : IntRep a z) (hb : IntRep b z) : a = b :=
  IScalar.eq_of_val_eq (ha.1.trans hb.1.symm)

set_option maxHeartbeats 1600000 in
theorem expr_identity (nd : ns.Nodup) {i : Nat} {e : Expr} (left : ExprRep ns i e) :
    ∀ j, ExprRep ns j e → i = j := by
  apply ExprRep.rec
    (motive_1 := fun k e _ => ∀ j, ExprRep ns j e → k = j)
    (motive_2 := fun xs args _ => ∀ ys, ArgsRep ns ys args → xs = ys)
    (motive_3 := fun xs fs _ => ∀ ys, FactorsRep ns ys fs → xs = ys)
    (motive_4 := fun xs bs _ => ∀ ys, BranchesRep ns ys bs → xs = ys)
    (motive_5 := fun xs es _ => ∀ ys, List.Forall₂ (ExprRep ns) ys es → xs = ys) (t := left)
  all_goals
    intros
    rename_i right
    first
    | generalize tag : opIr _ = op at right
      cases right
      cases opIr_inj tag
    | generalize tag : directionIr _ = dir at right
      cases right
      have same : ∀ a b, directionIr a = directionIr b → a = b := by
        intro a b; cases a <;> cases b <;> simp [directionIr]
      cases same _ _ tag
    | cases right
  all_goals
    try first
    | rfl
    | apply by_node nd (by assumption) (by assumption)
      congr 1
      all_goals try first
        | exact child (by assumption) (by assumption)
        | exact children (by assumption) (by assumption)
        | exact natRep_ext (by assumption) (by assumption)
        | exact (ty_inj (by assumption) (by assumption)).mpr rfl
        | exact (set_inj (by assumption) (by assumption)).mpr rfl
        | exact (elem_inj (by assumption) (by assumption)).mpr rfl

  case number.number =>
    apply Encode.Rational.Wf.unique (by assumption) (by assumption)
    exact Eq.trans (by assumption) (Eq.symm (by assumption))
  case text.text =>
    apply alloc.vec.Vec.ext
    apply List.map_injective_iff.mpr (fun (x y : U32) (h : x.val = y.val) => UScalar.eq_of_val_eq h)
    exact Eq.trans (by assumption) (Eq.symm (by assumption))
  case givenSome.givenSome =>
    exact congrArg some (child (by assumption) (by assumption))
  all_goals
    first
    | apply alloc.vec.Vec.ext; solve_by_elim
    | apply congrArg₂ List.cons
      · first
        | solve_by_elim
        | apply argument_eq <;> first | exact natRep_ext (by assumption) (by assumption)
                                      | exact child (by assumption) (by assumption)
        | apply factor_eq <;> first | exact natRep_ext (by assumption) (by assumption)
                                    | exact child (by assumption) (by assumption)
                                    | exact exponent_eq (by assumption) (by assumption)
        | apply branch_eq <;> exact child (by assumption) (by assumption)
      · solve_by_elim

end Lemma.Link.Admission
