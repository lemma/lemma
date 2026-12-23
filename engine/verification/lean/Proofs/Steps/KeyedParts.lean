module
public import Proofs.Steps.KeyedOrders
public import Proofs.Steps.ListsBMerge

/-! An empty key range is diagnosed only when both endpoints have
scalar values. Comparing the stored IDs keeps text in place and passes the
caller's allocation history to arithmetic. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link

namespace Lemma.Proofs

open Lemma.Ir

/-! ### Keys -/

theorem kd_forall₂_getElem {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {j : Nat} (hj : j < l₁.length) :
    ∃ (hj2 : j < l₂.length), R l₁[j] l₂[j] := by
  obtain ⟨hl, hr⟩ := List.forall₂_iff_get.mp h
  exact ⟨by omega, hr j hj (by omega)⟩

/-- The kind of a scalar: scalars of one kind are ordered, of two kinds not. -/
def scKind : Sc → Nat
  | .bool _ => 0
  | .num _ => 1
  | .ratio _ => 2
  | .text _ => 3

theorem kd_kindOf_eq (v : Value) : Merge.kindOf v = (scOf v).map scKind := by
  cases v with
  | amt q m => cases m <;> rfl
  | _ => rfl

theorem kd_sc_kind_spec (heap : eval.heap.Heap) (i : Usize) (v : Value)
    (nodes : List ir.program.Node) (hv : ValueRep nodes heap i.val v) :
    eval.orders.sc_kind heap i ⦃ r => r.map (·.val) = (scOf v).map scKind ⦄ := by
  rw [← kd_kindOf_eq]
  exact Merge.sc_kind_spec heap i v nodes hv

theorem kd_empty_part_checked (heap : eval.heap.Heap) (p : Usize) (v : Value)
    (nodes : List ir.program.Node) (hv : ValueRep nodes heap p.val v) :
    ∃ b events, ArithmeticCall (fun slot s => eval.orders.try_empty_part slot heap p s)
      b events ∧ (b = true ↔ EmptyPart v) := by
  obtain ⟨o,ends,ho⟩ := spec_imp_exists (kd_range_ends_range heap p v nodes hv)
  by_cases hr : ∃ x y, v = .range x y
  · obtain ⟨x,y,rfl⟩ := hr
    obtain ⟨lo,hi,rfl,hx,hy⟩ := ho
    obtain ⟨o1,low,h1⟩ := spec_imp_exists (kd_sc_kind_spec heap lo x nodes hx)
    obtain ⟨o2,high,h2⟩ := spec_imp_exists (kd_sc_kind_spec heap hi y nodes hy)
    cases sx : scOf x with
    | none =>
      have : o1 = none := by simpa [sx] using h1
      subst o1
      exact ⟨false,[],ArithmeticCall.pure (by
        intros; simp [eval.orders.try_empty_part,ends,low,high]), by simp [EmptyPart,sx]⟩
    | some a =>
      obtain ⟨k,rfl⟩ : ∃ k, o1 = some k := by cases o1 <;> simp_all
      cases sy : scOf y with
      | none =>
        have : o2 = none := by simpa [sy] using h2
        subst o2
        exact ⟨false,[],ArithmeticCall.pure (by
          intros; simp [eval.orders.try_empty_part,ends,low,high]), by simp [EmptyPart,sy]⟩
      | some b =>
        obtain ⟨k',rfl⟩ : ∃ k', o2 = some k' := by cases o2 <;> simp_all
        obtain ⟨order,_,cmp,meaning⟩ := s1_op_cmp_checked heap lo hi x y nodes hx hy
        obtain ⟨lt,test,result⟩ := spec_imp_exists (kd_is_lt meaning)
        refine ⟨!lt,_,cmp.map ?_ ?_,?_⟩
        · intro M slot s t grant
          simp [eval.orders.try_empty_part,ends,low,high,grant,uncurry,test,
            core.result.Result.Insts.CoreOpsTry.branch]
        · intro M slot s t reason refused
          simp [eval.orders.try_empty_part,ends,low,high,refused,uncurry,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        · simp only [EmptyPart,sx,sy,Option.some.injEq,opCmp] at result ⊢
          simp at result; simp [← result]
  · have none : o = none := by
      cases v with
      | range x y => exact absurd ⟨x,y,rfl⟩ hr
      | _ => exact ho
    subst o
    refine ⟨false,[],ArithmeticCall.pure (by intros; simp [eval.orders.try_empty_part,ends]),?_⟩
    cases v with
    | range x y => exact absurd ⟨x,y,rfl⟩ hr
    | _ => simp [EmptyPart]

theorem kd_empty_part_spec (heap : eval.heap.Heap) (p : Usize) (v : Value)
    (nodes : List ir.program.Node) (hv : ValueRep nodes heap p.val v) :
    eval.orders.empty_part heap p ⦃ r => (r = true ↔ EmptyPart v) ⦄ := by
  obtain ⟨_,_,call,meaning⟩ := kd_empty_part_checked heap p v nodes hv
  have check := call.direct
  simp only [eval.orders.empty_part,check,uncurry,bind_ok,spec_ok]
  exact meaning

end Lemma.Proofs
