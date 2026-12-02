module
public import Proofs.Steps.KeyedOrders
public import Proofs.Steps.PureSources

/-! Package S1: `sc_of` and `op_cmp` of `core/src/eval/orders.rs` against `scOf` and `opCmp` (the
specifications of the scalars and their order are those of package S4, `Proofs.Steps.KeyedOrders`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem pure_scOf : Pure.scOf := by
  intro ctx heap c v x _ hv
  obtain ⟨r, hr, h⟩ := s1_spec_exists (kd_sc_of_spec heap v x _ hv)
  refine ⟨r, hr, ?_⟩
  cases r <;> cases hs : scOf x <;> simp_all [KdOptSc]

theorem s1_op_cmp_spec (heap : eval.heap.Heap) (a b : Usize) (x y : Value)
    (nodes : List ir.program.Node) (hx : ValueRep nodes heap.cells.val a.val x)
    (hy : ValueRep nodes heap.cells.val b.val y) :
    eval.orders.op_cmp heap a b ⦃ r => KdOptOrd r (opCmp x y) ⦄ := by
  unfold eval.orders.op_cmp
  step with kd_sc_of_spec heap a x nodes hx as ⟨o, ho⟩
  step with kd_sc_of_spec heap b y nodes hy as ⟨o1, ho1⟩
  cases o with
  | none =>
    cases hs : scOf x
    · simp [opCmp, hs, KdOptOrd]
    · simp [hs, KdOptSc] at ho
  | some s =>
    cases hs : scOf x with
    | none => simp [hs, KdOptSc] at ho
    | some t =>
      rw [hs] at ho
      cases o1 with
      | none =>
        cases hs' : scOf y
        · simp [opCmp, hs, hs', KdOptOrd]
        · simp [hs', KdOptSc] at ho1
      | some s1 =>
        cases hs' : scOf y with
        | none => simp [hs', KdOptSc] at ho1
        | some t1 =>
          rw [hs'] at ho1
          simp only [opCmp, hs, hs']
          exact kd_sc_cmp_spec ho ho1

theorem pure_opCmp : Pure.opCmp := by
  intro ctx heap c a b x y _ hx hy
  obtain ⟨r, hr, h⟩ := s1_spec_exists (s1_op_cmp_spec heap a b x y _ hx hy)
  refine ⟨r, hr, ?_⟩
  cases r <;> cases hs : opCmp x y <;> simp_all [KdOptOrd]

end Lemma.Link
