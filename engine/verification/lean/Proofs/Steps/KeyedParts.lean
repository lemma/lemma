module
public import Proofs.Steps.KeyedOrders

/-! `parts_conflict`, `conflict` and `empty_part` of `engine/src/core/eval/orders.rs` against the Lean
`Conflict` and `EmptyPart` (`Pure.conflict`, `Pure.emptyPart`). -/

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

theorem kd_empty_part_spec (heap : eval.heap.Heap) (p : Usize) (v : Value)
    (nodes : List ir.program.Node) (hv : ValueRep nodes heap p.val v) :
    eval.orders.empty_part heap p ⦃ r => (r = true ↔ EmptyPart v) ⦄ := by
  unfold eval.orders.empty_part
  step with kd_range_ends_range heap p v nodes hv as ⟨o, ho⟩
  by_cases hr : ∃ x y, v = .range x y
  · obtain ⟨x, y, rfl⟩ := hr
    obtain ⟨lo, hi, rfl, hx, hy⟩ := ho
    step with kd_sc_of_spec heap lo x nodes hx as ⟨o1, h1⟩
    step with kd_sc_of_spec heap hi y nodes hy as ⟨o2, h2⟩
    cases o1 with
    | none =>
      cases hx' : scOf x <;> simp only [hx', KdOptSc] at h1
      simp [EmptyPart, hx']
    | some l =>
      cases hx' : scOf x with
      | none => simp [hx', KdOptSc] at h1
      | some l' =>
        simp only [hx', KdOptSc] at h1
        cases o2 with
        | none =>
          cases hy' : scOf y <;> simp only [hy', KdOptSc] at h2
          simp [EmptyPart, hx', hy']
        | some h =>
          cases hy' : scOf y with
          | none => simp [hy', KdOptSc] at h2
          | some h' =>
            simp only [hy', KdOptSc] at h2
            step with kd_sc_cmp_spec h1 h2 as ⟨c, hc⟩
            step with kd_is_lt hc as ⟨b, hb⟩
            simp only [EmptyPart, hx', hy', Option.some.injEq, decide_eq_true_eq]
            constructor
            · intro h0
              exact ⟨l', h', rfl, rfl, fun hh => h0 (hb.mpr hh)⟩
            · rintro ⟨l'', h'', rfl, rfl, h3⟩
              intro hh
              exact h3 (hb.mp hh)
  · have hnr : ∀ x y, v ≠ .range x y := fun x y h => hr ⟨x, y, h⟩
    have hre0 : o = none := by
      cases v with
      | range x y => exact absurd rfl (hnr x y)
      | _ => exact ho
    subst hre0
    simp only [spec_ok]
    cases v with
    | range x y => exact absurd rfl (hnr x y)
    | _ => simp [EmptyPart]

end Lemma.Proofs

