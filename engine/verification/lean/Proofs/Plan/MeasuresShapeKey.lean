module
public import Proofs.Plan.MeasuresLookupSize
public import Proofs.Plan.MeasuresShapeScan

/-! The key of a definition (`only_last_range`, `key_part_of`, `key_parts`, `key_ok` of
`engine/src/core/plan/measures.rs` and `engine/src/core/plan/types.rs`) as `Program.KeyOk` (package PM-A). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem meas_forall₂_getElem?' {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (i : Nat) (a : α) (ha : l[i]? = some a) :
    ∃ b, m[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons hr _ ih =>
    cases i with
    | zero => simp at ha; subst ha; exact ⟨_, rfl, hr⟩
    | succ i => exact ih i (by simpa using ha)

theorem is_range_spec {p : ir.syntax.KeyPart} {P : KeyPart} (h : KeyPartRep p P) :
    plan.types.is_range p ⦃ b => b = true ↔ P.IsRange ⦄ := by
  cases p <;> cases P <;> simp_all [KeyPartRep, plan.types.is_range, KeyPart.IsRange]

theorem only_last_range_spec (ps : Slice ir.syntax.KeyPart) (qs : List KeyPart)
    (h : List.Forall₂ KeyPartRep ps.val qs) :
    plan.measures.only_last_range ps ⦃ b => b = true ↔ ∀ p ∈ qs.dropLast, ¬ p.IsRange ⦄ := by
  unfold plan.measures.only_last_range plan.measures.only_last_range_loop
  have hlen : ps.val.length = qs.length := h.length_eq
  have hps : ps.val.length ≤ Usize.max := ps.property
  have h2 := scan_all_spec (n := ps.val.length - 1) (by omega)
    (fun fl k => plan.measures.only_last_range_loop.body ps fl k)
    (fun k => do
      let kp ← Slice.index_usize ps k
      let b ← plan.types.is_range kp
      ok (¬ b))
    (P := fun k => ∀ q, qs[k]? = some q → ¬ q.IsRange) ?_ ?_ true 0#usize (by simp)
  · refine spec_mono h2 ?_
    intro r hr
    rw [hr]
    simp only [true_and]
    constructor
    · intro hall p hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      simp only [List.length_dropLast] at hk
      have := hall k (by simp) (by omega) (qs.dropLast[k]'(by simpa using hk))
      simp only [List.getElem_dropLast] at this ⊢
      exact this (List.getElem?_eq_getElem (by omega))
    · intro hall k _ hk q hq
      have hk' : k < qs.length := by omega
      have hmem : qs[k] ∈ qs.dropLast := by
        rw [List.mem_iff_getElem]
        exact ⟨k, by simp; omega, by simp [List.getElem_dropLast]⟩
      have : qs[k] = q := by rw [List.getElem?_eq_getElem hk'] at hq; exact Option.some.inj hq
      exact this ▸ hall _ hmem
  · intro fl k hk
    unfold plan.measures.only_last_range_loop.body
    cases fl
    · simp
    · have hk1 : k.val + 1 ≤ Usize.max := by scalar_tac
      obtain ⟨z, hz, hzv⟩ := spec_imp_exists (Usize.add_spec (x := k) (y := 1#usize) (by simp; omega))
      rw [hz]
      simp only [Aeneas.Std.bind_ok, Slice.len]
      by_cases hlt : k.val < ps.val.length - 1
      · have hlt' : z < Usize.ofNatCore ps.val.length (by scalar_tac) := by
          simp [UScalar.lt_equiv, hzv]; omega
        simp [hlt, hlt']
      · have hlt' : ¬ z < Usize.ofNatCore ps.val.length (by scalar_tac) := by
          simp [UScalar.lt_equiv, hzv]; omega
        simp [hlt, hlt']
  · intro k hk
    have hk' : k.val < ps.val.length := by omega
    have hmem : ps.val[k.val]? = some ps.val[k.val] := List.getElem?_eq_getElem hk'
    obtain ⟨q, hq, hR⟩ := meas_forall₂_getElem?' h k.val _ hmem
    step as ⟨kp, hkp⟩
    have hR' : KeyPartRep kp q := by rw [hkp]; exact hR
    step with (is_range_spec hR') as ⟨b, hb⟩
    simp only [hq, Option.some.injEq, forall_eq', decide_eq_true_eq]
    rw [← hb]

end Lemma.Link.Meas
