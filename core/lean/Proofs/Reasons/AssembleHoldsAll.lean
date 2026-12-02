module
public import Specification.Link.Plan
public import Proofs.Reasons.AssembleMember
public import Proofs.Reasons.AssembleSize
public import Proofs.Plan.ReportsLean

/-! `plan::holds`: the premises of one kind at a spot of the program. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

theorem holds_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {L : Limits} {rl : plan.reports.Limits} {sh : plan.Shared}
    (E : Env rp ra P A L rl sh) (s : plan.reports.Spot) (S : Spot) (hS : SpotRep s S)
    (hS' : InProg P S) (k : plan.reports.Rejection)
    (hprev : ∀ k', KindBefore k' (rejectionIr k) → Spot.Holds P A L k' S) :
    ∃ b, plan.holds rp ra rl sh s k = ok b ∧
      (b = true ↔ Spot.Holds P A L (rejectionIr k) S) := by
  cases s with
  | Program =>
    cases S <;> simp only [SpotRep] at hS
    simp only [plan.holds]
    exact holds_program_spec E k
  | Measure i =>
    cases S <;> simp only [SpotRep] at hS
    rename_i il
    simp only [plan.holds]
    cases k with
    | Typing =>
      simp only [rejectionIr, Spot.Holds]
      exact E.hy.measureOk rp ra P A i il E.hin hS
    | Scope => exact ⟨true, rfl, by simp [rejectionIr, Spot.Holds]⟩
    | Ranking => exact ⟨true, rfl, by simp [rejectionIr, Spot.Holds]⟩
    | Lengths => exact ⟨true, rfl, by simp [rejectionIr, Spot.Holds]⟩
    | Size => exact ⟨true, rfl, by simp [rejectionIr, Spot.Holds]⟩
    | Steps => exact ⟨true, rfl, by simp [rejectionIr, Spot.Holds]⟩
  | Definition d =>
    cases S <;> simp only [SpotRep] at hS
    rename_i dl
    obtain ⟨D, hD⟩ : ∃ D, P.definitions[dl]? = some D :=
      ⟨P.definitions[dl]'(show dl < P.definitions.length from hS'),
        List.getElem?_eq_getElem _⟩
    have hforall : ∀ Q : Definition → Prop, (∀ D', P.definitions[dl]? = some D' → Q D') ↔ Q D := by
      intro Q
      constructor
      · intro h; exact h D hD
      · intro h D' hD'; rw [hD] at hD'; cases hD'; exact h
    simp only [plan.holds]
    cases k with
    | Scope =>
      simp only [rejectionIr, Spot.Holds]
      rw [hforall]
      have hocc := E.hsh.occs
      unfold OccsRep at hocc
      have hz : (List.range P.definitions.length)[dl]? = some dl := by
        simp [show dl < P.definitions.length from hS']
      obtain ⟨v, hv, hvr⟩ := forall₂_getElem?' hocc hz
      have hvr' : List.Forall₂ (OccurrenceRep rp ra) v.val (D.occs A dl 0) := by
        unfold occsAt at hvr; rw [hD] at hvr; simpa using hvr
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx d (by rw [hS.1]; exact hv)]
      simp only [bind_ok]
      obtain ⟨b, hb, hbi⟩ := E.hy.namesDistinct rp ra P A (alloc.vec.Vec.deref v) dl D E.hin hD
        (by simpa using hvr')
      exact ⟨b, hb, hbi⟩
    | Typing =>
      simp only [rejectionIr, Spot.Holds]
      exact E.hy.shapeOk rp ra P A d dl E.hin hS
    | Ranking => exact ⟨true, rfl, by simp [rejectionIr, Spot.Holds]⟩
    | Lengths => exact ⟨true, rfl, by simp [rejectionIr, Spot.Holds]⟩
    | Size => exact ⟨true, rfl, by simp [rejectionIr, Spot.Holds]⟩
    | Steps => exact ⟨true, rfl, by simp [rejectionIr, Spot.Holds]⟩
  | Member d l =>
    cases S <;> simp only [SpotRep] at hS
    rename_i dl ll
    obtain ⟨D, hD, hsome⟩ := hS'
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
    simp only [plan.holds]
    exact holds_member_spec E d l dl ll D m hS.1 hS.2 hD hm k hprev
  | Size d m u =>
    cases S <;> simp only [SpotRep] at hS
    rename_i dl ml ul
    obtain ⟨D, hD, -⟩ := hS'
    simp only [plan.holds]
    exact holds_size_spec E d m u dl ml ul D hS.1 hS.2.1 hS.2.2 hD k hprev

end Lemma.Link
