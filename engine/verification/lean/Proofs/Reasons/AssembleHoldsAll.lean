module
public import Proofs.Plan.MeasuresOk8
public import Specification.Link.Plan
public import Proofs.Reasons.AssembleMember
public import Proofs.Reasons.AssembleSize
public import Proofs.Plan.ReportsLean

/-! `plan::holds`: the premises of one kind at a spot of the program. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open SC.DiscoveryWriter

theorem holds_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {sh : plan.Shared}
    (E : Env rp ra P A sh) (s : plan.reports.Spot) (S : Spot) (hS : SpotRep s S)
    (hS' : InProg P S) (k : plan.reports.Rejection)
    (hprev : ∀ k', KindBefore k' (rejectionIr k) → Spot.Holds P A k' S) :
    Classifies (fun inst state => plan.holds inst state rp ra sh s k)
      (Spot.Holds P A (rejectionIr k) S) := by
  cases s with
  | Program =>
    cases S <;> simp only [SpotRep] at hS
    simp only [plan.holds]
    obtain ⟨b,hb,hbi⟩ := holds_program_spec E k
    exact ⟨b,Checks.constant _ (by intros; simp [hb]),hbi⟩
  | Measure i =>
    cases S <;> simp only [SpotRep] at hS
    rename_i il
    simp only [plan.holds]
    cases k with
    | Typing =>
      simp only [rejectionIr, Spot.Holds]
      obtain ⟨b,hb,hbi⟩ := Meas.measure_ok_spec E.hin.1 E.hin.2.2.2.2.1 i
      rw [hS.1] at hbi
      have checked : Checks (fun inst state => plan.measures.try_measure_ok inst state rp i) b :=
        ⟨hb.direct,hb.scheduled,fun physical _ => by
          intro state prior here paid
          obtain ⟨events,size,reply⟩ := LocalRead.execute hb physical here paid
          exact ⟨events,⟨size,by simp⟩,reply⟩⟩
      refine ⟨b,checked.thenCall (Checks.pure _) ?_ ?_,hbi⟩
      · intro M inst state mid call
        simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M inst state reason mid call
        simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    | Scope => exact ⟨true, Checks.pure _, by simp [rejectionIr, Spot.Holds]⟩
    | Ranking => exact ⟨true, Checks.pure _, by simp [rejectionIr, Spot.Holds]⟩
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
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx d (by rw [hS.1]; exact hv)]
      simp only [bind_ok]
      exact ⟨v.distinct,Checks.pure _,(hvr D hD).2.2⟩
    | Typing =>
      simp only [rejectionIr, Spot.Holds]
      obtain ⟨b,hb,hbi⟩ := E.hy.shapeOk rp ra P A sh.members d dl E.hin E.hsh.indexes.members hS
      exact ⟨b,Checks.constant _ (by intros; simp [hb]),hbi⟩
    | Ranking => exact ⟨true, Checks.pure _, by simp [rejectionIr, Spot.Holds]⟩
  | Member d l =>
    cases S <;> simp only [SpotRep] at hS
    rename_i dl ll
    obtain ⟨D, hD, hsome⟩ := hS'
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
    simp only [plan.holds]
    obtain ⟨b,hb,hbi⟩ := holds_member_spec E d l dl ll D m hS.1 hS.2 hD hm k hprev
    refine ⟨b,hb.thenCall (Checks.pure _) ?_ ?_,hbi⟩
    · intro M inst state mid h
      simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro M inst state reason mid h
      simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | Size d m u =>
    cases S <;> simp only [SpotRep] at hS
    rename_i dl ml ul
    obtain ⟨D, hD, -⟩ := hS'
    simp only [plan.holds]
    obtain ⟨b,hb,hbi⟩ := holds_size_spec E d m u dl ml ul D hS.1 hS.2.1 hS.2.2 hD k hprev
    refine ⟨b,hb.thenCall (Checks.pure _) ?_ ?_,hbi⟩
    · intro M inst state mid h
      simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro M inst state reason mid h
      simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

end Lemma.Link
