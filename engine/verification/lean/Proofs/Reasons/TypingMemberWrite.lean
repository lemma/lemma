module
public import Proofs.Reasons.TypingDeclaredWrite
public import Proofs.Reasons.TypingTypedWrite
public import Proofs.Reasons.TypingGivenWrite
public import Proofs.Reasons.TypingInstanceWrite

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.typing_reasons

variable {M : Type} {w : Writer M}

theorem tracks_member_reasons (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits)
    (rp : ir.program.Program) (ra : ir.annotations.Annotations) (sh : plan.Shared)
    (spot : plan.reports.Spot) (d l : Usize) (out : ReportsVec)
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A)
    (indexes : ReportIndexes rp ra P A sh) {dl ll : Nat} (hd : NatRep d dl) (hl : NatRep l ll)
    (ready : w.Covers rp ra P A) :
    w.Tracks out (member_reasons directReports rp ra sh spot d l ((),out))
      (fun state => member_reasons (plan.reports.ReportBuffer.Blanket w.host)
        rp ra sh spot d l (state,out)) := by
  simp only [member_reasons,uncurry]
  by_cases valid : d < rp.definitions.len
  · have found := List.getElem?_eq_getElem ((vec_len_lt _ d).mp valid)
    obtain ⟨D,hD,hdr⟩ := Lemma.Ir.forall₂_getElem? hin.1.1 found
    rw [hd.1] at hD
    simp only [valid,ite_true]
    apply Tracks.read
    intro member call
    cases member with
    | none => exact w.tracks_stay out
    | some mi =>
      rw [declaration_lookup_eq indexes.members d l found] at call
      obtain ⟨o,read,ho⟩ := spec_imp_exists (scopeA_find_member hdr l)
      rw [call,ok.injEq] at read
      subst o
      obtain ⟨m,hm,hit⟩ := ho
      rw [hl.1] at hit
      obtain ⟨rm,hrm,rep⟩ := forall₂_getElem?' hdr.1 hm
      have E : MemEnv rp ra P A d mi dl ll D m _ rm :=
        ⟨hin,hd,hD,found,hdr,hm,hrm,rep,hit,(Lemma.Ir.member_mem_label hit).2⟩
      apply Tracks.bind (tracks_declared_reasons width rp spot d mi _)
      · typing_stop
      intro next wrote
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      apply Tracks.read
      intro walk readWalk
      apply Tracks.read
      intro validRows check
      apply Tracks.branch
      case' negative =>
        simp only [report,bind_ok]
        apply Tracks.push width rfl
        · typing_stop
        · typing_stop
        intro extended
        simp only [uncurry,bind_ok]
      all_goals
        apply Tracks.bind (tracks_typed_reasons physical width E sh indexes ready spot _)
        · typing_stop
        intro next wrote
        simp only [uncurry,bind_ok]
        apply Tracks.bind (tracks_given_reasons width rp sh spot d mi _)
        · typing_stop
        intro next wrote
        simp only [uncurry,bind_ok]
        apply Tracks.bind (tracks_instance_reasons width rp sh spot d mi _)
        · typing_stop
        intro next wrote
        simp only [uncurry,bind_ok]
        apply Tracks.bind (tracks_about width rp sh spot d mi _)
        · typing_stop
        intro next wrote
        simp only [uncurry,bind_ok]
        exact w.tracks_stay next
  · simp only [valid]
    exact w.tracks_stay out

end Lemma.Link.SC.Writer
