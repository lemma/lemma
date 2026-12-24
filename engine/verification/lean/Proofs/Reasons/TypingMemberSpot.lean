module
public import Proofs.Plan.RowArguments
public import Proofs.Plan.ReportsAnnAll
public import Proofs.Reasons.TypingMemberGiven

/-! The spot of the expression of a member: `member_reasons` (`MemberPiece`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

theorem memberFails_class {P : Program} {A : Annotations} {d : Nat} {m : MemberDecl} {c : Reason}
    (hf : P.MemberFails A d m c) :
    ((c = .declaredTypeNotWellFormed ∨ c = .rowMemberType ∨ c = .rowFallbackNotEmpty ∨ c = .rowArguments) ∨
      (c = .declaredTypeMismatch ∨ ∃ ns, c = .noType ns) ∨
      (c = .givenNotWhole ∨ c = .givenLabelMismatch) ∨
      (c = .instanceNotBound ∨ c = .requestMakesInstance) ∨
      (c = .aboutMissing ∨ c = .givenAboutOther)) := by
  cases c <;> first | exact hf.elim | simp

theorem member_q_iff {P : Program} {A : Annotations} {dl ll : Nat} {D : Definition}
    {m : MemberDecl} (hD : P.definitions[dl]? = some D) (hm : D.member ll = some m) (c : Reason) :
    ((((P.MemberFails A dl m c ∧ (c = .declaredTypeNotWellFormed ∨ c = .rowMemberType ∨
          c = .rowFallbackNotEmpty ∨ c = .rowArguments) ∨
        (c = .declaredTypeMismatch ∨ ∃ ns, c = .noType ns) ∧ TyQ P A (.member dl ll) c) ∨
      P.MemberFails A dl m c ∧ (c = .givenNotWhole ∨ c = .givenLabelMismatch)) ∨
      P.MemberFails A dl m c ∧ (c = .instanceNotBound ∨ c = .requestMakesInstance)) ∨
      P.MemberFails A dl m c ∧ (c = .aboutMissing ∨ c = .givenAboutOther)) ↔
      TyQ P A (.member dl ll) c := by
  have hn : ∀ {c : Reason}, P.MemberFails A dl m c → (c ≠ .declaredTypeMismatch ∧ ∀ ns, c ≠ .noType ns) →
      TyQ P A (.member dl ll) c := fun {c} hf ⟨h1, h2⟩ =>
    (tyq_member hD hm c).mpr ⟨hf,
      fun h => by cases c <;> first | exact hf.elim | simp_all [Reason.WalksExpression]⟩
  constructor
  · rintro ((((⟨hf, hc⟩ | ⟨-, hq⟩) | ⟨hf, hc⟩) | ⟨hf, hc⟩) | ⟨hf, hc⟩)
    · exact hn hf (by rcases hc with rfl | rfl | rfl | rfl <;> simp)
    · exact hq
    · exact hn hf (by rcases hc with rfl | rfl <;> simp)
    · exact hn hf (by rcases hc with rfl | rfl <;> simp)
    · exact hn hf (by rcases hc with rfl | rfl <;> simp)
  · intro hq
    have hf := ((tyq_member hD hm c).mp hq).1
    rcases memberFails_class hf with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hf, h⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hq⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hf, h⟩))
    · exact Or.inl (Or.inr ⟨hf, h⟩)
    · exact Or.inr ⟨hf, h⟩
    
theorem memberPiece_proof : MemberPiece := by
  intro hNT dd P A rep hP hA dataRoom sh hshared d l dl ll hd hl out hroom
  have hin : PlanInputs dd.program dd.annotations P A :=
    ⟨rep.1, rep.2.1, rep.2.2.1, rep.2.2.2.1, hP, hA, dataRoom⟩
  have hmax := nodeLimit_room.1
  have large := nodeLimit_large
  unfold tyRoomIn at hroom
  suffices hS : Spec' (SC.delivered (plan.typing_reasons.member_reasons SC.directReports dd.program dd.annotations sh
      (plan.reports.Spot.Member d l) d l ((),out))) (fun out' => ∃ new, out'.val = out.val ++ new ∧
        TyAre (MemberLt P A dl ll) (plan.reports.Spot.Member d l) (TyF P A (.member dl ll)) new
          (TyQ P A (.member dl ll)) ∧ new.length ≤ tyRoomNew) by
    obtain ⟨o, h1, new, h2, h3, h4⟩ := hS
    exact ⟨o, new, h1, h2, h3, h4⟩
  unfold plan.typing_reasons.member_reasons
  simp only [uncurry]
  have hQe : ∀ (hnone : ∀ c, ¬ TyQ P A (.member dl ll) c),
      Spec' (ok out) (fun out' => ∃ new, out'.val = out.val ++ new ∧
        TyAre (MemberLt P A dl ll) (plan.reports.Spot.Member d l) (TyF P A (.member dl ll)) new
          (TyQ P A (.member dl ll)) ∧ new.length ≤ tyRoomNew) := by
    intro hnone
    refine Spec'.of_ok ⟨[], by simp, (TyAre.nil _ _).congr (fun c => ?_), by simp⟩
    exact ⟨False.elim, fun h => hnone c h⟩
  by_cases hdlt : d < alloc.vec.Vec.len dd.program.definitions
  · simp only [hdlt, ↓reduceIte]
    have hdl' : d.val < dd.program.definitions.val.length := (vec_len_lt _ d).mp hdlt
    have hget : dd.program.definitions.val[d.val]? = some dd.program.definitions.val[d.val] :=
      List.getElem?_eq_getElem hdl'
    obtain ⟨D, hD', hdr⟩ := Lemma.Ir.forall₂_getElem? hin.1.1 hget
    have hD : P.definitions[dl]? = some D := by rw [← hd.1]; exact hD'
    have hrd' : dd.program.definitions.val[d.val]? = some dd.program.definitions.val[d.val] := hget
    rw [declaration_lookup_eq hshared.indexes.members d l hrd']
    obtain ⟨o, ho1, ho⟩ := spec_imp_exists (scopeA_find_member hdr l)
    rw [ho1]
    simp only [bind_ok]
    cases o with
    | none =>
      simp only [SC.delivered_value]
      rw [hl.1] at ho
      refine hQe (fun c hq => ?_)
      obtain ⟨⟨D', m', hD', hm', -⟩, -⟩ := hq
      rw [hD] at hD'; cases hD'
      rw [hm'] at ho; cases ho
    | some mi =>
      simp only []
      obtain ⟨m', hm', hmm'⟩ := ho
      rw [hl.1] at hmm'
      obtain ⟨rm, hrm, hmrep⟩ := forall₂_getElem?' hdr.1 hm'
      have E : MemEnv dd.program dd.annotations P A d mi dl ll D m' dd.program.definitions.val[d.val] rm :=
        ⟨hin, hd, hD, hrd', hdr, hm', hrm, hmrep, hmm', (Lemma.Ir.member_mem_label hmm').2⟩
      obtain ⟨outD,call1,hDcl⟩ := declared_acc E (plan.reports.Spot.Member d l) out (by omega)
      rw [SC.delivered_ok.mp call1]
      simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      have declared := hDcl.length
      obtain ⟨walk,get,contents⟩ := definitionWalk_at hshared.indexes.walks E.hd E.hD
      have allRanks := annRepAll_of rep.2.2.1 rep.2.2.2.2 hA
      obtain ⟨okRows,runRows,validRows⟩ := spec_imp_exists (row_arguments_ok_spec hin allRanks
        (index := some sh.members) (by intro t h; cases h; exact hshared.indexes.members)
        (roots := some sh.roots) (by intro t h; cases h; exact hshared.indexes.roots)
        (es := alloc.vec.Vec.deref walk.walk.entries) (by rw [deref_val]; exact contents.1)
        E.hd E.hD E.hm)
      simp only [HeapSpec.vec_index_ok get,runRows,bind_ok]
      have violation : okRows = true ↔ ¬ P.MemberFails A dl m' .rowArguments := by
        simpa [Program.MemberFails] using validRows
      obtain ⟨out1,emit,acc⟩ := hDcl.push_unless okRows _ violation .RowArguments .rowArguments
        trivial false ⟨by simp,fun h => absurd h (tyf_member_not (by simp) (by simp))⟩
        (by rintro c ⟨-, rfl | rfl | rfl⟩ <;> exact RLt.clause (by simp [Reason.slot])) (by omega)
      have h1 := acc.congr (Q' := fun c => P.MemberFails A dl m' c ∧
        (c = .declaredTypeNotWellFormed ∨ c = .rowMemberType ∨ c = .rowFallbackNotEmpty ∨
         c = .rowArguments)) (by
          intro c
          by_cases eq : c = .rowArguments
          · subst c; simp
          · simp only [eq,or_false,false_and])
      simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.report,
        Std.bind_assoc,uncurry,bind_ok]
      rw [SC.report_else_eq]
      case same => rfl
      rw [emit]
      simp only [bind_ok]
      have l1 := h1.length
      obtain ⟨out2,call2,h2⟩ := typed_acc hNT E sh hshared.indexes (plan.reports.Spot.Member d l) out1 (by omega)
      rw [SC.delivered_ok.mp call2]
      simp only [bind_ok,uncurry]
      have l2 := h2.length
      obtain ⟨out3,call3,h3⟩ := given_acc E sh hshared (plan.reports.Spot.Member d l) out2 (by omega)
      rw [SC.delivered_ok.mp call3]
      simp only [bind_ok,uncurry]
      have l3 := h3.length
      obtain ⟨out4,call4,h4⟩ := instance_acc E sh hshared.facts (plan.reports.Spot.Member d l) out3 (by omega)
      rw [SC.delivered_ok.mp call4]
      simp only [bind_ok,uncurry]
      have l4 := h4.length
      obtain ⟨out5,call5,h5⟩ := about_acc E sh hshared.indexes (plan.reports.Spot.Member d l) out4 (by omega)
      rw [SC.delivered_ok.mp call5]
      simp only [bind_ok,uncurry,SC.delivered_value]
      apply Spec'.of_ok
      have hh := ((((h1.trans h2 (by
          rintro c c' ⟨-, hc⟩ ⟨hc2, -⟩
          rcases hc with rfl | rfl | rfl | rfl <;> rcases hc2 with rfl | ⟨ns, rfl⟩ <;> exact RLt.clause (by simp [Reason.slot]))).trans h3 (by
          rintro c c' (⟨-, hc⟩ | ⟨hc2, -⟩) ⟨-, hc3⟩
          · rcases hc with rfl | rfl | rfl | rfl <;> rcases hc3 with rfl | rfl <;> exact RLt.clause (by simp [Reason.slot])
          · rcases hc2 with rfl | ⟨ns, rfl⟩ <;> rcases hc3 with rfl | rfl <;> exact RLt.clause (by simp [Reason.slot]))).trans h4 (by
          rintro c c' ((⟨-, hc⟩ | ⟨hc2, -⟩) | ⟨-, hc3⟩) ⟨-, hc4⟩
          · rcases hc with rfl | rfl | rfl | rfl <;> rcases hc4 with rfl | rfl <;> exact RLt.clause (by simp [Reason.slot])
          · rcases hc2 with rfl | ⟨ns, rfl⟩ <;> rcases hc4 with rfl | rfl <;> exact RLt.clause (by simp [Reason.slot])
          · rcases hc3 with rfl | rfl <;> rcases hc4 with rfl | rfl <;> exact RLt.clause (by simp [Reason.slot]))).trans h5 (by
          rintro c c' (((⟨-, hc⟩ | ⟨hc2, -⟩) | ⟨-, hc3⟩) | ⟨-, hc4⟩) ⟨-, hc5⟩
          · rcases hc with rfl | rfl | rfl | rfl <;> rcases hc5 with rfl | rfl <;> exact RLt.clause (by simp [Reason.slot])
          · rcases hc2 with rfl | ⟨ns, rfl⟩ <;> rcases hc5 with rfl | rfl <;> exact RLt.clause (by simp [Reason.slot])
          · rcases hc3 with rfl | rfl <;> rcases hc5 with rfl | rfl <;> exact RLt.clause (by simp [Reason.slot])
          · rcases hc4 with rfl | rfl <;> rcases hc5 with rfl | rfl <;> exact RLt.clause (by simp [Reason.slot])))
      obtain ⟨new, hnew, hare, hlen⟩ := hh
      refine ⟨new, hnew, hare.congr (fun c => member_q_iff E.hD E.hmem c), ?_⟩
      unfold tyRoomNew
      have hnr := nodeLimit_room
      have hnl := nodeLimit_large
      omega
  · simp only [hdlt, ↓reduceIte, SC.delivered_value]
    refine hQe (fun c hq => ?_)
    obtain ⟨⟨D', m', hD', -, -⟩, -⟩ := hq
    have h1 : ¬ d.val < dd.program.definitions.val.length := fun h => hdlt ((vec_len_lt _ d).mpr h)
    have h2 : dd.program.definitions.val.length = P.definitions.length := rep.1.1.length_eq
    have := (List.getElem?_eq_some_iff.mp hD').1
    have h3 := hd.1
    omega

end Lemma.Link
