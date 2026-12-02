module
public import Proofs.Reasons.TypingMemberGiven

/-! The spot of the expression of a member: `member_reasons` (`MemberPiece`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

theorem memberFails_class {P : Program} {A : Annotations} {d : Nat} {m : MemberDecl} {c : Reason}
    (hf : P.MemberFails A d m c) :
    ((c = .declaredTypeNotWellFormed ∨ c = .rowMemberType ∨ c = .rowFallbackNotEmpty) ∨
      (c = .declaredTypeMismatch ∨ ∃ ns, c = .noType ns) ∨
      (c = .givenNotWhole ∨ c = .givenLabelMismatch) ∨
      (c = .instanceNotBound ∨ c = .requestMakesInstance) ∨
      (c = .aboutMissing ∨ c = .givenAboutOther)) := by
  cases c <;> first | exact hf.elim | simp

theorem member_q_iff {P : Program} {A : Annotations} {L : Limits} {dl ll : Nat} {D : Definition}
    {m : MemberDecl} (hD : P.definitions[dl]? = some D) (hm : D.member ll = some m) (c : Reason) :
    ((((P.MemberFails A dl m c ∧ (c = .declaredTypeNotWellFormed ∨ c = .rowMemberType ∨
          c = .rowFallbackNotEmpty) ∨
        (c = .declaredTypeMismatch ∨ ∃ ns, c = .noType ns) ∧ TyQ P A L (.member dl ll) c) ∨
      P.MemberFails A dl m c ∧ (c = .givenNotWhole ∨ c = .givenLabelMismatch)) ∨
      P.MemberFails A dl m c ∧ (c = .instanceNotBound ∨ c = .requestMakesInstance)) ∨
      P.MemberFails A dl m c ∧ (c = .aboutMissing ∨ c = .givenAboutOther)) ↔
      TyQ P A L (.member dl ll) c := by
  have hn : ∀ {c : Reason}, P.MemberFails A dl m c → (c ≠ .declaredTypeMismatch ∧ ∀ ns, c ≠ .noType ns) →
      TyQ P A L (.member dl ll) c := fun {c} hf ⟨h1, h2⟩ =>
    (tyq_member hD hm c).mpr ⟨hf, fun h => by cases c <;> first | exact hf.elim | simp_all [Reason.InExpression],
      fun h => by cases c <;> first | exact hf.elim | simp_all [Reason.WalksExpression]⟩
  constructor
  · rintro ((((⟨hf, hc⟩ | ⟨-, hq⟩) | ⟨hf, hc⟩) | ⟨hf, hc⟩) | ⟨hf, hc⟩)
    · exact hn hf (by rcases hc with rfl | rfl | rfl <;> simp)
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
  intro hNT dd P A L rep hP hA hL sh hshared d l dl ll hd hl out hroom
  have hin : PlanInputs dd.program dd.annotations P A :=
    ⟨rep.1, rep.2.1, rep.2.2.1, rep.2.2.2.1, hP, hA⟩
  have hmax := usize_max_64 hP.1
  have hnl : nameLimit = 2 ^ 32 := rfl
  have hroom' : out.val.length ≤ 2 ^ 63 + 2 ^ 40 := hroom
  suffices hS : Spec' (plan.typing_reasons.member_reasons dd.program dd.annotations sh
      (plan.reports.Spot.Member d l) d l out) (fun out' => ∃ new, out'.val = out.val ++ new ∧
        TyAre (plan.reports.Spot.Member d l) (TyF P A L (.member dl ll)) new
          (TyQ P A L (.member dl ll)) ∧ new.length ≤ tyRoomNew) by
    obtain ⟨o, h1, new, h2, h3, h4⟩ := hS
    exact ⟨o, new, h1, h2, h3, h4⟩
  unfold plan.typing_reasons.member_reasons
  have hNew : ∀ n : Nat, n ≤ 2 ^ 33 → n ≤ tyRoomNew := by intro n h; unfold tyRoomNew; omega
  have hQe : ∀ (hnone : ∀ c, ¬ TyQ P A L (.member dl ll) c),
      Spec' (ok out) (fun out' => ∃ new, out'.val = out.val ++ new ∧
        TyAre (plan.reports.Spot.Member d l) (TyF P A L (.member dl ll)) new
          (TyQ P A L (.member dl ll)) ∧ new.length ≤ tyRoomNew) := by
    intro hnone
    refine Spec'.of_ok ⟨[], by simp, (TyAre.nil _ _).congr (fun c => ?_), by simp⟩
    exact ⟨False.elim, fun h => hnone c h⟩
  by_cases hdlt : d < alloc.vec.Vec.len dd.program.definitions
  · simp only [hdlt, ↓reduceIte]
    have hdl' : d.val < dd.program.definitions.val.length := (vec_len_lt _ d).mp hdlt
    have hget : dd.program.definitions.val[d.val]? = some dd.program.definitions.val[d.val] :=
      List.getElem?_eq_getElem hdl'
    obtain ⟨D, hD', hdr⟩ := forall₂_getElem? hin.1.1 hget
    have hD : P.definitions[dl]? = some D := by rw [← hd.1]; exact hD'
    have hrd' : dd.program.definitions.val[d.val]? = some dd.program.definitions.val[d.val] := hget
    rw [vecIndexOk _ _ hrd']
    simp only [bind_ok]
    obtain ⟨o, ho1, ho⟩ := spec_imp_exists (scopeA_find_member hdr l)
    rw [ho1]
    simp only [bind_ok]
    cases o with
    | none =>
      simp only []
      rw [hl.1] at ho
      refine hQe (fun c hq => ?_)
      obtain ⟨⟨D', m', hD', hm', -⟩, -, -⟩ := hq
      rw [hD] at hD'; cases hD'
      rw [hm'] at ho; cases ho
    | some mi =>
      simp only []
      obtain ⟨m', hm', hmm'⟩ := ho
      rw [hl.1] at hmm'
      obtain ⟨rm, hrm, hmrep⟩ := forall₂_getElem?' hdr.1 hm'
      have E : MemEnv dd.program dd.annotations P A d mi dl ll D m' dd.program.definitions.val[d.val] rm :=
        ⟨hin, hd, hD, hrd', hdr, hm', hrm, hmrep, hmm', (member_of_find hmm').2⟩
      have hb : out.val.length ≤ 2 ^ 63 + 2 ^ 40 := hroom
      refine Spec'.bind (declared_acc (L := L) E _ out (by omega)) ?_
      intro out1 h1
      have l1 := h1.length
      refine Spec'.bind (typed_acc (L := L) hNT E sh hshared _ out1 (by omega)) ?_
      intro out2 h2
      have l2 := h2.length
      refine Spec'.bind (given_acc (L := L) E _ out2 (by omega)) ?_
      intro out3 h3
      have l3 := h3.length
      refine Spec'.bind (instance_acc (L := L) E sh hshared.facts _ out3 (by omega)) ?_
      intro out4 h4
      have l4 := h4.length
      refine Spec'.mono (about_acc (L := L) E _ out4 (by omega)) ?_
      intro out5 h5
      have hh := ((((h1.trans h2 (by
          rintro c ⟨-, hc⟩ ⟨hc2, -⟩
          rcases hc with rfl | rfl | rfl <;> rcases hc2 with h | ⟨ns, h⟩ <;> cases h)).trans h3 (by
          rintro c (⟨-, hc⟩ | ⟨hc2, -⟩) ⟨-, hc3⟩
          · rcases hc with rfl | rfl | rfl <;> rcases hc3 with h | h <;> cases h
          · rcases hc2 with rfl | ⟨ns, rfl⟩ <;> rcases hc3 with h | h <;> cases h)).trans h4 (by
          rintro c ((⟨-, hc⟩ | ⟨hc2, -⟩) | ⟨-, hc3⟩) ⟨-, hc4⟩
          · rcases hc with rfl | rfl | rfl <;> rcases hc4 with h | h <;> cases h
          · rcases hc2 with rfl | ⟨ns, rfl⟩ <;> rcases hc4 with h | h <;> cases h
          · rcases hc3 with rfl | rfl <;> rcases hc4 with h | h <;> cases h)).trans h5 (by
          rintro c (((⟨-, hc⟩ | ⟨hc2, -⟩) | ⟨-, hc3⟩) | ⟨-, hc4⟩) ⟨-, hc5⟩
          · rcases hc with rfl | rfl | rfl <;> rcases hc5 with h | h <;> cases h
          · rcases hc2 with rfl | ⟨ns, rfl⟩ <;> rcases hc5 with h | h <;> cases h
          · rcases hc3 with rfl | rfl <;> rcases hc5 with h | h <;> cases h
          · rcases hc4 with rfl | rfl <;> rcases hc5 with h | h <;> cases h))
      obtain ⟨new, hnew, hare, hlen⟩ := hh
      refine ⟨new, hnew, hare.congr (fun c => member_q_iff E.hD E.hmem c), ?_⟩
      unfold tyRoomNew
      unfold nameLimit at hlen
      omega
  · simp only [hdlt, ↓reduceIte]
    refine hQe (fun c hq => ?_)
    obtain ⟨⟨D', m', hD', -, -⟩, -, -⟩ := hq
    have h1 : ¬ d.val < dd.program.definitions.val.length := fun h => hdlt ((vec_len_lt _ d).mpr h)
    have h2 : dd.program.definitions.val.length = P.definitions.length := rep.1.1.length_eq
    have := (List.getElem?_eq_some_iff.mp hD').1
    have h3 := hd.1
    omega

end Lemma.Link
