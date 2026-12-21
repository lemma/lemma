module
public import Proofs.Reasons.TypingSpecs

/-! `Decide.reasonsTyping` from the reports of each spot (`ProgramPiece`, `MeasurePiece`,
`DefinitionPiece`, `MemberPiece`, `SizePiece`) and the walk of the typing (`NoTypeSpec`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir Lemma.Proofs

namespace Lemma.Link

theorem reasonsTyping_of_pieces (hPr : ProgramPiece) (hMe : MeasurePiece) (hDe : DefinitionPiece)
    (hMb : MemberPiece) (hSz : SizePiece) (hNT : NoTypeSpec) : Decide.reasonsTyping := by
  intro dd P A hrep hP hA dataRoom sh hsh s x hsx out hout
  have hin : PlanInputs dd.program dd.annotations P A :=
    ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hP, hA, dataRoom⟩
  have hshared : TypingShared dd.program dd.annotations P A sh :=
    typing_shared_spec dd.program dd.annotations P A hin sh hsh
  have hroom : out.val.length ≤ tyRoomIn := by
    have := nodeLimit_room.1
    have := nodeLimit_large
    unfold tyRoomIn; omega
  unfold plan.reasons.typing_reasons
  cases s with
  | Program =>
    cases x with
    | program =>
      obtain ⟨out', new, hf, hnew, hare, -⟩ := hPr dd P A hrep hP hA dataRoom out hroom
      obtain ⟨h1, h2, h3⟩ := tyAre_final P A .program _ hsx new _ hare (fun c => Iff.rfl)
      exact ⟨out', by simpa [plan.typing_reasons.reasons] using SC.delivered_ok.mp hf, new, hnew, h1, h2, h3⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Measure i =>
    cases x with
    | measure n =>
      obtain ⟨out', new, hf, hnew, hare, -⟩ := hMe dd P A hrep hP hA i n hsx out hroom
      obtain ⟨h1, h2, h3⟩ := tyAre_final P A (.measure n) _ hsx new _ hare (fun c => Iff.rfl)
      exact ⟨out', by simpa [plan.typing_reasons.reasons] using SC.delivered_ok.mp hf, new, hnew, h1, h2, h3⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Definition d =>
    cases x with
    | definition n =>
      obtain ⟨out', new, hf, hnew, hare, -⟩ := hDe dd P A hrep hP hA sh.members hshared.indexes.members d n hsx out hroom
      obtain ⟨h1, h2, h3⟩ := tyAre_final P A (.definition n) _ hsx new _ hare (fun c => Iff.rfl)
      exact ⟨out', by simpa [plan.typing_reasons.reasons] using SC.delivered_ok.mp hf, new, hnew, h1, h2, h3⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Member d l =>
    cases x with
    | member n k =>
      obtain ⟨out', new, hf, hnew, hare, -⟩ :=
        hMb hNT dd P A hrep hP hA dataRoom sh hshared d l n k hsx.1 hsx.2 out hroom
      obtain ⟨h1, h2, h3⟩ := tyAre_final P A (.member n k) _ hsx new _ hare (fun c => Iff.rfl)
      exact ⟨out', by simpa [plan.typing_reasons.reasons] using SC.delivered_ok.mp hf, new, hnew, h1, h2, h3⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Size d m u =>
    cases x with
    | size a b c =>
      obtain ⟨out', new, hf, hnew, hare, -⟩ :=
        hSz hNT dd P A hrep hP hA dataRoom sh hshared d m u a b c hsx.1 hsx.2.1 hsx.2.2 out hroom
      obtain ⟨h1, h2, h3⟩ := tyAre_final P A (.size a b c) _ hsx new _ hare (fun c => Iff.rfl)
      exact ⟨out', by simpa [plan.typing_reasons.reasons] using SC.delivered_ok.mp hf, new, hnew, h1, h2, h3⟩
    | _ => exact absurd hsx (by simp [SpotRep])

end Lemma.Link
