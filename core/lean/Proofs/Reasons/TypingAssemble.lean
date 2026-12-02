module
public import Proofs.Reasons.TypingSpecs

/-! `Decide.reasonsTyping` from the reports of each spot (`ProgramPiece`, `MeasurePiece`,
`DefinitionPiece`, `MemberPiece`, `SizePiece`) and the walk of the typing (`NoTypeSpec`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir Lemma.Proofs

namespace Lemma.Link

theorem reasonsTyping_of_pieces (hPr : ProgramPiece) (hMe : MeasurePiece) (hDe : DefinitionPiece)
    (hMb : MemberPiece) (hSz : SizePiece) (hNT : NoTypeSpec) : Decide.reasonsTyping := by
  intro dd P A L hrep hP hA hL sh hsh s x hsx out hout
  have hin : PlanInputs dd.program dd.annotations P A :=
    ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hP, hA⟩
  have hshared : TypingShared dd.program dd.annotations P A sh :=
    typing_shared_spec dd.program dd.annotations P A L dd.limits hin hrep.2.2.2.2.2 sh hsh
  have hroom : out.val.length ≤ tyRoomIn := by unfold tyRoomIn; omega
  unfold plan.reasons.typing_reasons
  cases s with
  | Program =>
    cases x with
    | program =>
      obtain ⟨out', new, hf, hnew, hare, -⟩ := hPr dd P A L hrep hP hA hL out hroom
      obtain ⟨h1, h2, h3⟩ := tyAre_final P A L .program _ hsx new _ hare (fun c => Iff.rfl)
      exact ⟨out', by simpa [plan.typing_reasons.reasons] using hf, new, hnew, h1, h2, h3⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Measure i =>
    cases x with
    | measure n =>
      obtain ⟨out', new, hf, hnew, hare, -⟩ := hMe dd P A L hrep hP hA hL i n hsx out hroom
      obtain ⟨h1, h2, h3⟩ := tyAre_final P A L (.measure n) _ hsx new _ hare (fun c => Iff.rfl)
      exact ⟨out', by simpa [plan.typing_reasons.reasons] using hf, new, hnew, h1, h2, h3⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Definition d =>
    cases x with
    | definition n =>
      obtain ⟨out', new, hf, hnew, hare, -⟩ := hDe dd P A L hrep hP hA hL d n hsx out hroom
      obtain ⟨h1, h2, h3⟩ := tyAre_final P A L (.definition n) _ hsx new _ hare (fun c => Iff.rfl)
      exact ⟨out', by simpa [plan.typing_reasons.reasons] using hf, new, hnew, h1, h2, h3⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Member d l =>
    cases x with
    | member n k =>
      obtain ⟨out', new, hf, hnew, hare, -⟩ :=
        hMb hNT dd P A L hrep hP hA hL sh hshared d l n k hsx.1 hsx.2 out hroom
      obtain ⟨h1, h2, h3⟩ := tyAre_final P A L (.member n k) _ hsx new _ hare (fun c => Iff.rfl)
      exact ⟨out', by simpa [plan.typing_reasons.reasons] using hf, new, hnew, h1, h2, h3⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Size d m u =>
    cases x with
    | size a b c =>
      obtain ⟨out', new, hf, hnew, hare, -⟩ :=
        hSz hNT dd P A L hrep hP hA hL sh hshared d m u a b c hsx.1 hsx.2.1 hsx.2.2 out hroom
      obtain ⟨h1, h2, h3⟩ := tyAre_final P A L (.size a b c) _ hsx new _ hare (fun c => Iff.rfl)
      exact ⟨out', by simpa [plan.typing_reasons.reasons] using hf, new, hnew, h1, h2, h3⟩
    | _ => exact absurd hsx (by simp [SpotRep])

end Lemma.Link
