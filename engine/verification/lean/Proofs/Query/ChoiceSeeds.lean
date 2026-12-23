module
public import Proofs.Query.SelectedDemand

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {A : Annotations} {w : World} {ρ : Place}
  {Φ : Frame} {test body d : Expr} {ty : Ty} {k : Key}

theorem singleton_choice_read
    (read : MayRead' w ⟨Φ, .choose d [(test, body)] ty⟩ ρ) :
    ρ = ⟨Φ,test⟩ ∨ ρ = ⟨Φ,body⟩ ∨ ρ = ⟨Φ,d⟩ := by
  cases read with
  | step step _ mem =>
    cases step with
    | step s =>
      cases s with
      | choose choice =>
        simp only [List.reverse_singleton] at choice
        cases choice with
        | isTrue | other => simp at mem; tauto
        | isFalse _ next =>
          cases next
          simp at mem
          tauto
    | keys eq => simp at eq
  | listOf h | body h => simp [Expr.bodyOp?] at h
  | pick h => simp [Expr.picksFrom?] at h
  | keyElem h | keyPlace h => simp at h

theorem singleton_choice_guard
    (can : CanValue c A ⟨Φ, .choose d [(test, body)] ty⟩) :
    CanValue c A ⟨Φ, test⟩ := by
  cases can with
  | strict form => cases form
  | choose h =>
    simp only [List.reverse_singleton] at h
    cases h with
    | body hc | rest hc => exact hc

/-- Each reachable operand gets the same viability test. The guard
already passes it whenever the choice can return a value. -/
theorem SelectedDemand.choice_seeds :
    SelectedDemand c A ⟨Φ,.choose d [(test,body)] ty⟩ k ↔
      MayBePresent (c.widening A) ⟨Φ,.choose d [(test,body)] ty⟩ ∧
      CanValue (c.accepting A).ctx A ⟨Φ,.choose d [(test,body)] ty⟩ ∧
      ∃ ρ, MayRead' (c.widening A) ⟨Φ,.choose d [(test,body)] ty⟩ ρ ∧
        CanValue (c.accepting A).ctx A ρ ∧ SourceDemand c A ρ k := by
  rw [SelectedDemand.choice rfl]
  refine and_congr_right fun _ => and_congr_right fun can => ?_
  constructor
  · rintro ⟨x,read,src,rfl | ⟨_,possible⟩⟩
    · exact ⟨_,read,singleton_choice_guard can,src⟩
    · exact ⟨_,read,possible,src⟩
  · rintro ⟨ρ,read,possible,src⟩
    rcases singleton_choice_read read with rfl | rfl | rfl
    · exact ⟨_,read,src,.inl rfl⟩
    · exact ⟨_,read,src,.inr ⟨.inl rfl,possible⟩⟩
    · exact ⟨_,read,src,.inr ⟨.inr rfl,possible⟩⟩

end Lemma.Ir
