module
public import Proofs.Reasons.SizeDefReports

/-! The reasons of the size of a program as the sets of its parts. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RS

theorem qtot_iff (P : Program) (A : Annotations) (c : Reason) :
    (P.TooLargeFails A c ∧ (c.InExpression → ¬ P.TooManyOccurrences A) ∧
      (c.WalksExpression → Spot.RootFits P A .program)) ↔
    ((c = .tooManyDefinitions ∧ largest < P.definitions.length) ∨
      (c = .tooManyMeasures ∧ largest < P.measures.length) ∨
      (c = .tooManyOccurrences ∧ P.TooLargeFails A .tooManyOccurrences) ∨
      (c = .tooManyBodyOccurrences ∧ P.TooLargeFails A .tooManyBodyOccurrences) ∨
      (∃ d, d < P.definitions.length ∧ QDef P A (¬ P.TooManyOccurrences A) d c) ∨
      (c = .tooManyIndexPairs ∧ indexLimit < P.indexPairs A)) := by
  have hdlt : ∀ d (D : Definition), P.definitions[d]? = some D → d < P.definitions.length :=
    fun d D h => (List.getElem?_eq_some_iff.mp h).1
  cases c <;> simp [Program.TooLargeFails, Reason.InExpression, Reason.WalksExpression,
    Spot.RootFits, QDef]
  case tooManyMembers =>
    intro x hx
    exact fun _ => hdlt _ x hx
  case tooManyRows =>
    intro x hx
    exact fun _ _ _ => hdlt _ x hx
  case tooManyOperands =>
    constructor
    · rintro ⟨⟨D, hD, h⟩, hn⟩
      exact ⟨hdlt _ D hD, hn, D, hD, h⟩
    · rintro ⟨-, hn, D, hD, h⟩
      exact ⟨⟨D, hD, h⟩, hn⟩
  case lengthTooLong =>
    constructor
    · rintro ⟨⟨D, hD, h⟩, hn⟩
      exact ⟨hdlt _ D hD, hn, D, hD, h⟩
    · rintro ⟨-, hn, D, hD, h⟩
      exact ⟨⟨D, hD, h⟩, hn⟩


theorem qdef_unique (P : Program) (A : Annotations) (p p' : Prop) (d d' : Nat) (c : Reason)
    (h : QDef P A p d c) (h' : QDef P A p' d' c) : d = d' := by
  cases c <;> simp only [QDef] at h h' <;> exact h.1.symm.trans h'.1

end Lemma.Link.RS
