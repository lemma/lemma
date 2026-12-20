module
public import Proofs.Encode.IntakePaths3
public import Proofs.Encode.IntakeSealed

/-! The keys of members (`Evidence.KeyOf`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem keyOf_snoc (ev : Evidence) (P : Program) (p : Key) (l : Nat) :
    ev.KeyOf P (p ++ [.label l]) ↔ ∃ d D m, ev.site p = some d ∧ P.definitions[d]? = some D ∧
      D.member l = some m ∧ m.expr.IsGiven ∧ m.ty.Suppliable ∧ ¬ ev.Sealed p l := by
  constructor
  · rintro ⟨p', l', d, D, m, h, hs, hD, hm, hg, ht, hn⟩
    have := List.append_inj' h (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨d, D, m, hs, hD, hm, hg, ht, hn⟩
  · rintro ⟨d, D, m, hs, hD, hm, hg, ht, hn⟩
    exact ⟨p, l, d, D, m, rfl, hs, hD, hm, hg, ht, hn⟩

theorem keyOf_last {ev : Evidence} {P : Program} {k : Key} (h : ev.KeyOf P k) :
    ∃ p l, k = p ++ [.label l] := by
  obtain ⟨p, l, _, _, _, hk, _⟩ := h
  exact ⟨p, l, hk⟩
end Lemma.Link.Encode
