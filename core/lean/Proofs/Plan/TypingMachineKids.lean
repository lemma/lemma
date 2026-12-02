module
public import Proofs.Plan.TypingMachineDefs

/-! The kids of a frame and the request of a frame (`TypingMachineDefs.lean`): a result for the
request is a kid, and a request that has no type makes the expression have no type. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-- A least type for the request is the next kid. -/
theorem TMKidsPre.snoc {P : Program} {Γ Γ' : Scope} {e e' : Expr} {ks : List Ty} {T : Ty}
    (hpre : TMKidsPre P Γ e ks) (hreq : TMReq P Γ e ks e' Γ') (hT : Typed.Least P Γ' e' T) :
    TMKidsPre P Γ e (ks ++ [T]) := by
  unfold TMKidsPre at hpre ⊢
  unfold TMReq at hreq
  split at hpre
  · rename_i hn
    rw [hn] at hreq
    simp only at hreq
    obtain ⟨hlt, hget, rfl⟩ := hreq
    refine ⟨by simp; omega, ?_⟩
    rw [List.length_append, List.length_singleton, List.take_add_one, hget]
    exact List.rel_append hpre.2 (List.Forall₂.cons hT List.Forall₂.nil)
  · rename_i l b hb
    simp only [hb] at hreq ⊢
    rcases hreq with ⟨rfl, rfl, rfl⟩ | ⟨kl, E0, rfl, hE, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨T, rfl, hT⟩)
    · rcases hpre with h | ⟨kl', h, hl⟩ | ⟨kl', kb, E0', h, _⟩
      · cases h
      · simp only [List.cons.injEq, and_true] at h
        subst h
        exact Or.inr (Or.inr ⟨kl, T, E0, rfl, hl, hE, hT⟩)
      · cases h

/-- A request that has no type makes the expression have none. -/
theorem TMKidsPre.fail {P : Program} {Γ Γ' : Scope} {e e' : Expr} {ks : List Ty}
    (hwf : Scope.WF P Γ) (hpre : TMKidsPre P Γ e ks) (hreq : TMReq P Γ e ks e' Γ')
    (hN : Typing.NoType P Γ' e') : Typing.NoType P Γ e := by
  obtain ⟨hp1, hp2⟩ := Typing.partsFail_proof P Γ e hwf
  unfold TMKidsPre at hpre
  unfold TMReq at hreq
  split at hpre
  · rename_i hn
    rw [hn] at hreq
    simp only at hreq
    obtain ⟨hlt, hget, rfl⟩ := hreq
    exact hp1 hn e' (List.mem_of_getElem? hget) hN
  · rename_i l b hb
    simp only [hb] at hreq
    obtain ⟨h1, h2, h3⟩ := hp2 l b hb
    rcases hreq with ⟨rfl, rfl, rfl⟩ | ⟨kl, E0, rfl, hE, rfl, rfl⟩
    · exact h1 hN
    · rcases hpre with h | ⟨kl', h, hl⟩ | ⟨kl', kb, E0', h, _⟩
      · cases h
      · simp only [List.cons.injEq, and_true] at h
        subst h
        exact h3 kl E0 hl hE hN
      · cases h

end Lemma.Link
