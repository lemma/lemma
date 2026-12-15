module
public import Proofs.PlacedRank

/-! Theorem 2 for every place of the request (`TotalExists`): an accepted request has an answer that
gives every place of the request an entry, within the bound. The assignment of theorem 2 gives an
outcome to every framed and ranked place, and every place reached through the entries of a good
answer (`PlacedIn`) is one (`placedIn_framedR`); a good answer that leaves such a place without an
entry is extended (`extend_goodR`), and the bound (`answerWithinBound`) ends the extension. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- **Theorem 2, for every place of the request.** An accepted request, for a planned program, has an
answer for every place of the request. -/
theorem totalExists_final (c : Ctx) (A : Annotations) (L : Limits) : TotalExists c A L := by
  intro hS
  obtain ⟨G, hG, hGall, hGdef⟩ := weak_of_progress (c.lower_wf A)
    (fun a b d h h' => c.lower_trans A h h') (progress_rank rankFamilies c A L hS)
    (fun M hM π hsw => sweptRank c A L M hS hM π hsw)
  have hR : ∀ (es new : List Entry) (π : Place), PlacedIn c es π → PlacedIn c (es ++ new) π :=
    fun _ _ _ h => PlacedIn.append h
  have hdef : ∀ es, GoodAnsR c (fun es π => PlacedIn c es π) G es → ∀ π, PlacedIn c es π →
      G π ≠ none := by
    intro es hg π hπ
    have hM : MemoR c A (Memo.ofEntries es) := by
      intro π' o ho
      exact hGall π' o (G_ofEntries hg.1.1 hg.2.2 ho)
    exact hGdef π (placedIn_framedR hS hg.1 hM hπ)
  have main : ∀ k, ∀ es, GoodAnsR c (fun es π => PlacedIn c es π) G es →
      c.prog.bound A L.rows ≤ es.length + k →
      ∃ es', GoodAnsR c (fun es π => PlacedIn c es π) G es' ∧
        ∀ π, PlacedIn c es' π → HasEntry es' π := by
    intro k
    induction k with
    | zero =>
      intro es hg hk
      by_contra hcon
      have hn : ¬ ∀ π, PlacedIn c es π → HasEntry es π := fun hh => hcon ⟨es, hg, hh⟩
      push Not at hn
      obtain ⟨π, hpi, hno⟩ := hn
      obtain ⟨es', hg', hlt⟩ := extend_goodR hR hG hg hpi (hdef es hg π hpi) hno
      have := answerWithinBound c A L hS es' hg'.1 hg'.2.1
      omega
    | succ k ih =>
      intro es hg hk
      by_cases hc : ∀ π, PlacedIn c es π → HasEntry es π
      · exact ⟨es, hg, hc⟩
      · push Not at hc
        obtain ⟨π, hpi, hno⟩ := hc
        obtain ⟨es', hg', hlt⟩ := extend_goodR hR hG hg hpi (hdef es hg π hpi) hno
        exact ih es' hg' (by omega)
  obtain ⟨es, hg, hc⟩ := main (c.prog.bound A L.rows) []
    ⟨⟨by simp, fun (i : Nat) e he => by simp at he⟩, fun (i : Nat) e he => by simp at he,
      fun e he => by simp at he⟩ (by simp)
  exact ⟨es, totalLaw_of_cover hg.1 hg.2.1 hc (answerWithinBound c A L hS es hg.1 hg.2.1)⟩

end Lemma.Ir
