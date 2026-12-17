module
public import Proofs.TypeSound.Main1

/-! Type soundness, the global part, second half: the induction along an answer. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem Memo.ofEntries_snoc {l : List Entry} {e : Entry} {π : Place} {o : Outcome}
    (h : Memo.ofEntries (l ++ [e]) π = some o) :
    Memo.ofEntries l π = some o ∨ (e.place = π ∧ o = e.outcome) := by
  unfold Memo.ofEntries at h ⊢
  rw [List.find?_append] at h
  cases hf : l.find? (fun x => decide (x.place = π)) with
  | some x =>
    rw [hf] at h
    left
    simpa using h
  | none =>
    rw [hf] at h
    right
    by_cases hp : e.place = π
    · simp [List.find?, hp] at h
      exact ⟨hp, h.symm⟩
    · simp [List.find?, hp] at h

/-- The places of literals of the first entries of an answer hold their literals. -/
theorem lit_take {c : Ctx} {es : List Entry} (hA : IsAnswer c es) :
    ∀ i, LitMemo (Memo.ofEntries (es.take i)) := by
  intro i
  induction i with
  | zero =>
    intro Φ q o h
    simp [Memo.ofEntries] at h
  | succ i ih =>
    by_cases hi : i < es.length
    · have he : es[i]? = some es[i] := by simp [hi]
      have hstep := hA.2 i es[i] he
      rw [List.take_add_one, he]
      intro Φ q o hπ
      simp only [Option.toList_some] at hπ
      rcases Memo.ofEntries_snoc hπ with h1 | ⟨h1, h2⟩
      · exact ih Φ q o h1
      · subst h2
        rw [h1] at hstep
        generalize es[i].outcome = oo at hstep ⊢
        generalize es[i].reads = rr at hstep
        cases hstep
        rfl
    · have h1 : es.length ≤ i := by omega
      rw [List.take_of_length_le h1] at ih
      rw [List.take_of_length_le (by omega)]
      exact ih

/-- The outcomes of the places of the first entries of an answer are typed, when their frames and
expressions are. -/
theorem soundIn_take {mode : LengthMode} (I : InfraFor mode) (F : FamiliesFor mode) {c : Ctx} {A : Annotations} {L : Limits}
    (hS : mode.check c A L) {es : List Entry} (hA : IsAnswer c es) :
    ∀ i, SoundInFor mode c A (Memo.ofEntries (es.take i)) := by
  intro i
  induction i with
  | zero =>
    intro π o h
    simp [Memo.ofEntries] at h
  | succ i ih =>
    by_cases hi : i < es.length
    · have he : es[i]? = some es[i] := by simp [hi]
      have hstep := hA.2 i es[i] he
      rw [List.take_add_one, he]
      intro π o hπ d Γ a ns T hF hocc ht
      simp only [Option.toList_some] at hπ
      rcases Memo.ofEntries_snoc hπ with h1 | ⟨h1, h2⟩
      · exact ih π o h1 d Γ a ns T hF hocc ht
      · subst h2
        rw [← h1] at hF hocc ht ⊢
        exact stepSound I F ⟨hS, hF, ih, lit_take hA i⟩ hocc ht hstep
    · have h1 : es.length ≤ i := by omega
      rw [List.take_of_length_le h1] at ih
      rw [List.take_of_length_le (by omega)]
      exact ih

end Lemma.Ir
