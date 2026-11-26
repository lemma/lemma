import Proofs.Meaning
import Proofs.MeaningLimits

/-! List keys (`CORE.md` 12, theorem 9). Keys within the limits match values, and what makes an
index gives it distinct entries. None of this rests on soundness. -/

namespace Lemma.Meaning

namespace MeaningKeys

/-- A part within the limits is in order, and is not empty. -/
theorem part_within_inOrder {p : Part} (h : p.Within) : p.InOrder ∧ ¬ p.Empty := by
  cases p with
  | one v => exact ⟨trivial, id⟩
  | range a b =>
    obtain ⟨-, -, h⟩ := h
    exact ⟨⟨.lt, h, by simp⟩, fun he => by cases h.symm.trans he⟩

/-- A key within the limits matches some values. -/
theorem key_within_matched {key : List Part} (h : ∀ p ∈ key, p.Within) : ∃ vs, Matches key vs :=
  key_matched (fun p hp => (part_within_inOrder (h p hp)).1)
    fun ⟨p, hp, he⟩ => (part_within_inOrder (h p hp)).2 he

/-- The entries of a typed index are distinct. -/
theorem typed_distinct {P : Program} {S : Signature} {σ : Request} {Φ : Frame} {T : Ty}
    {es : List (Instance × List Part)} (h : ValueTyped P S σ Φ (.index es) T) : Distinct es := by
  cases h with
  | item h => cases h with | index _ _ hd _ _ => exact hd

end MeaningKeys

open MeaningTypes MeaningKeys in
/-- Every key of an index of a site that an evaluation reaches, or of an element of a list there,
matches some values, and no values match the keys of two of its entries. -/
theorem keys_kept {P : Program} {S : Signature} {σ : Request} : KeysKept P S σ := by
  intro hP hσ s v es hs hv hu
  cases reached_good hP hσ hs hv hu with
  | index _ hw hd => exact ⟨fun e he => key_within_matched (hw e he), hd⟩

end Lemma.Meaning
