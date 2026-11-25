import Proofs.Meaning
import Proofs.MeaningTypesSteps

/-! List keys (`CORE.md` 12, theorem 9). Keys within the limits match values, and the type of an index
says that its entries are distinct. -/

namespace Lemma.Meaning

namespace MeaningKeys

open MeaningTypes

variable {P : Program} {S : Signature} {σ : Request}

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
theorem typed_distinct {Φ : Frame} {T : Ty} {es : List (Instance × List Part)}
    (h : ValueTyped P S σ Φ (.index es) T) : Distinct es := by
  cases h with
  | item h => cases h with | index _ _ hd _ _ => exact hd

/-- What a typed value yields is typed. -/
theorem yields_typed (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {v u : Value}
    {T : Ty} (h : Yields P σ v u) (hv : ValueTyped P S σ Φ v T) :
    ∃ Φ T, ValueTyped P S σ Φ u T := by
  cases h with
  | self => exact ⟨_, _, hv⟩
  | element hℓ hf =>
    cases hv with
    | item h => cases h
    | list _ ht =>
      have hℓ := ht _ hℓ
      cases hf with
      | ready => cases hℓ with | ready h => exact ⟨_, _, h⟩
      | term he =>
        cases site_thunk hℓ with
        | term ht => exact ⟨_, _, sound hP hσ he _ _ ht _ rfl⟩

end MeaningKeys

open MeaningTypes MeaningKeys in
/-- Every key of an index of a site that an evaluation reaches, or of an element of a list there,
matches some values, and no values match the keys of two of its entries. -/
theorem keys_kept {P : Program} {S : Signature} {σ : Request} : KeysKept P S σ := by
  intro hP hσ s a v es hs ha hv hu
  have hw := values_within hP hσ s a v _ hs ha hv hu
  obtain ⟨Φ, T, ht⟩ := site_value hP hσ (reached_typed hP hσ s hs) ha hv
  obtain ⟨Φ', T', hd⟩ := yields_typed hP hσ hu ht
  refine ⟨fun e he => ?_, typed_distinct hd⟩
  cases hw with
  | index hw => exact key_within_matched (hw e he)

end Lemma.Meaning
