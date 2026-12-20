module
public import Proofs.TypeSound.Main4
public import Proofs.Explains
public import Mathlib.SetTheory.Ordinal.Rank

/-! Theorem 2, the answer exists: the assembly.

An answer is built from a **closed assignment** `G` of outcomes to places: a finite set of places, each
given by its rule from the outcomes of places that are lower in a well-founded order, the set closed
under sweeping, and every place in it swept or read by another. The places of `G` are laid out by the
rank of the order, and that layout is an answer (`IsAnswer`) in which every entry is swept or read by a
later one, and which holds every swept place. What is left of theorem 2, the construction of `G` from a
planned program and an accepted request, is the lemmas listed in the final report. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The places of a list sorted by the rank of a well-founded order. -/
theorem exists_layout (Lower : Place → Place → Prop) (hwf : WellFounded Lower) (S : Finset Place) :
    ∃ l : List Place, l.Nodup ∧ (∀ π, π ∈ l ↔ π ∈ S) ∧
      ∀ (i j : Nat) (a b : Place), l[i]? = some a → l[j]? = some b → Lower a b → i < j := by
  let rk : Place → Ordinal := hwf.rank
  let r : Place → Place → Prop := fun a b => rk a ≤ rk b
  have : Std.Total r := ⟨fun a b => le_total (rk a) (rk b)⟩
  have : IsTrans Place r := ⟨fun a b c h1 h2 => (le_trans h1 h2 : rk a ≤ rk c)⟩
  let l := List.insertionSort r S.toList
  have hp : l.Perm S.toList := List.perm_insertionSort r S.toList
  have hs : l.Pairwise r := List.pairwise_insertionSort r S.toList
  refine ⟨l, hp.nodup_iff.mpr S.nodup_toList, fun π => ?_, ?_⟩
  · rw [hp.mem_iff]; simp
  · intro i j a b ha hb hab
    have hlt : rk a < rk b := hwf.rank_lt_of_rel hab
    rcases lt_trichotomy i j with h | h | h
    · exact h
    · subst h
      rw [ha] at hb
      cases hb
      exact absurd hab (hwf.irrefl.irrefl a)
    · exfalso
      obtain ⟨hi, ea⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨hj, eb⟩ := List.getElem?_eq_some_iff.mp hb
      have := List.pairwise_iff_getElem.mp hs j i hj hi h
      simp only [r, ea, eb] at this
      exact absurd hlt (not_lt.mpr this)

end Lemma.Ir
