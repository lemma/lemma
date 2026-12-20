module

public import Proofs.Order

/-! The dimension of a measure (`Program.dim`, `Program.MeasureOk`): a program lists its measures in any order, and
no measure is made of itself, directly or through others. `Program.dim` counts down a fuel that is
the number of measures; what is made of a measure is reached in fewer steps than that, so the
dimension does not depend on the fuel, and it is the sum of the dimensions of the factors. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem Program.dimFuel_none (P : Program) {m : Nat} (hn : P.measures[m]? = none) (fuel : Nat) :
    P.dimFuel fuel m = 0 := by
  cases fuel with
  | zero => rfl
  | succ g => simp [Program.dimFuel, hn]

/-- The dimension of a measure of a dimension of its own is itself. -/
theorem Program.dim_own {P : Program} {m : Nat} (hm : P.measures[m]? = some .own) :
    P.dim m = Finsupp.single m 1 := by
  have hl : 0 < P.measures.length := by
    have := (List.getElem?_eq_some_iff.mp hm).1
    omega
  unfold Program.dim
  obtain ⟨g, hg⟩ : ∃ g, P.measures.length = g + 1 := ⟨P.measures.length - 1, by omega⟩
  rw [hg]
  simp [Program.dimFuel, hm]

namespace Primary

/-- No dimension of the program has a measure in its support that has not a dimension of its own. -/
theorem support_dimFuel (P : Program) : ∀ (fuel m m' : Nat),
    m' ∈ (P.dimFuel fuel m).support → P.measures[m']? = some .own := by
  intro fuel
  induction fuel with
  | zero => intro m m' h; simp [Program.dimFuel] at h
  | succ fuel ih =>
    intro m m' h
    simp only [Program.dimFuel] at h
    cases hm : P.measures[m]? with
    | none => rw [hm] at h; simp at h
    | some md =>
      rw [hm] at h
      cases md with
      | own =>
        have h' : m' = m := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
        subst h'
        exact hm
      | derived fs =>
        simp only at h
        suffices key : ∀ gs : List (Nat × Int), m' ∈ (gs.map fun f => f.2 • P.dimFuel fuel f.1).sum.support →
            P.measures[m']? = some .own from key fs h
        intro gs
        induction gs with
        | nil => intro hg; simp at hg
        | cons g gs ihg =>
          intro hg
          rw [List.map_cons, List.sum_cons] at hg
          rcases Finset.mem_union.mp (Finsupp.support_add hg) with h1 | h1
          · exact ih g.1 m' (Finsupp.support_smul h1)
          · exact ihg h1

end Primary

end Lemma.Ir
