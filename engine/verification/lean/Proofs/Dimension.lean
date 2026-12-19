module

public import Proofs.Order

/-! The dimension of a measure (`Program.dim`, `Program.MeasureOk`): a program lists its measures in any order, and
no measure is made of itself, directly or through others. `Program.dim` counts down a fuel that is
the number of measures; what is made of a measure is reached in fewer steps than that, so the
dimension does not depend on the fuel, and it is the sum of the dimensions of the factors. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- No measure is made of itself, directly or through others, when every measure is well formed. -/
theorem Program.madeOf_acyclic {P : Program} (h : ∀ i, P.MeasureOk i) (x : Nat) :
    ¬ Relation.TransGen P.MadeOf x x := by
  intro hx
  obtain ⟨y, ⟨fs, hfs, _⟩, -⟩ := Relation.TransGen.head'_iff.mp hx
  exact (((h x).1 fs hfs).2.1) hx

/-- What a measure is made of is a measure of the program. -/
theorem Program.madeOf_lt {P : Program} (h : ∀ i, P.MeasureOk i) {m f : Nat}
    (hf : P.MadeOf m f) : f < P.measures.length := by
  obtain ⟨fs, hfs, x, hx, rfl⟩ := hf
  exact (((h m).1 fs hfs).1 x hx).1

/-- The order of the measures that the plan finds: the number of measures that a measure is made
of, directly or through others. -/
noncomputable def Program.mnum (P : Program) (m : Nat) : Nat :=
  reachCount P.MadeOf P.measures.length m

theorem Program.mnum_lt {P : Program} (h : ∀ i, P.MeasureOk i) {m f : Nat}
    (hf : P.MadeOf m f) : P.mnum f < P.mnum m :=
  reachCount_lt (fun _ _ hxy => P.madeOf_lt h hxy) (Program.madeOf_acyclic h) hf

theorem Program.mnum_lt_length {P : Program} (h : ∀ i, P.MeasureOk i) {m : Nat}
    (hm : m < P.measures.length) : P.mnum m < P.measures.length :=
  reachCount_lt_of_lt (Program.madeOf_acyclic h) hm

/-- The fuel does not matter once it is more than the number of the measure. -/
theorem Program.dimFuel_stable {P : Program} (h : ∀ i, P.MeasureOk i) :
    ∀ (n m : Nat), P.mnum m < n → ∀ fuel, n ≤ fuel → P.dimFuel fuel m = P.dimFuel n m := by
  intro n
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    intro m hm fuel hfuel
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by omega⟩
    simp only [Program.dimFuel]
    cases hms : P.measures[m]? with
    | none => rfl
    | some k =>
      cases k with
      | own => rfl
      | derived fs =>
        simp only
        congr 1
        apply List.map_congr_left
        intro f hf
        have hlt := P.mnum_lt h (m := m) (f := f.1) ⟨fs, hms, f, hf, rfl⟩
        rw [ih f.1 (by omega) g (by omega)]

theorem Program.dimFuel_none (P : Program) {m : Nat} (hn : P.measures[m]? = none) (fuel : Nat) :
    P.dimFuel fuel m = 0 := by
  cases fuel with
  | zero => rfl
  | succ g => simp [Program.dimFuel, hn]

/-- The dimension is that of any fuel of at least the number of measures. -/
theorem Program.dimFuel_eq_dim {P : Program} (h : ∀ i, P.MeasureOk i) {fuel : Nat}
    (hfuel : P.measures.length ≤ fuel) (m : Nat) : P.dimFuel fuel m = P.dim m := by
  by_cases hm : m < P.measures.length
  · exact P.dimFuel_stable h P.measures.length m (P.mnum_lt_length h hm) fuel hfuel
  · have hn : P.measures[m]? = none := List.getElem?_eq_none (by omega)
    unfold Program.dim
    rw [P.dimFuel_none hn, P.dimFuel_none hn]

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

/-- The dimension of a derived measure is the sum of the exponents times the dimensions of its
factors. -/
theorem Program.dim_derived {P : Program} (h : ∀ i, P.MeasureOk i) {m : Nat}
    {fs : List (Nat × Int)} (hm : P.measures[m]? = some (.derived fs)) :
    P.dim m = (fs.map fun f => f.2 • P.dim f.1).sum := by
  have hlen : m < P.measures.length := (List.getElem?_eq_some_iff.mp hm).1
  have hmn := P.mnum_lt_length h hlen
  obtain ⟨g, hg⟩ : ∃ g, P.measures.length = g + 1 := ⟨P.measures.length - 1, by omega⟩
  have e : P.dim m = P.dimFuel (g + 1) m := by
    unfold Program.dim
    rw [hg]
  have e' : P.dimFuel (g + 1) m = (fs.map fun f => f.2 • P.dimFuel g f.1).sum := by
    simp [Program.dimFuel, hm]
  rw [e, e']
  congr 1
  apply List.map_congr_left
  intro f hf
  have hlt := P.mnum_lt h (m := m) (f := f.1) ⟨fs, hm, f, hf, rfl⟩
  have e2 := P.dimFuel_stable h g f.1 (by omega) P.measures.length (by omega)
  show f.2 • P.dimFuel g f.1 = f.2 • P.dimFuel P.measures.length f.1
  rw [e2]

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
