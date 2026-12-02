module

public import Specification.Ir.Static

/-! The order that the plan finds (`Program.Acyclic`, `Program.MeasureOk`): a program lists its definitions, and
its measures, in any order. What is applied, or made of, has a smaller number than what applies it,
or is made of it, when there is no cycle: the number of what it reaches. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- What a step reaches is reached by the one that takes it: strictly fewer than from where it
starts, when there is no cycle and every step ends below `n`. -/
theorem reachCount_lt {R : Nat → Nat → Prop} {n : Nat} (hb : ∀ x y, R x y → y < n)
    (hac : ∀ x, ¬ Relation.TransGen R x x) {x y : Nat} (h : R x y) :
    reachCount R n y < reachCount R n x := by
  unfold reachCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨y, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hb x y h, Relation.TransGen.single h⟩
    · simp only [Finset.mem_filter, Finset.mem_range, not_and]
      exact fun _ => hac y
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_range] at hz ⊢
    exact ⟨hz.1, Relation.TransGen.head h hz.2⟩

/-- The nodes that a node reaches are fewer than `n`, when it is one of the first `n` and there is no
cycle. -/
theorem reachCount_lt_of_lt {R : Nat → Nat → Prop} {n : Nat}
    (hac : ∀ x, ¬ Relation.TransGen R x x) {x : Nat} (hx : x < n) : reachCount R n x < n := by
  unfold reachCount
  calc ((Finset.range n).filter fun y => Relation.TransGen R x y).card
      < (Finset.range n).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨x, Finset.mem_range.mpr hx, by simp [hac x]⟩
    _ = n := Finset.card_range n

/-- A definition applied has a smaller number than the one that applies it. -/
theorem Program.dnum_lt {P : Program} {A : Annotations} (hsc : Scoped P A) {d f : Nat}
    (h : P.Applies A d f) : P.dnum A f < P.dnum A d :=
  reachCount_lt (fun _ _ ⟨a, ha, _, hy⟩ => hy ▸ hsc.2.1 a ha) hsc.2.2.2.2 h

/-- An application in the program is of a definition with a smaller number than the one it occurs
in. -/
theorem Program.dnum_lt_of_mem {P : Program} {A : Annotations} (hsc : Scoped P A)
    {a : Nat × Nat × List (Nat × Expr) × Bool × Ann} (ha : a ∈ P.applications A) :
    P.dnum A a.2.1 < P.dnum A a.1 :=
  P.dnum_lt hsc ⟨a, ha, rfl, rfl⟩

/-- The numbers of the definitions are less than their count. -/
theorem Program.dnum_lt_length {P : Program} {A : Annotations} (hsc : Scoped P A) {d : Nat}
    (hd : d < P.definitions.length) : P.dnum A d < P.definitions.length :=
  reachCount_lt_of_lt hsc.2.2.2.2 hd

end Lemma.Ir
