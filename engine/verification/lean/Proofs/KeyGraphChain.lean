module
public import Specification.Ir.KeyGraph
public import Specification.Ir.QueryWorld

/-! A key of the world is a special key graph: the chain of its parts. So the key graphs that `query`
gives subsume the lists of keys of the world. -/

@[expose] public section

namespace Lemma.Ir

/-- A part of the chain spells exactly the parts of keys of requests that its part of the key of
the world matches. -/
theorem SegPat.ofSegment_spells (x s : Segment) :
    (SegPat.ofSegment x).Spells s ↔ Segment.Matches x s := by
  cases x with
  | label l => simp [SegPat.ofSegment, SegPat.Spells, Segment.Matches, eq_comm]
  | application n => simp [SegPat.ofSegment, SegPat.Spells, Segment.Matches, eq_comm]
  | position j =>
    cases j with
    | zero => simp [SegPat.ofSegment, SegPat.Spells, Segment.Matches]
    | succ j =>
      simp only [SegPat.ofSegment, SegPat.Spells, Segment.Matches]
      constructor
      · rintro ⟨x, rfl, -, h1, h2⟩
        rw [Nat.le_antisymm h2 h1]
      · rintro rfl
        exact ⟨j + 1, rfl, by omega, le_refl _, le_refl _⟩

end Lemma.Ir
