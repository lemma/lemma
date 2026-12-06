module
public import Specification.Ir.KeyGraph
public import Specification.Ir.QueryWorld

/-! A key of the world is a special key graph: the chain of its parts spells exactly the keys of
requests that it matches (`chain_spells`). So the key graphs that `query` gives subsume the lists of
keys of the world. -/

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

/-- The edges of the chain: from each node to the next, spelling its part. -/
theorem KeyGraph.chain_edge_iff (κ : Key) (n : Nat) (p : SegPat) (m : Nat) :
    (n, p, m) ∈ (KeyGraph.chain κ).edges ↔
      ∃ x, κ[n]? = some x ∧ p = SegPat.ofSegment x ∧ m = n + 1 := by
  simp only [KeyGraph.chain, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, i⟩, hi, rfl, rfl, rfl⟩
    exact ⟨x, List.mem_zipIdx_iff_getElem?.mp hi, rfl, rfl⟩
  · rintro ⟨x, hx, rfl, rfl⟩
    exact ⟨(x, n), List.mem_zipIdx_iff_getElem?.mpr hx, rfl, rfl, rfl⟩

/-- From the node `i` of the chain, the keys that the rest of the key of the world matches. -/
theorem KeyGraph.chain_from_iff (κ : Key) (k : Key) :
    ∀ i, i ≤ κ.length → ((KeyGraph.chain κ).From i k ↔ Key.Matches (κ.drop i) k) := by
  induction k with
  | nil =>
    intro i hi
    constructor
    · intro h
      cases h with
      | stop h =>
        simp only [KeyGraph.chain, List.mem_singleton] at h
        subst h
        simp [Key.Matches]
    · intro h
      have hd : κ.drop i = [] := List.forall₂_nil_right_iff.mp h
      have hl : κ.length ≤ i := List.drop_eq_nil_iff.mp hd
      exact .stop (by simp [KeyGraph.chain]; omega)
  | cons s k ih =>
    intro i hi
    constructor
    · intro h
      cases h with
      | edge he hs hk =>
        obtain ⟨x, hx, rfl, rfl⟩ := (KeyGraph.chain_edge_iff κ _ _ _).mp he
        have hlt : i < κ.length := (List.getElem?_eq_some_iff.mp hx).1
        have hm := (ih (i + 1) hlt).mp hk
        rw [List.drop_eq_getElem_cons hlt]
        have hxi : κ[i] = x := (List.getElem?_eq_some_iff.mp hx).2
        rw [hxi]
        exact List.Forall₂.cons ((SegPat.ofSegment_spells x s).mp hs) hm
    · intro h
      rcases Nat.lt_or_ge i κ.length with hlt | hge
      · rw [List.drop_eq_getElem_cons hlt] at h
        cases h with
        | cons hx hr =>
          exact .edge ((KeyGraph.chain_edge_iff κ _ _ _).mpr ⟨κ[i], by simp [hlt], rfl, rfl⟩)
            ((SegPat.ofSegment_spells _ s).mpr hx) ((ih (i + 1) hlt).mpr hr)
      · rw [List.drop_eq_nil_of_le hge] at h
        cases h

/-- `chain_spells`: the chain of a key of the world spells exactly the keys of requests that the key
matches. -/
theorem chain_spells (κ k : Key) : Key.Matches κ k ↔ (KeyGraph.chain κ).Spells k := by
  have := KeyGraph.chain_from_iff κ k 0 (Nat.zero_le _)
  simpa [KeyGraph.Spells] using this.symm

end Lemma.Ir
