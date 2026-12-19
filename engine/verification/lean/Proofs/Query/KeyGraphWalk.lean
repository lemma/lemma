module
public import Specification.Ir.KeyGraph

/-! Walks of a key graph: a key graph spells a key exactly when a walk from the start spelling it
ends at an end (`spells_iff_walk`). -/

@[expose] public section

namespace Lemma.Link.QueryGraph

open Lemma.Ir


/-! ## Walks -/

/-- A walk of a key graph from a node to a node, spelling a key, one part at a time. -/
inductive Walk (g : KeyGraph) : Nat → Key → Nat → Prop where
  | nil (x : Nat) : Walk g x [] x
  | snoc {x y z : Nat} {w : Key} {p : SegPat} {s : Segment} (h : Walk g x w y)
      (he : (y, p, z) ∈ g.edges) (hs : p.Spells s) : Walk g x (w ++ [s]) z

section Walks

variable {g : KeyGraph}

theorem walk_cons {x y z : Nat} {p : SegPat} {s : Segment} {w : Key} (he : (x, p, y) ∈ g.edges)
    (hs : p.Spells s) (h : Walk g y w z) : Walk g x (s :: w) z := by
  induction h with
  | nil => simpa using Walk.snoc (Walk.nil x) he hs
  | snoc _ he' hs' ih => simpa using Walk.snoc ih he' hs'

theorem from_walk {x y : Nat} {w k : Key} (h : Walk g x w y) (hk : g.From y k) :
    g.From x (w ++ k) := by
  induction h generalizing k with
  | nil => simpa using hk
  | snoc _ he hs ih =>
    have := ih (KeyGraph.From.edge he hs hk)
    simpa [List.append_assoc] using this

theorem walk_of_from {x : Nat} {k : Key} (h : g.From x k) : ∃ z, Walk g x k z ∧ z ∈ g.ends := by
  induction h with
  | stop hn => exact ⟨_, .nil _, hn⟩
  | edge he hs _ ih =>
    obtain ⟨z, hw, hz⟩ := ih
    exact ⟨z, walk_cons he hs hw, hz⟩

/-- A key graph spells a key exactly when a walk from the start spelling it ends at an end. -/
theorem spells_iff_walk (k : Key) : g.Spells k ↔ ∃ z, Walk g 0 k z ∧ z ∈ g.ends :=
  ⟨walk_of_from, fun ⟨_, hw, hz⟩ => by
    have := from_walk hw (KeyGraph.From.stop hz)
    rw [List.append_nil] at this
    exact this⟩

theorem walk_snoc_iff {x z : Nat} {w : Key} {s : Segment} :
    Walk g x (w ++ [s]) z ↔ ∃ y p, Walk g x w y ∧ (y, p, z) ∈ g.edges ∧ p.Spells s := by
  constructor
  · intro h
    generalize hw : w ++ [s] = w' at h
    cases h with
    | nil => simp at hw
    | snoc h' he hs =>
      obtain ⟨hw1, hss⟩ := List.append_inj' hw rfl
      simp only [List.cons.injEq, and_true] at hss
      subst hw1 hss
      exact ⟨_, _, h', he, hs⟩
  · rintro ⟨y, p, h, he, hs⟩
    exact .snoc h he hs

theorem walk_take_succ {x z : Nat} {κ : Key} {i : Nat} (hi : i < κ.length) :
    Walk g x (κ.take (i + 1)) z ↔
      ∃ y p, Walk g x (κ.take i) y ∧ (y, p, z) ∈ g.edges ∧ p.Spells κ[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  exact walk_snoc_iff

end Walks

end Lemma.Link.QueryGraph
