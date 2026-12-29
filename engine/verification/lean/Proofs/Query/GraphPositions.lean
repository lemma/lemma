module
public import Proofs.Query.GraphTrie

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir eval.query.graph

/-- Slot j holds precisely the edge for the one-based row j + 1. -/
def Positioned (g : eval.query.graph.KeyGraph) (j : Nat) (e : Usize) : Prop :=
  ∃ a b p, g.edges.val[e.val]? = some (a, .Positions p p, b) ∧ p.val = j + 1

/-- Every successful write trades an unused marker for one input edge.
The permutation accounts for multiplicity, including repeated positions. -/
structure PositionPrefix (g : eval.query.graph.KeyGraph) (row slots : List Usize)
    (i : Nat) : Prop where
  progress : i ≤ row.length
  perm : slots.Perm (List.replicate (row.length - i) (alloc.vec.Vec.len g.edges) ++ row.take i)
  placed : ∀ j e, slots[j]? = some e → e ≠ alloc.vec.Vec.len g.edges → Positioned g j e

variable {g : eval.query.graph.KeyGraph} {row slots : List Usize} {i j : Nat} {e : Usize}

theorem PositionPrefix.start (g : eval.query.graph.KeyGraph) (row : List Usize) :
    PositionPrefix g row (List.replicate row.length (alloc.vec.Vec.len g.edges)) 0 := by
  refine ⟨Nat.zero_le _, by simp, ?_⟩
  intro j e h ne
  exact (ne (List.eq_of_mem_replicate (List.mem_of_getElem? h))).elim

theorem PositionPrefix.length (h : PositionPrefix g row slots i) :
    slots.length = row.length := by
  have := h.perm.length_eq
  simp only [List.length_append, List.length_replicate, List.length_take] at this
  omega

theorem PositionPrefix.write (h : PositionPrefix g row slots i)
    (read : row[i]? = some e) (free : slots[j]? = some (alloc.vec.Vec.len g.edges))
    (position : Positioned g j e) : PositionPrefix g row (slots.set j e) (i+1) := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp read
  obtain ⟨hj,marker⟩ := List.getElem?_eq_some_iff.mp free
  refine ⟨hi, ?_, ?_⟩
  · have step := (List.getElem_cons_eraseIdx_perm hj).trans h.perm
    rw [marker, show row.length - i = row.length - (i+1) + 1 by omega,
      List.replicate_succ, List.cons_append] at step
    rw [List.take_succ_eq_append_getElem hi, ← List.append_assoc]
    exact ((List.set_perm_cons_eraseIdx hj _).trans (step.cons_inv.cons _)).trans
      (List.perm_append_comm (l₁ := [_]))
  · intro k a atSlot ne
    rw [List.getElem?_set] at atSlot
    by_cases same : j = k
    · subst k
      simp only [hj, ↓reduceIte, Option.some.injEq] at atSlot
      exact atSlot ▸ position
    exact h.placed k a (by simpa [same] using atSlot) ne

theorem PositionPrefix.finish (h : PositionPrefix g row slots row.length)
    (valid : ∀ e ∈ row, e.val < g.edges.val.length) :
    slots.Perm row ∧ ∀ j e, slots[j]? = some e → Positioned g j e := by
  have perm : slots.Perm row := by simpa using h.perm
  refine ⟨perm, fun j e atSlot => h.placed j e atSlot ?_⟩
  intro eq
  have lt := valid e (perm.mem_iff.mp (List.mem_of_getElem? atSlot))
  rw [eq] at lt
  exact Nat.lt_irrefl _ lt

theorem Positioned.spells (pos : Positioned g j e)
    {edge : Usize × eval.query.graph.SegPat × Usize}
    (read : g.edges.val[e.val]? = some edge) (sx : Segment) :
    (decodeSegPat edge.2.1).Spells sx ↔ sx = .position (j + 1) := by
  obtain ⟨a,b,p,get,hp⟩ := pos
  cases Option.some.inj (read.symm.trans get)
  simp only [decodeSegPat, Ir.SegPat.Spells, hp]
  constructor
  · rintro ⟨n,rfl,_,le,ge⟩
    rw [Nat.le_antisymm ge le]
  · intro hs
    exact ⟨_,hs,by omega,le_rfl,le_rfl⟩

/-- A direct lookup visits a subset of the row and misses no matching edge. -/
structure Candidates (g : eval.query.graph.KeyGraph) (row chosen : List Usize)
    (sx : Segment) : Prop where
  subset : chosen ⊆ row
  covers : ∀ e ∈ row, ∀ edge, g.edges.val[e.val]? = some edge →
    (decodeSegPat edge.2.1).Spells sx → e ∈ chosen

theorem Candidates.full (g : eval.query.graph.KeyGraph) (row : List Usize) (sx : Segment) :
    Candidates g row row sx := ⟨List.Subset.refl _, fun _ h _ _ _ => h⟩

def PositionRow (g : eval.query.graph.KeyGraph) (row : List Usize) : Prop :=
  ∀ j e, row[j]? = some e → Positioned g j e

theorem PositionRow.skip (valid : PositionRow g row) {sx : Segment}
    (outside : ∀ n, 0 < n → n ≤ row.length → sx ≠ .position n) :
    Candidates g row [] sx := by
  refine ⟨List.nil_subset _, ?_⟩
  intro e mem edge get hit
  obtain ⟨k,read⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp read).1
  exact (outside (k+1) (by omega) lt (((valid k e read).spells get sx).mp hit)).elim

theorem PositionRow.choose (valid : PositionRow g row) (n : Nat) :
    Candidates g row ((row.drop n).take 1) (.position (n+1)) := by
  refine ⟨fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h), ?_⟩
  intro e mem edge get hit
  obtain ⟨k,read⟩ := List.mem_iff_getElem?.mp mem
  have eq := ((valid k e read).spells get _).mp hit
  simp only [Segment.position.injEq, Nat.add_right_cancel_iff] at eq
  subst k
  apply List.mem_iff_getElem?.mpr
  exact ⟨0, by simpa [List.getElem?_take, List.getElem?_drop] using read⟩

theorem Candidates.iff_match {sx : Segment} (h : Candidates g row slots sx) (y : Nat) :
    (∃ i e ed, 0 ≤ i ∧ slots[i]? = some e ∧ g.edges.val[e.val]? = some ed ∧
        (decodeSegPat ed.2.1).Spells sx ∧ ed.2.2.val = y) ↔
    (∃ i e ed, 0 ≤ i ∧ row[i]? = some e ∧ g.edges.val[e.val]? = some ed ∧
        (decodeSegPat ed.2.1).Spells sx ∧ ed.2.2.val = y) := by
  constructor
  · rintro ⟨_, e, ed, _, get, edge, hit, eq⟩
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp (h.subset (List.mem_of_getElem? get))
    exact ⟨k,e,ed,Nat.zero_le _,hk,edge,hit,eq⟩
  · rintro ⟨_, e, ed, _, get, edge, hit, eq⟩
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp
      (h.covers _ (List.mem_of_getElem? get) ed edge hit)
    exact ⟨k,e,ed,Nat.zero_le _,hk,edge,hit,eq⟩

end Lemma.Link.QueryGraph
