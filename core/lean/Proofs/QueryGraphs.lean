module
public import Proofs.QueryFinite
public import Proofs.QueryClosureGraph

/-! Exact graphs at arbitrary Setup. A node is a distinct remaining suffix
of a pattern. First edges from the start choose a pattern. From then on,
there is only one possible edge at each nonempty suffix. -/

@[expose] public section

namespace Lemma.Ir.PatternGraph

open Classical Closure

/-- All distinct proper suffixes, including the empty end. -/
noncomputable def tails (ps : Finset Key) : Finset Key :=
  insert [] (ps.biUnion fun p => p.tail.tails.toFinset)

noncomputable def node (ps : Finset Key) (p : Key) : Nat := (tails ps).toList.idxOf p + 1

noncomputable def edge (ps : Finset Key) (src : Key → Nat) :
    Key → Option (Nat × SegPat × Nat)
  | [] => none
  | x :: p => some (src (x :: p), SegPat.ofSegment x, node ps p)

noncomputable def graph (ps : Finset Key) : KeyGraph where
  nodes := 1 + (tails ps).card
  edges := ps.toList.filterMap (edge ps (fun _ => 0)) ++
    (tails ps).toList.filterMap (edge ps (node ps))
  ends := node ps [] :: if [] ∈ ps then [0] else []

variable {ps : Finset Key} {p k : Key} {x : Segment} {a b : Nat} {s : SegPat}

theorem mem_tails : p ∈ tails ps ↔ p = [] ∨ ∃ q ∈ ps, p <:+ q.tail := by
  simp [tails, List.mem_tails]

theorem node_inj (hp : p ∈ tails ps) : node ps p = node ps k ↔ p = k := by
  simp only [node, Nat.add_right_cancel_iff]
  exact List.idxOf_inj (Finset.mem_toList.mpr hp)

theorem edges :
    (a, s, b) ∈ (graph ps).edges ↔
      ∃ x p, ((a = 0 ∧ x :: p ∈ ps) ∨ (a = node ps (x :: p) ∧ x :: p ∈ tails ps)) ∧
        s = SegPat.ofSegment x ∧ b = node ps p := by
  simp only [graph, List.mem_append, List.mem_filterMap, Finset.mem_toList]
  constructor
  · rintro (⟨q, hq, eq⟩ | ⟨q, hq, eq⟩) <;> cases q with
    | nil => cases eq
    | cons x p =>
      simp only [edge, Option.some.injEq, Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      exact ⟨x, p, by simp [hq], rfl, rfl⟩
  · rintro ⟨x, p, (⟨rfl, mem⟩ | ⟨rfl, mem⟩), rfl, rfl⟩
    · exact .inl ⟨_, mem, rfl⟩
    · exact .inr ⟨_, mem, rfl⟩

theorem tail_mem (h : x :: p ∈ tails ps) : p ∈ tails ps := by
  obtain absurd | ⟨q, hq, sub⟩ := mem_tails.mp h
  · cases absurd
  exact mem_tails.mpr (.inr ⟨q, hq, (List.suffix_cons x p).trans sub⟩)

theorem well_formed (ps : Finset Key) :
    (∀ e ∈ (graph ps).edges, e.1 < (graph ps).nodes ∧ e.2.2 < (graph ps).nodes) ∧
    ∀ a ∈ (graph ps).ends, a < (graph ps).nodes := by
  have lt {q : Key} (hq : q ∈ tails ps) : node ps q < (graph ps).nodes := by
    have := List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hq)
    simp only [Finset.length_toList] at this
    simp only [node, graph]
    omega
  have pos : 0 < (graph ps).nodes := by simp [graph]
  constructor
  · rintro ⟨a, s, b⟩ he
    obtain ⟨x, p, (⟨rfl, h⟩ | ⟨rfl, h⟩), rfl, rfl⟩ := edges.mp he
    · exact ⟨pos, lt (mem_tails.mpr (.inr ⟨_, h, List.suffix_refl _⟩))⟩
    · exact ⟨lt h, lt (tail_mem h)⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact lt (mem_tails.mpr (.inl rfl))
    split at ha
    · obtain rfl := List.mem_singleton.mp ha
      exact pos
    · cases ha

theorem from_node (hp : p ∈ tails ps) (k : Key) :
    (graph ps).From (node ps p) k ↔ Key.Matches p k := by
  induction p generalizing k with
  | nil =>
    constructor
    · intro h
      cases h with
      | stop => exact .nil
      | edge he =>
        obtain ⟨x, q, (⟨eq, -⟩ | ⟨eq, -⟩), -⟩ := edges.mp he
        · simp [node] at eq
        · cases (node_inj hp).mp eq
    · intro h
      cases h
      exact .stop List.mem_cons_self
  | cons x p ih =>
    rw [matches_cons]
    constructor
    · intro h
      cases h with
      | stop he =>
        rcases List.mem_cons.mp he with eq | he
        · cases (node_inj hp).mp eq
        split at he <;> simp [node] at he
      | edge he hs hk =>
        obtain ⟨y, q, (⟨eq, -⟩ | ⟨eq, -⟩), rfl, rfl⟩ := edges.mp he
        · simp [node] at eq
        cases (node_inj hp).mp eq
        exact ⟨_, _, rfl, (SegPat.ofSegment_spells _ _).mp hs, (ih (tail_mem hp) _).mp hk⟩
    · rintro ⟨s, k, rfl, hs, hk⟩
      exact .edge (edges.mpr ⟨x, p, .inr ⟨rfl, hp⟩, rfl, rfl⟩)
        ((SegPat.ofSegment_spells _ _).mpr hs) ((ih (tail_mem hp) _).mpr hk)

theorem spells : (graph ps).Spells k ↔ ∃ p ∈ ps, Key.Matches p k := by
  constructor
  · intro h
    cases h with
    | stop he =>
      have : [] ∈ ps := by by_contra no; simp [graph, node, no] at he
      exact ⟨[], this, .nil⟩
    | edge he hs hk =>
      obtain ⟨x, p, (⟨-, hp⟩ | ⟨eq, -⟩), rfl, rfl⟩ := edges.mp he
      · have tail : p ∈ tails ps := mem_tails.mpr (.inr ⟨_, hp, List.suffix_refl _⟩)
        exact ⟨_, hp, .cons ((SegPat.ofSegment_spells _ _).mp hs) ((from_node tail _).mp hk)⟩
      · simp [node] at eq
  · rintro ⟨p, hp, m⟩
    cases m with
    | nil => exact .stop (by simp [graph, hp])
    | @cons x s p k hs hk =>
      have tail : p ∈ tails ps := mem_tails.mpr (.inr ⟨_, hp, List.suffix_refl _⟩)
      exact .edge (edges.mpr ⟨x, p, .inl ⟨rfl, hp⟩, rfl, rfl⟩)
        ((SegPat.ofSegment_spells _ _).mpr hs) ((from_node tail _).mpr hk)

/-- At most one edge per pattern and one node and edge per distinct suffix. -/
theorem size (ps : Finset Key) :
    (graph ps).size ≤ 1 + ps.card + 2 * (tails ps).card := by
  have h := List.length_filterMap_le (edge ps fun _ => 0) ps.toList
  have t := List.length_filterMap_le (edge ps (node ps)) (tails ps).toList
  simp only [KeyGraph.size, graph, List.length_append, Finset.length_toList] at *
  omega

theorem tails_card (ps : Finset Key) :
    (tails ps).card ≤ 1 + ∑ p ∈ ps, p.tail.length := by
  let proper := fun p : Key => p.tail.tails.toFinset.erase []
  have count : (ps.biUnion proper).card ≤ ∑ p ∈ ps, p.tail.length := by
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro p hp
    have mem : [] ∈ p.tail.tails.toFinset := by simp
    have bound := p.tail.tails.toFinset_card_le
    simp only [List.length_tails] at bound
    unfold proper
    rw [Finset.card_erase_of_mem mem]
    omega
  have sub : tails ps ⊆ insert [] (ps.biUnion proper) := by
    intro t ht
    by_cases empty : t = []
    · exact Finset.mem_insert.mpr (.inl empty)
    obtain ⟨p, hp, sub⟩ := (mem_tails.mp ht).resolve_left empty
    exact Finset.mem_insert.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨p, hp, Finset.mem_erase.mpr ⟨empty, List.mem_toFinset.mpr ((List.mem_tails ..).mpr sub)⟩⟩))
  have := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
  omega

/-- Two exact, well-formed graphs for arbitrary accepted data, including
amounts with no representation as Rust requests. Size is charged by pattern
and by distinct remaining suffix, independent of concrete wildcard matches. -/
theorem query_graphs {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    ∃ pn pk : Finset Key,
      (∀ k, Needed c A L e.place k ↔ (graph pn).Spells k) ∧
      (∀ k, Known c A L e.place k ↔ (graph pk).Spells k) ∧
      (graph pn).size + (graph pk).size ≤
        2 + pn.card + pk.card + 2 * ((tails pn).card + (tails pk).card) := by
  obtain ⟨pn, hn⟩ := QueryFinite.needed_pattern hs ht he
  obtain ⟨pk, hk⟩ := QueryFinite.known_pattern hs ht he
  exact ⟨pn, pk, fun k => (hn k).trans spells.symm, fun k => (hk k).trans spells.symm,
    by have := size pn; have := size pk; omega⟩

end Lemma.Ir.PatternGraph
