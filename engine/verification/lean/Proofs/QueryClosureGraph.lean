module
public import Proofs.KeyGraphChain

/-! The closure of the query as Lean data, and the key graph built from it. `AClosed` mirrors `Closed` of `machine.rs`: node 0 holds the places with no root on the
path of their instance, every other node is a region whose canonical root is `base n`, entered at
the canonical place `entry n` (none for node 0 and for the node of the first root of a class met in
the global reads); an edge `(from, path, to)` is a region entered from a node, its root the root of
`from` followed by `path`; the `given`s met (`GivenAt`) carry the path of their instance below the
root of their node.

`closedGraph` is the graph of `contexts`, `own_parts` and `needed_graph` of `graph.rs` (and of the
reach graph when the selection takes every `given`): a node per context, the end node `nodes`, a
chain for each edge between the nodes of its contexts, and a chain for each `given` selected from
the node of its context to the end. `closedGraph_spells`: it spells exactly the keys that a walk of
edges from node 0 to the node of a selected `given`, followed by the parts of its key below the
root, matches. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- Which closure from an entry place: every read (`Reaches`), or the reads that may be `present`
(`Pending`). `Closure` of `machine.rs`. -/
inductive ClosureKind where
  | reaches
  | pending
deriving DecidableEq

/-- A `given` that no argument binds, met in a node: `GivenAt` of `machine.rs`. `inst` is the path
of its instance below the root of its node, `supplied` the value the request supplies at its key
(node 0 only), `opens` whether a request of the world may yet supply it. -/
structure AGiven where
  node : Nat
  place : Place
  inst : Key
  definition : Nat
  label : Nat
  fallback : Bool
  supplied : Option ReqVal
  opens : Bool

/-- The closure from an entry place over canonical places: `Closed` of `machine.rs`, with the
contexts read as functions of the node (`base`, `entry`) and the places met per node. -/
structure AClosed where
  kind : ClosureKind
  nodes : Nat
  base : Nat → Key
  entry : Nat → Option Place
  edges : List (Nat × Key × Nat)
  places : Nat → List Place
  givens : List AGiven

namespace Closure

/-- A walk of edges of the closure from the node `a` to the node `b`, spelling the parts `P` of the
keys of the world (each edge its path, in order). -/
inductive CWalk (cl : AClosed) : Nat → List (Nat × Key × Nat) → Nat → Key → Prop where
  | nil (a : Nat) : CWalk cl a [] a []
  | snoc {a m b : Nat} {es : List (Nat × Key × Nat)} {P path : Key} (h : CWalk cl a es m P)
      (he : (m, path, b) ∈ cl.edges) : CWalk cl a (es ++ [(m, path, b)]) b (P ++ path)

theorem CWalk.cons {cl : AClosed} {a m b : Nat} {path P : Key} {es : List (Nat × Key × Nat)}
    (he : (a, path, m) ∈ cl.edges) (h : CWalk cl m es b P) :
    CWalk cl a ((a, path, m) :: es) b (path ++ P) := by
  induction h with
  | nil => simpa using CWalk.snoc (CWalk.nil a) he
  | snoc h he' ih =>
    have := CWalk.snoc ih he'
    simpa [List.append_assoc] using this

/-! ## The graph -/

/-- The chains of the graph: one per edge of the closure, between the nodes of its contexts, and one
per selected `given`, from the node of its context to the end node `cl.nodes`, spelling the path of
its instance below the root and its label. -/
def chains (cl : AClosed) (sel : AGiven → Bool) : List (Nat × Key × Nat) :=
  cl.edges ++ (cl.givens.filter sel).map fun g => (g.node, g.inst ++ [.label g.label], cl.nodes)

/-- The node before the part `j` of the chain `i`: its start, its end, or a node of its own after
the nodes of the contexts and the end. -/
def chainNode (C i : Nat) (ch : Nat × Key × Nat) (j : Nat) : Nat :=
  if j = 0 then ch.1 else if j = ch.2.1.length then ch.2.2 else C + 1 + Nat.pair i j

/-- The edges of the chain `i`: one per part. -/
def chainEdges (C i : Nat) (ch : Nat × Key × Nat) : List (Nat × SegPat × Nat) :=
  (List.range ch.2.1.length).map fun j =>
    (chainNode C i ch j, SegPat.ofSegment (ch.2.1.getD j (.label 0)), chainNode C i ch (j + 1))

/-- The edges of the graph: those of every chain. -/
def graphEdges (C : Nat) (cs : List (Nat × Key × Nat)) : List (Nat × SegPat × Nat) :=
  (List.range cs.length).flatMap fun i =>
    match cs[i]? with
    | some ch => chainEdges C i ch
    | none => []

end Closure

open Closure in
/-- The key graph of a closure (`needed_graph` with `neededSel`): the nodes `0 .. nodes - 1` of
the contexts, the end node `nodes`, the chain of each edge and of each selected `given`. -/
def closedGraph (cl : AClosed) (sel : AGiven → Bool) : KeyGraph where
  nodes := (graphEdges cl.nodes (chains cl sel)).foldr (fun e a => max a (max e.1 e.2.2 + 1))
    (cl.nodes + 1)
  edges := graphEdges cl.nodes (chains cl sel)
  ends := [cl.nodes]

/-- The `given`s whose keys `needed` gives: no fallback, and not supplied. -/
def neededSel (g : AGiven) : Bool := !g.fallback && g.supplied.isNone

namespace Closure

variable {C : Nat} {cs : List (Nat × Key × Nat)}

/-- The chains of a graph are well formed: each starts at a node of a context, ends at a node of a
context or at the end node, and has a part. -/
def ChainsOK (C : Nat) (cs : List (Nat × Key × Nat)) : Prop :=
  ∀ ch ∈ cs, ch.1 < C ∧ ch.2.2 ≤ C ∧ ch.2.1 ≠ []

theorem mem_graphEdges {x y : Nat} {p : SegPat} :
    (x, p, y) ∈ graphEdges C cs ↔ ∃ i ch, cs[i]? = some ch ∧ ∃ j, ∃ hj : j < ch.2.1.length,
      x = chainNode C i ch j ∧ p = SegPat.ofSegment ch.2.1[j] ∧ y = chainNode C i ch (j + 1) := by
  simp only [graphEdges, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hm⟩
    obtain ⟨ch, hch⟩ : ∃ ch, cs[i]? = some ch := ⟨cs[i], by simp [hi]⟩
    rw [hch] at hm
    simp only [chainEdges, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
    obtain ⟨j, hj, rfl, rfl, rfl⟩ := hm
    exact ⟨i, ch, hch, j, hj, rfl, by simp [hj], rfl⟩
  · rintro ⟨i, ch, hch, j, hj, rfl, rfl, rfl⟩
    have hi : i < cs.length := (List.getElem?_eq_some_iff.mp hch).1
    refine ⟨i, hi, ?_⟩
    rw [hch]
    simp only [chainEdges, List.mem_map, List.mem_range, Prod.mk.injEq]
    exact ⟨j, hj, rfl, by simp [hj], rfl⟩

theorem chainNode_zero (i : Nat) (ch : Nat × Key × Nat) : chainNode C i ch 0 = ch.1 := by
  simp [chainNode]

theorem chainNode_last (i : Nat) (ch : Nat × Key × Nat) (h : ch.2.1 ≠ []) :
    chainNode C i ch ch.2.1.length = ch.2.2 := by
  have : ch.2.1.length ≠ 0 := by simpa using h
  simp [chainNode, this]

theorem chainNode_mid (i : Nat) (ch : Nat × Key × Nat) {j : Nat} (h0 : 0 < j)
    (hj : j < ch.2.1.length) : chainNode C i ch j = C + 1 + Nat.pair i j := by
  simp [chainNode, Nat.pos_iff_ne_zero.mp h0, Nat.ne_of_lt hj]

/-- The node before a part of a chain is a node of a context or the end, at its start or end, or a
node of its own. -/
theorem chainNode_cases (hok : ChainsOK C cs) {i : Nat} {ch : Nat × Key × Nat}
    (hch : cs[i]? = some ch) {j : Nat} (hj : j ≤ ch.2.1.length) :
    (j = 0 ∧ chainNode C i ch j = ch.1) ∨ (j = ch.2.1.length ∧ chainNode C i ch j = ch.2.2) ∨
      (0 < j ∧ j < ch.2.1.length ∧ chainNode C i ch j = C + 1 + Nat.pair i j) := by
  have hne := (hok ch (List.mem_of_getElem? hch)).2.2
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · exact Or.inl ⟨rfl, chainNode_zero i ch⟩
  rcases Nat.lt_or_ge j ch.2.1.length with hlt | hge
  · exact Or.inr (Or.inr ⟨h0, hlt, chainNode_mid i ch h0 hlt⟩)
  · have hjl : j = ch.2.1.length := le_antisymm hj hge
    subst hjl
    exact Or.inr (Or.inl ⟨rfl, chainNode_last i ch hne⟩)

/-- The edges out of a node of a context or of the end: the first edge of each chain from it. -/
theorem out_hub (hok : ChainsOK C cs) {n y : Nat} {p : SegPat} (hn : n ≤ C) :
    (n, p, y) ∈ graphEdges C cs ↔ ∃ i ch, cs[i]? = some ch ∧ ch.1 = n ∧ ∃ h : 0 < ch.2.1.length,
      p = SegPat.ofSegment ch.2.1[0] ∧ y = chainNode C i ch 1 := by
  rw [mem_graphEdges]
  constructor
  · rintro ⟨i, ch, hch, j, hj, hx, rfl, rfl⟩
    rcases chainNode_cases hok hch hj.le with ⟨rfl, h⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
    · exact ⟨i, ch, hch, by rw [← h, ← hx], hj, rfl, rfl⟩
    · omega
    · omega
  · rintro ⟨i, ch, hch, rfl, h, rfl, rfl⟩
    exact ⟨i, ch, hch, 0, h, (chainNode_zero i ch).symm, rfl, rfl⟩

/-- The edges out of a node of a chain of its own: the next part of the chain. -/
theorem out_mid (hok : ChainsOK C cs) {i : Nat} {ch : Nat × Key × Nat} (hch : cs[i]? = some ch)
    {j : Nat} (h0 : 0 < j) (hj : j < ch.2.1.length) {y : Nat} {p : SegPat} :
    (C + 1 + Nat.pair i j, p, y) ∈ graphEdges C cs ↔
      p = SegPat.ofSegment ch.2.1[j] ∧ y = chainNode C i ch (j + 1) := by
  rw [mem_graphEdges]
  constructor
  · rintro ⟨i', ch', hch', j', hj', hx, rfl, rfl⟩
    have hC' := hok ch' (List.mem_of_getElem? hch')
    rcases chainNode_cases hok hch' hj'.le with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
    · omega
    · omega
    · rw [h] at hx
      have hp : Nat.pair i j = Nat.pair i' j' := by omega
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Nat.pair_eq_pair.mp hp |> fun h => Prod.ext h.1 h.2)
      rw [hch] at hch'
      cases hch'
      exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨i, ch, hch, j, hj, (chainNode_mid i ch h0 hj).symm, rfl, rfl⟩

/-- A key spelled from a node: none at an end, or a part along an edge and a key from its end. -/
theorem from_iff (g : KeyGraph) (x : Nat) (k : Key) :
    g.From x k ↔ (x ∈ g.ends ∧ k = []) ∨
      ∃ p y s k', (x, p, y) ∈ g.edges ∧ k = s :: k' ∧ p.Spells s ∧ g.From y k' := by
  constructor
  · intro h
    cases h with
    | stop h => exact Or.inl ⟨h, rfl⟩
    | edge he hs hk => exact Or.inr ⟨_, _, _, _, he, rfl, hs, hk⟩
  · rintro (⟨h, rfl⟩ | ⟨p, y, s, k', he, rfl, hs, hk⟩)
    · exact .stop h
    · exact .edge he hs hk

theorem matches_cons {x : Segment} {r k : Key} :
    Key.Matches (x :: r) k ↔ ∃ s k', k = s :: k' ∧ Segment.Matches x s ∧ Key.Matches r k' := by
  constructor
  · intro h
    cases h with
    | cons hs hr => exact ⟨_, _, rfl, hs, hr⟩
  · rintro ⟨s, k', rfl, hs, hr⟩
    exact List.Forall₂.cons hs hr

/-- From the node before the part `j > 0` of a chain: the rest of the chain, then a key from its
end. -/
theorem from_chain (hok : ChainsOK C cs) {g : KeyGraph} (hg : g.edges = graphEdges C cs)
    (he : g.ends = [C]) {i : Nat} {ch : Nat × Key × Nat} (hch : cs[i]? = some ch) :
    ∀ d j, j + d = ch.2.1.length → 0 < j → ∀ k, (g.From (chainNode C i ch j) k ↔
      ∃ a b, k = a ++ b ∧ Key.Matches (ch.2.1.drop j) a ∧ g.From ch.2.2 b) := by
  have hne := (hok ch (List.mem_of_getElem? hch)).2.2
  intro d
  induction d with
  | zero =>
    intro j hj _ k
    simp only [Nat.add_zero] at hj
    subst hj
    rw [chainNode_last i ch hne, List.drop_length]
    constructor
    · intro h
      exact ⟨[], k, rfl, List.Forall₂.nil, h⟩
    · rintro ⟨a, b, rfl, ha, hb⟩
      cases ha
      exact hb
  | succ d ih =>
    intro j hj h0 k
    have hlt : j < ch.2.1.length := by omega
    rw [chainNode_mid i ch h0 hlt, from_iff, he, hg]
    have hnot : C + 1 + Nat.pair i j ∉ [C] := by simp only [List.mem_singleton]; omega
    have ih' := ih (j + 1) (by omega) (by omega)
    rw [List.drop_eq_getElem_cons hlt]
    constructor
    · rintro (⟨h, -⟩ | ⟨p, y, s, k', hxy, rfl, hs, hk⟩)
      · exact absurd h hnot
      obtain ⟨rfl, rfl⟩ := (out_mid hok hch h0 hlt).mp hxy
      obtain ⟨a, b, rfl, ha, hb⟩ := (ih' k').mp hk
      exact ⟨s :: a, b, rfl, List.Forall₂.cons ((SegPat.ofSegment_spells _ _).mp hs) ha, hb⟩
    · rintro ⟨a, b, rfl, ha, hb⟩
      obtain ⟨s, a', rfl, hs, ha'⟩ := matches_cons.mp ha
      refine Or.inr ⟨_, _, s, a' ++ b, (out_mid hok hch h0 hlt).mpr ⟨rfl, rfl⟩, rfl,
        (SegPat.ofSegment_spells _ _).mpr hs, (ih' _).mpr ⟨a', b, rfl, ha', hb⟩⟩

/-- From a node of a context or the end: the end, or a chain from it and a key from its end. -/
theorem from_hub (hok : ChainsOK C cs) {g : KeyGraph} (hg : g.edges = graphEdges C cs)
    (he : g.ends = [C]) {n : Nat} (hn : n ≤ C) (k : Key) :
    g.From n k ↔ (n = C ∧ k = []) ∨
      ∃ ch ∈ cs, ch.1 = n ∧ ∃ a b, k = a ++ b ∧ Key.Matches ch.2.1 a ∧ g.From ch.2.2 b := by
  rw [from_iff, he, hg]
  simp only [List.mem_singleton]
  constructor
  · rintro (h | ⟨p, y, s, k', hxy, rfl, hs, hk⟩)
    · exact Or.inl h
    obtain ⟨i, ch, hch, rfl, hpos, rfl, rfl⟩ := (out_hub hok hn).mp hxy
    have hk' := (from_chain hok hg he hch (ch.2.1.length - 1) 1 (by omega) Nat.one_pos k').mp hk
    obtain ⟨a, b, rfl, ha, hb⟩ := hk'
    refine Or.inr ⟨ch, List.mem_of_getElem? hch, rfl, s :: a, b, rfl, ?_, hb⟩
    have hsplit : ch.2.1 = ch.2.1[0] :: ch.2.1.drop 1 := by
      have := List.drop_eq_getElem_cons hpos
      simpa using this
    rw [hsplit]
    exact List.Forall₂.cons ((SegPat.ofSegment_spells _ _).mp hs) ha
  · rintro (h | ⟨ch, hmem, rfl, a, b, rfl, ha, hb⟩)
    · exact Or.inl h
    obtain ⟨i, hch⟩ := List.mem_iff_getElem?.mp hmem
    have hpos : 0 < ch.2.1.length :=
      List.length_pos_iff.mpr (hok ch hmem).2.2
    have hsplit : ch.2.1 = ch.2.1[0] :: ch.2.1.drop 1 := by
      have := List.drop_eq_getElem_cons hpos
      simpa using this
    rw [hsplit] at ha
    obtain ⟨s, a', rfl, hs, ha'⟩ := matches_cons.mp ha
    refine Or.inr ⟨_, _, s, a' ++ b, (out_hub hok (hok ch hmem).1.le).mpr
      ⟨i, ch, hch, rfl, hpos, rfl, rfl⟩, rfl, (SegPat.ofSegment_spells _ _).mpr hs, ?_⟩
    exact (from_chain hok hg he hch (ch.2.1.length - 1) 1 (by omega) Nat.one_pos _).mpr
      ⟨a', b, rfl, ha', hb⟩

/-- The keys spelled from a node of a context or the end, chain by chain. -/
inductive HubFrom (C : Nat) (cs : List (Nat × Key × Nat)) : Nat → Key → Prop where
  | stop : HubFrom C cs C []
  | chain {ch : Nat × Key × Nat} {a b : Key} (hm : ch ∈ cs) (ha : Key.Matches ch.2.1 a)
      (hb : HubFrom C cs ch.2.2 b) : HubFrom C cs ch.1 (a ++ b)

/-- Keys that match part by part match when joined. -/
theorem matches_join {a a' b b' : Key} (ha : Key.Matches a a') (hb : Key.Matches b b') :
    Key.Matches (a ++ b) (a' ++ b') :=
  List.rel_append ha hb

/-- The empty key matches only itself. -/
theorem matches_nil {k : Key} (h : Key.Matches [] k) : k = [] := by
  cases h; rfl

/-- A key that two joined keys match is two joined keys that they match. -/
theorem matches_append {a b k : Key} (h : Key.Matches (a ++ b) k) :
    ∃ a' b', k = a' ++ b' ∧ Key.Matches a a' ∧ Key.Matches b b' := by
  induction a generalizing k with
  | nil => exact ⟨[], k, rfl, List.Forall₂.nil, h⟩
  | cons x a ih =>
    cases h with
    | cons hx ht =>
      obtain ⟨a', b', rfl, ha, hb⟩ := ih ht
      exact ⟨_ :: a', b', rfl, List.Forall₂.cons hx ha, hb⟩

theorem matches_length {κ k : Key} (h : Key.Matches κ k) : κ.length = k.length :=
  List.Forall₂.length_eq h

theorem hubFrom_nil (hok : ChainsOK C cs) {n : Nat} {k : Key} (h : HubFrom C cs n k)
    (hk : k = []) : n = C := by
  cases h with
  | stop => rfl
  | @chain ch a b hm ha hb =>
    have hne := (hok ch hm).2.2
    have : a = [] := (List.append_eq_nil_iff.mp hk).1
    subst this
    exact absurd (List.length_eq_zero_iff.mp (by simpa using matches_length ha)) hne

theorem from_hubFrom (hok : ChainsOK C cs) {g : KeyGraph} (hg : g.edges = graphEdges C cs)
    (he : g.ends = [C]) : ∀ N (k : Key), k.length ≤ N → ∀ n, n ≤ C →
      (g.From n k ↔ HubFrom C cs n k) := by
  intro N
  induction N with
  | zero =>
    intro k hk n hn
    have hk0 : k = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hk0
    rw [from_hub hok hg he hn]
    constructor
    · rintro (⟨rfl, -⟩ | ⟨ch, hm, -, a, b, hab, ha, -⟩)
      · exact .stop
      · have hne := (hok ch hm).2.2
        have : a = [] := (List.append_eq_nil_iff.mp hab.symm).1
        subst this
        exact absurd (List.length_eq_zero_iff.mp (by simpa using matches_length ha)) hne
    · intro h
      exact Or.inl ⟨hubFrom_nil hok h rfl, rfl⟩
  | succ N ih =>
    intro k hk n hn
    rw [from_hub hok hg he hn]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨ch, hm, rfl, a, b, rfl, ha, hb⟩)
      · exact .stop
      · have hne := (hok ch hm).2.2
        have hal : 0 < a.length := by
          rw [← matches_length ha]; exact List.length_pos_iff.mpr hne
        have hbl : b.length ≤ N := by simp at hk; omega
        exact .chain hm ha ((ih b hbl _ (hok ch hm).2.1).mp hb)
    · intro h
      cases h with
      | stop => exact Or.inl ⟨rfl, rfl⟩
      | @chain ch a b hm ha hb =>
        have hne := (hok ch hm).2.2
        have hal : 0 < a.length := by
          rw [← matches_length ha]; exact List.length_pos_iff.mpr hne
        have hbl : b.length ≤ N := by simp at hk; omega
        exact Or.inr ⟨ch, hm, rfl, a, b, rfl, ha, (ih b hbl _ (hok ch hm).2.1).mpr hb⟩

/-- No chain starts at the end node: only the empty key is spelled from it. -/
theorem hubFrom_end (hok : ChainsOK C cs) {k : Key} (h : HubFrom C cs C k) : k = [] := by
  cases h with
  | stop => rfl
  | chain hm _ _ =>
    have := (hok _ hm).1
    omega

end Closure

open Closure

/-- The chains of the graph of a closure are well formed: each edge is between nodes of contexts and
has a path, and each `given` is met in a node of a context. -/
def AClosed.GraphOK (cl : AClosed) : Prop :=
  0 < cl.nodes ∧ (∀ e ∈ cl.edges, e.1 < cl.nodes ∧ e.2.2 < cl.nodes ∧ e.2.1 ≠ []) ∧
    ∀ g ∈ cl.givens, g.node < cl.nodes

theorem chainsOK_of {cl : AClosed} (h : cl.GraphOK) (sel : AGiven → Bool) :
    ChainsOK cl.nodes (chains cl sel) := by
  intro ch hch
  simp only [chains, List.mem_append, List.mem_map, List.mem_filter] at hch
  rcases hch with he | ⟨g, ⟨hg, -⟩, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := h.2.1 ch he
    exact ⟨h1, h2.le, h3⟩
  · exact ⟨h.2.2 g hg, le_refl _, by simp⟩

/-- **The keys that the graph of a closure spells**: those that a walk of edges from node 0 to the
node of a selected `given`, followed by the path of its instance below the root and its label,
matches. -/
theorem closedGraph_spells {cl : AClosed} (hok : cl.GraphOK) (sel : AGiven → Bool) (k : Key) :
    (closedGraph cl sel).Spells k ↔
      ∃ es n P g, CWalk cl 0 es n P ∧ g ∈ cl.givens ∧ sel g = true ∧ g.node = n ∧
        Key.Matches (P ++ (g.inst ++ [.label g.label])) k := by
  have hC := chainsOK_of hok sel
  unfold KeyGraph.Spells
  rw [from_hubFrom hC rfl rfl k.length k (le_refl _) 0 (Nat.zero_le _)]
  constructor
  · -- from the start, chain by chain
    suffices H : ∀ a k, HubFrom cl.nodes (chains cl sel) a k → a < cl.nodes →
        ∃ es n P g, CWalk cl a es n P ∧ g ∈ cl.givens ∧ sel g = true ∧ g.node = n ∧
          Key.Matches (P ++ (g.inst ++ [.label g.label])) k by
      exact fun h => H 0 k h hok.1
    intro a k h
    induction h with
    | stop => intro h; omega
    | @chain ch a1 b hm ha hb ih =>
      intro hlt
      simp only [chains, List.mem_append, List.mem_map, List.mem_filter] at hm
      rcases hm with he | ⟨g, ⟨hg, hs⟩, rfl⟩
      · obtain ⟨-, hto, -⟩ := hok.2.1 ch he
        obtain ⟨es, n, P, g, hw, hg, hs, hn, hmk⟩ := ih hto
        obtain ⟨f, path, t⟩ := ch
        refine ⟨_, n, path ++ P, g, CWalk.cons he hw, hg, hs, hn, ?_⟩
        rw [List.append_assoc]
        exact matches_join ha hmk
      · have hb0 := hubFrom_end hC hb
        subst hb0
        refine ⟨[], g.node, [], g, CWalk.nil _, hg, hs, rfl, ?_⟩
        simpa using ha
  · rintro ⟨es, n, P, g, hw, hg, hs, rfl, hmk⟩
    obtain ⟨a1, a2, rfl, h1, h2⟩ := matches_append hmk
    have hgiv : HubFrom cl.nodes (chains cl sel) g.node (a2 ++ []) :=
      HubFrom.chain (ch := (g.node, g.inst ++ [.label g.label], cl.nodes))
        (by simp only [chains, List.mem_append, List.mem_map, List.mem_filter]
            exact Or.inr ⟨g, ⟨hg, hs⟩, rfl⟩) h2 HubFrom.stop
    rw [List.append_nil] at hgiv
    clear hmk h2
    suffices H : ∀ a es m P, CWalk cl a es m P → ∀ k2, HubFrom cl.nodes (chains cl sel) m k2 →
        ∀ a1, Key.Matches P a1 → HubFrom cl.nodes (chains cl sel) a (a1 ++ k2) from
      H 0 es g.node P hw a2 hgiv a1 h1
    intro a es m P hw
    induction hw with
    | nil =>
      intro k2 hk a1 ha
      rw [matches_nil ha]
      exact hk
    | @snoc m' b es P path hw he ih =>
      intro k2 hk a1 ha
      obtain ⟨b1, b2, rfl, hb1, hb2⟩ := matches_append ha
      rw [List.append_assoc]
      refine ih _ ?_ b1 hb1
      exact HubFrom.chain (ch := (m', path, b))
        (by simp only [chains, List.mem_append]; exact Or.inl he) hb2 hk

end Lemma.Ir
