module
public import Proofs.Query.RustGraphFinish
public import Proofs.Query.KeyGraphWalk
public import Proofs.Paths.Above
public import Proofs.KeyGraphChain
public import Proofs.Steps.GivenRequest

/-! What a builder of a key graph stands for when it is given the keys of paths
(`GraphBuilder::after`, `GraphBuilder::end_node`, `end_given` of
`engine/src/core/eval/query/graph.rs`): the paths it holds (`m`, each with its node) form a trie
from the start, each node reached by the parts of its path only, and the edges into the end node
leave nodes of paths. So the graph spells exactly the keys that end with a part an edge into the
end node spells after a key that the path of its node matches (`EndLang`, `spells_iff`).

`c` counts the edges into the end node that the builder may have: with the paths held, it bounds
the edges and the parts of the builder, and the paths held are paths of the heap, so a heap and a
count well below `Usize.max` leave room for every operation. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable
  Lemma.Link.PathsSpec

/-- A node holds a path of `m`. -/
def Holds (m : List (Usize × Usize)) (y : Nat) : Prop := ∃ q ∈ m, q.2.val = y

/-- A builder stands for the trie of the paths `m` and the edges into its end node; `c` bounds its
edges and parts beyond one for each path held. -/
structure TrieRep (heap : eval.heap.Heap) (b : eval.query.graph.GraphBuilder)
    (m : List (Usize × Usize)) (c : Nat) : Prop where
  tables : GraphTables b
  ix : IxMap b.paths m
  start : 0 < b.nodes.val
  held : ∀ q ∈ m, (∃ κ, PathRep heap q.1.val κ) ∧ q.2.val < b.nodes.val
  root : m ≠ [] → (0#usize, 0#usize) ∈ m
  apart : ∀ q ∈ m, ∀ q' ∈ m, q.2 = q'.2 → q = q'
  from_held : ∀ e ∈ (builderGraph b).edges, Holds m e.1
  into_start : ∀ e ∈ (builderGraph b).edges, e.2.2 ≠ 0
  into_held : ∀ x pat q, (x, pat, q.2.val) ∈ (builderGraph b).edges → q ∈ m →
    ∃ q' ∈ m, ∃ κ s, q'.2.val = x ∧ PathRep heap q'.1.val κ ∧ PathRep heap q.1.val (κ ++ [s]) ∧
      pat = SegPat.ofSegment s
  parent : ∀ q ∈ m, ∀ κ s, PathRep heap q.1.val (κ ++ [s]) →
    ∃ q' ∈ m, PathRep heap q'.1.val κ ∧
      (q'.2.val, SegPat.ofSegment s, q.2.val) ∈ (builderGraph b).edges
  last : match b.last with
    | none => IdSetRep b.ends [] ∧ ∀ e ∈ (builderGraph b).edges, Holds m e.2.2
    | some n => n.val < b.nodes.val ∧ IdSetRep b.ends [n.val] ∧ (0#usize, 0#usize) ∈ m ∧
        (∀ q ∈ m, q.2 ≠ n) ∧ ∀ e ∈ (builderGraph b).edges, Holds m e.2.2 ∨ e.2.2 = n.val
  nodes_le : b.nodes.val ≤ m.length + 1 + (if b.last.isSome then 1 else 0)
  edges_le : b.edges.val.length ≤ m.length + c
  pats_le : b.pats.val.length ≤ m.length + c

/-- The keys a builder spells: a part that an edge into the end node spells, after a key that the
path of the node it leaves matches. -/
def EndLang (heap : eval.heap.Heap) (b : eval.query.graph.GraphBuilder)
    (m : List (Usize × Usize)) (k : Key) : Prop :=
  ∃ n, b.last = some n ∧ ∃ q ∈ m, ∃ κ pat w x, PathRep heap q.1.val κ ∧
    (q.2.val, pat, n.val) ∈ (builderGraph b).edges ∧ k = w ++ [x] ∧ Key.Matches κ w ∧
    pat.Spells x

/-! ## Keys -/

theorem matches_snoc {κ w : Key} {s x : Segment} (h : Key.Matches κ w) (hx : Segment.Matches s x) :
    Key.Matches (κ ++ [s]) (w ++ [x]) :=
  List.rel_append h (List.Forall₂.cons hx List.Forall₂.nil)

theorem matches_snoc_inv {κ w : Key} {s : Segment} (h : Key.Matches (κ ++ [s]) w) :
    ∃ w' x, w = w' ++ [x] ∧ Key.Matches κ w' ∧ Segment.Matches s x := by
  induction κ generalizing w with
  | nil =>
    cases h with
    | cons hx hn =>
      cases hn
      exact ⟨[], _, rfl, List.Forall₂.nil, hx⟩
  | cons a κ ih =>
    cases h with
    | cons ha hr =>
      obtain ⟨w', x, rfl, hm, hx⟩ := ih hr
      exact ⟨_ :: w', x, rfl, List.Forall₂.cons ha hm, hx⟩

theorem key_snoc_inj {κ κ' : Key} {s s' : Segment} (h : κ ++ [s] = κ' ++ [s']) :
    κ = κ' ∧ s = s' := by
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  exact ⟨h1, by simpa using h2⟩

section Trie

variable {heap : eval.heap.Heap} {b : eval.query.graph.GraphBuilder} {m : List (Usize × Usize)}
  {c : Nat}

theorem TrieRep.keys_lt (h : TrieRep heap b m c) : ∀ q ∈ m, q.1.val < heap.cells.val.length := by
  intro q hq
  obtain ⟨⟨κ, hκ⟩, -⟩ := h.held q hq
  exact hκ.lt

/-- The paths held are paths of the heap, each once. -/
theorem TrieRep.length_le (h : TrieRep heap b m c) : m.length ≤ heap.cells.val.length := by
  have hn : (m.map fun q => q.1.val).Nodup := by
    have := h.ix.nodup
    rw [show (m.map fun q => q.1.val) = (m.map (·.1)).map (·.val) by simp [List.map_map,
      Function.comp_def]]
    exact this.map (fun a b e => UScalar.eq_of_val_eq e)
  have hsub : (m.map fun q => q.1.val) ⊆ List.range heap.cells.val.length := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (h.keys_lt q hq)
  have := (hn.subperm hsub).length_le
  simpa using this

/-- Two paths held of the same path are the same. -/
theorem TrieRep.key_apart (h : TrieRep heap b m c) {q q' : Usize × Usize} (hq : q ∈ m)
    (hq' : q' ∈ m) (e : q.1 = q'.1) : q = q' := by
  have hn := h.ix.nodup
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq'
  have : i = j := by
    have := (List.Nodup.getElem_inj_iff hn (i := i) (j := j) (hi := by simpa using hi)
      (hj := by simpa using hj)).mp (by simpa using e)
    exact this
  subst this
  rfl

theorem TrieRep.root_mem (h : TrieRep heap b m c) {q : Usize × Usize} (hq : q ∈ m) :
    (0#usize, 0#usize) ∈ m := h.root (List.ne_nil_of_mem hq)

/-- The node of the empty path is the start. -/
theorem TrieRep.at_start {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    (h : TrieRep heap b m c) {q : Usize × Usize} (hq : q ∈ m) (hk : PathRep heap q.1.val []) :
    q = (0#usize, 0#usize) := by
  have h0 := h.root_mem hq
  refine h.key_apart hq h0 (UScalar.eq_of_val_eq ?_)
  simpa using Encode.pathRep_nil_zero hw hk

/-- The path of the start is the empty path. -/
theorem TrieRep.start_key (hw0 : heap.cells.val[0]? = some .PathEnd) (h : TrieRep heap b m c)
    {q : Usize × Usize} (hq : q ∈ m) (hs : q.2.val = 0) {κ : Key} (hk : PathRep heap q.1.val κ) :
    κ = [] := by
  have h0 := h.root_mem hq
  have : q = (0#usize, 0#usize) := h.apart q hq _ h0 (UScalar.eq_of_val_eq (by simpa using hs))
  subst this
  exact Encode.pathRep_zero hw0 hk

/-- A walk from the start to a node of a path spells a key that the path matches. -/
theorem TrieRep.walk_matches (hw0 : heap.cells.val[0]? = some .PathEnd) (h : TrieRep heap b m c) :
    ∀ {w y}, Walk (builderGraph b) 0 w y → ∀ q ∈ m, q.2.val = y →
      ∀ κ, PathRep heap q.1.val κ → Key.Matches κ w := by
  intro w y hwk
  induction hwk with
  | nil =>
    intro q hq hy κ hk
    rw [h.start_key hw0 hq hy hk]
    exact List.Forall₂.nil
  | @snoc y z w p s hwk he hs ih =>
    intro q hq hz κ hk
    rw [← hz] at he
    obtain ⟨q', hq', κ', s', hy, hk', hks, rfl⟩ := h.into_held y p q he hq
    obtain rfl := given_pathRep_functional hk hks
    exact matches_snoc (ih q' hq' hy κ' hk') ((SegPat.ofSegment_spells s' s).mp hs)

/-- A key that the path of a node matches is spelled by a walk from the start to the node. -/
theorem TrieRep.walk_of_matches {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    (h : TrieRep heap b m c) :
    ∀ (n : Nat) (κ : Key), κ.length = n → ∀ q ∈ m, PathRep heap q.1.val κ → ∀ w,
      Key.Matches κ w → Walk (builderGraph b) 0 w q.2.val := by
  intro n
  induction n with
  | zero =>
    intro κ hn q hq hk w hm
    obtain rfl : κ = [] := List.eq_nil_of_length_eq_zero hn
    cases hm
    rw [h.at_start hw hq hk]
    exact Walk.nil 0
  | succ n ih =>
    intro κ hn q hq hk w hm
    obtain ⟨κ', s, rfl⟩ : ∃ κ' s, κ = κ' ++ [s] := by
      have : κ ≠ [] := by rintro rfl; simp at hn
      exact ⟨κ.dropLast, κ.getLast this, (List.dropLast_append_getLast this).symm⟩
    obtain ⟨w', x, rfl, hm', hx⟩ := matches_snoc_inv hm
    obtain ⟨q', hq', hk', he⟩ := h.parent q hq κ' s hk
    exact Walk.snoc (ih κ' (by simpa using hn) q' hq' hk' w' hm') he
      ((SegPat.ofSegment_spells s x).mpr hx)

/-- **The keys of a builder**: its graph spells exactly `EndLang`. -/
theorem TrieRep.spells_iff {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    (h : TrieRep heap b m c) (k : Key) : (builderGraph b).Spells k ↔ EndLang heap b m k := by
  rw [spells_iff_walk]
  have hlast := h.last
  constructor
  · rintro ⟨z, hwk, hz⟩
    simp only [builderGraph] at hz
    cases hl : b.last with
    | none =>
      rw [hl] at hlast
      rw [hlast.1.1] at hz
      simp at hz
    | some n =>
      rw [hl] at hlast
      obtain ⟨-, hends, h0, hne, -⟩ := hlast
      rw [hends.1] at hz
      simp only [List.mem_singleton] at hz
      subst hz
      rcases k.eq_nil_or_concat with rfl | ⟨w, x, rfl⟩
      · have h0n : 0 = n.val := by
          generalize hk0 : ([] : Key) = w0 at hwk
          generalize hnv : n.val = nv at hwk
          cases hwk with
          | nil => exact hnv ▸ rfl
          | snoc => simp at hk0
        exact absurd (UScalar.eq_of_val_eq (by simpa using h0n.symm) : n = 0#usize)
          (fun e => hne _ h0 (by rw [e]))
      · rw [List.concat_eq_append] at hwk
        obtain ⟨y, p, hwk, he, hs⟩ := walk_snoc_iff.mp hwk
        obtain ⟨q, hq, hy⟩ := h.from_held _ he
        obtain ⟨⟨κ, hk⟩, -⟩ := h.held q hq
        refine ⟨n, hl, q, hq, κ, p, w, x, hk, by rw [hy]; exact he, List.concat_eq_append .., ?_, hs⟩
        exact h.walk_matches hw.1 hwk q hq hy κ hk
  · rintro ⟨n, hl, q, hq, κ, pat, w, x, hk, he, rfl, hm, hs⟩
    rw [hl] at hlast
    obtain ⟨-, hends, -⟩ := hlast
    refine ⟨n.val, Walk.snoc (h.walk_of_matches hw κ.length κ rfl q hq hk w hm) he hs, ?_⟩
    simp only [builderGraph]
    rw [hends.1]
    simp

/-! ## A node for a path -/

theorem TrieRep.values_lt (h : TrieRep heap b m c) {q : Usize × Usize} (hq : q ∈ m) :
    q.2.val < b.nodes.val := (h.held q hq).2

theorem holds_mono {m m' : List (Usize × Usize)} (hs : m ⊆ m') {y : Nat} (h : Holds m y) :
    Holds m' y := by
  obtain ⟨q, hq, hy⟩ := h
  exact ⟨q, hs hq, hy⟩

/-- **A node for a path**: a builder with one node more, the node of a path whose path above it
has a node, the edge into it from that node, and the path held with it, stands for the trie with
the path, and spells the same keys. -/
theorem TrieRep.add (h : TrieRep heap b m c) {B2 : eval.query.graph.GraphBuilder}
    {pi1 : eval.paths.PathIndex} {pa nd p : Usize} {κ0 : Key} {g : Segment}
    (hat : (pa, nd) ∈ m) (hpa : PathRep heap pa.val κ0) (hp : PathRep heap p.val (κ0 ++ [g]))
    (hn2 : B2.nodes.val = b.nodes.val + 1) (hl2 : B2.last = b.last) (hends : B2.ends = b.ends)
    (ht2 : GraphTables B2)
    (hE2 : ∀ e, e ∈ (builderGraph B2).edges ↔
      e ∈ (builderGraph b).edges ∨ e = (nd.val, SegPat.ofSegment g, b.nodes.val))
    (hel : B2.edges.val.length ≤ b.edges.val.length + 1)
    (hpl : B2.pats.val.length ≤ b.pats.val.length + 1)
    (hix : IxMap pi1 (m ++ [(p, b.nodes)])) :
    TrieRep heap { B2 with paths := pi1 } (m ++ [(p, b.nodes)]) c ∧
      ∀ k, EndLang heap { B2 with paths := pi1 } (m ++ [(p, b.nodes)]) k ↔ EndLang heap b m k := by
  set m' := m ++ [(p, b.nodes)] with hm'
  have hsub : m ⊆ m' := List.subset_append_left _ _
  have hnew : (p, b.nodes) ∈ m' := List.mem_append_right _ (List.mem_singleton_self _)
  have hmem : ∀ q, q ∈ m' ↔ q ∈ m ∨ q = (p, b.nodes) := by
    intro q; simp [hm']
  have hold_lt : ∀ q ∈ m, q.2.val < b.nodes.val := fun q hq => h.values_lt hq
  have hE_lt : ∀ e ∈ (builderGraph b).edges, e.1 < b.nodes.val ∧ e.2.2 < b.nodes.val :=
    graph_edges_lt h.tables
  have h0 : (0#usize, 0#usize) ∈ m := h.root_mem hat
  have hnodes0 : 0 < b.nodes.val := h.start
  have apart' : ∀ q ∈ m', ∀ q' ∈ m', q.2 = q'.2 → q = q' := by
    intro q hq q' hq' e
    rcases (hmem q).mp hq with hq | rfl <;> rcases (hmem q').mp hq' with hq' | rfl
    · exact h.apart q hq q' hq' e
    · have := hold_lt q hq; rw [e] at this; exact absurd this (lt_irrefl _)
    · have := hold_lt q' hq'; rw [← e] at this; exact absurd this (lt_irrefl _)
    · rfl
  have hrep : TrieRep heap { B2 with paths := pi1 } m' c := by
    refine
      { tables := tables_of ht2 (le_refl _) rfl rfl rfl rfl
        ix := hix
        start := by show 0 < B2.nodes.val; omega
        held := ?_
        root := fun _ => hsub h0
        apart := apart'
        from_held := ?_
        into_start := ?_
        into_held := ?_
        parent := ?_
        last := ?_
        nodes_le := ?_
        edges_le := ?_
        pats_le := ?_ }
    · intro q hq
      show (∃ κ, PathRep heap q.1.val κ) ∧ q.2.val < B2.nodes.val
      rcases (hmem q).mp hq with hq | rfl
      · exact ⟨(h.held q hq).1, by have := hold_lt q hq; omega⟩
      · exact ⟨⟨_, hp⟩, by simp only; omega⟩
    · intro e he
      rcases (hE2 e).mp he with he | rfl
      · exact holds_mono hsub (h.from_held e he)
      · exact ⟨(pa, nd), hsub hat, rfl⟩
    · intro e he
      rcases (hE2 e).mp he with he | rfl
      · exact h.into_start e he
      · show b.nodes.val ≠ 0; omega
    · intro x pat q he hq
      rcases (hE2 _).mp he with he | he
      · have hlt := (hE_lt _ he).2
        rcases (hmem q).mp hq with hq | rfl
        · obtain ⟨q', hq', κ, s, hx, hk, hks, hpat⟩ := h.into_held x pat q he hq
          exact ⟨q', hsub hq', κ, s, hx, hk, hks, hpat⟩
        · exact absurd hlt (lt_irrefl _)
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, hq2⟩ := he
        rcases (hmem q).mp hq with hq | rfl
        · have := hold_lt q hq; omega
        · exact ⟨(pa, nd), hsub hat, κ0, g, rfl, hpa, hp, rfl⟩
    · intro q hq κ s hk
      rcases (hmem q).mp hq with hq | rfl
      · obtain ⟨q', hq', hk', he⟩ := h.parent q hq κ s hk
        exact ⟨q', hsub hq', hk', (hE2 _).mpr (Or.inl he)⟩
      · obtain ⟨rfl, rfl⟩ := key_snoc_inj (given_pathRep_functional hp hk)
        exact ⟨(pa, nd), hsub hat, hpa, (hE2 _).mpr (Or.inr rfl)⟩
    · have hlast := h.last
      show match B2.last with
        | none => IdSetRep B2.ends [] ∧ ∀ e ∈ (builderGraph B2).edges, Holds m' e.2.2
        | some n => n.val < B2.nodes.val ∧ IdSetRep B2.ends [n.val] ∧ (0#usize, 0#usize) ∈ m' ∧
            (∀ q ∈ m', q.2 ≠ n) ∧ ∀ e ∈ (builderGraph B2).edges, Holds m' e.2.2 ∨ e.2.2 = n.val
      rw [hl2, hends]
      cases hl : b.last with
      | none =>
        rw [hl] at hlast
        refine ⟨hlast.1, fun e he => ?_⟩
        rcases (hE2 e).mp he with he | rfl
        · exact holds_mono hsub (hlast.2 e he)
        · exact ⟨_, hnew, rfl⟩
      | some n =>
        rw [hl] at hlast
        obtain ⟨hn, hen, -, hne, hin⟩ := hlast
        refine ⟨by omega, hen, hsub h0, fun q hq => ?_, fun e he => ?_⟩
        · rcases (hmem q).mp hq with hq | rfl
          · exact hne q hq
          · intro e; have e2 := congrArg UScalar.val e; simp only at e2; omega
        · rcases (hE2 e).mp he with he | rfl
          · rcases hin e he with hh | hh
            · exact Or.inl (holds_mono hsub hh)
            · exact Or.inr hh
          · exact Or.inl ⟨_, hnew, rfl⟩
    · show B2.nodes.val ≤ m'.length + 1 + (if B2.last.isSome then 1 else 0)
      have := h.nodes_le
      rw [hl2]; simp only [hm', List.length_append, List.length_singleton]; omega
    · show B2.edges.val.length ≤ m'.length + c
      have := h.edges_le
      simp only [hm', List.length_append, List.length_singleton]; omega
    · show B2.pats.val.length ≤ m'.length + c
      have := h.pats_le
      simp only [hm', List.length_append, List.length_singleton]; omega
  refine ⟨hrep, fun k => ⟨?_, ?_⟩⟩
  · rintro ⟨n, hl, q, hq, κ, pat, w, x, hk, he, hkw, hm, hs⟩
    have hl' : b.last = some n := by rw [← hl2]; exact hl
    have hlast := h.last
    rw [hl'] at hlast
    obtain ⟨hn, -⟩ := hlast
    rcases (hE2 _).mp he with he | he
    · obtain ⟨q0, hq0, hy⟩ := h.from_held _ he
      have : q0 = q := apart' q0 (hsub hq0) q hq (UScalar.eq_of_val_eq hy)
      subst this
      exact ⟨n, hl', q0, hq0, κ, pat, w, x, hk, he, hkw, hm, hs⟩
    · simp only [Prod.mk.injEq] at he
      omega
  · rintro ⟨n, hl, q, hq, κ, pat, w, x, hk, he, hkw, hm, hs⟩
    exact ⟨n, by show B2.last = some n; rw [hl2]; exact hl, q, hsub hq, κ, pat, w, x, hk,
      (hE2 _).mpr (Or.inl he), hkw, hm, hs⟩

/-- A builder with another index of the same paths stands for the same trie. -/
theorem TrieRep.with_paths (h : TrieRep heap b m c) {pi : eval.paths.PathIndex} (hix : IxMap pi m) :
    TrieRep heap { b with paths := pi } m c :=
  { h with tables := tables_of h.tables (le_refl _) rfl rfl rfl rfl, ix := hix }

/-- **The start held**: `after` first holds the empty path at the start. -/
theorem TrieRep.root_spec {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    (h : TrieRep heap b m c) :
    eval.paths.PathIndex.insert b.paths 0#usize 0#usize 0#usize ⦃ r =>
      ∃ m1, m <+: m1 ∧ (0#usize, 0#usize) ∈ m1 ∧ m1.length ≤ m.length + 1 ∧
        TrieRep heap { b with paths := r.2 } m1 c ∧
        ∀ k, EndLang heap { b with paths := r.2 } m1 k ↔ EndLang heap b m k ⦄ := by
  by_cases hm : m = []
  · subst hm
    refine spec_mono (ix_insert_map h.ix 0#usize 0#usize (by simp) (by simp; scalar_tac)) ?_
    rintro ⟨added, pi⟩ ⟨-, hix⟩
    simp only [List.nil_append] at hix
    have hnoE : ∀ e, e ∉ (builderGraph b).edges := by
      intro e he
      obtain ⟨q, hq, -⟩ := h.from_held e he
      simp at hq
    have hlast := h.last
    have hnone : b.last = none := by
      cases hl : b.last with
      | none => rfl
      | some n => rw [hl] at hlast; simp at hlast
    rw [hnone] at hlast
    have hrep : TrieRep heap { b with paths := pi } [(0#usize, 0#usize)] c := by
      refine
        { tables := tables_of h.tables (le_refl _) rfl rfl rfl rfl
          ix := hix
          start := h.start
          held := ?_
          root := fun _ => List.mem_singleton_self _
          apart := ?_
          from_held := fun e he => absurd he (hnoE e)
          into_start := fun e he => absurd he (hnoE e)
          into_held := fun x pat q he => absurd he (hnoE _)
          parent := ?_
          last := ?_
          nodes_le := ?_
          edges_le := ?_
          pats_le := ?_ }
      · intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        exact ⟨⟨[], PathRep.nil hw.1⟩, h.start⟩
      · intro q hq q' hq' _
        simp only [List.mem_singleton] at hq hq'
        rw [hq, hq']
      · intro q hq κ s hk
        simp only [List.mem_singleton] at hq
        subst hq
        have := Encode.pathRep_zero hw.1 hk
        simp at this
      · show match b.last with
          | none => IdSetRep b.ends [] ∧ ∀ e ∈ (builderGraph b).edges, Holds _ e.2.2
          | some n => _
        rw [hnone]
        exact ⟨hlast.1, fun e he => absurd he (hnoE e)⟩
      · show b.nodes.val ≤ _
        have := h.nodes_le
        rw [hnone] at this ⊢
        simp at this ⊢
        omega
      · show b.edges.val.length ≤ _
        have := h.edges_le; simp at this ⊢; omega
      · show b.pats.val.length ≤ _
        have := h.pats_le; simp at this ⊢; omega
    refine ⟨[(0#usize, 0#usize)], List.nil_prefix, List.mem_singleton_self _, by simp, hrep,
      fun k => ⟨?_, ?_⟩⟩
    · rintro ⟨n, hl, -⟩
      exact absurd (show b.last = some n from hl) (by rw [hnone]; simp)
    · rintro ⟨n, hl, -⟩
      exact absurd hl (by rw [hnone]; simp)
  · have h0 := h.root hm
    refine spec_mono (ix_insert_map_held h.ix 0#usize 0#usize
      (List.mem_map.mpr ⟨_, h0, rfl⟩)) ?_
    rintro ⟨added, pi⟩ ⟨-, hpi⟩
    simp only at hpi
    subst hpi
    refine ⟨m, List.prefix_refl _, h0, by omega, ?_, fun k => Iff.rfl⟩
    exact h.with_paths h.ix

/-! ## `after` -/

/-- The builder of a state of the loop of `after`. -/
def afterB (s : Usize × Option Usize × eval.paths.PathIndex × alloc.vec.Vec eval.query.graph.SegPat ×
    eval.table.KeyTable × alloc.vec.Vec (Usize × Usize × Usize) × eval.table.KeyTable ×
    eval.query.table.IdSet × Usize × Usize) : eval.query.graph.GraphBuilder :=
  { nodes := s.1, last := s.2.1, paths := s.2.2.1, pats := s.2.2.2.1, pat_index := s.2.2.2.2.1,
    edges := s.2.2.2.2.2.1, edge_index := s.2.2.2.2.2.2.1, ends := s.2.2.2.2.2.2.2.1 }

/-- The builder that `after` returns from its loop. -/
def afterR (r : Usize × Option Usize × eval.paths.PathIndex × alloc.vec.Vec eval.query.graph.SegPat ×
    eval.table.KeyTable × alloc.vec.Vec (Usize × Usize × Usize) × eval.table.KeyTable ×
    eval.query.table.IdSet × Usize) : eval.query.graph.GraphBuilder :=
  { nodes := r.1, last := r.2.1, paths := r.2.2.1, pats := r.2.2.2.1, pat_index := r.2.2.2.2.1,
    edges := r.2.2.2.2.2.1, edge_index := r.2.2.2.2.2.2.1, ends := r.2.2.2.2.2.2.2.1 }

/-- **The loop of `after`**: from the nearest path above that the builder holds, down the way to
the path, a node for each path on the way, each after the node of the path above it. -/
theorem after_loop_spec (steps : alloc.vec.Vec (Usize × Usize × eval.heap.Seg)) {κ : Key}
    (hway : WayRep heap κ steps.val) {b1 : eval.query.graph.GraphBuilder}
    {m1 : List (Usize × Usize)} (h1 : TrieRep heap b1 m1 c)
    (hnot : ∀ st ∈ steps.val, st.1 ∉ m1.map (·.1)) {at0 p0 : Usize} (hat : (p0, at0) ∈ m1)
    (hp0 : PathRep heap p0.val (κ.take (κ.length - steps.val.length)))
    (hroom : heap.cells.val.length + c + 4 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.after_loop b1.nodes b1.last b1.paths b1.pats b1.pat_index
      b1.edges b1.edge_index b1.ends at0 steps (alloc.vec.Vec.len steps) ⦃ r =>
        ∃ m', m1 <+: m' ∧ TrieRep heap (afterR r) m' c ∧ (afterR r).last = b1.last ∧
          (∀ k, EndLang heap (afterR r) m' k ↔ EndLang heap b1 m1 k) ∧
          ∃ p, (p, r.2.2.2.2.2.2.2.2) ∈ m' ∧ PathRep heap p.val κ ⦄ := by
  unfold eval.query.graph.GraphBuilder.after_loop
  have hsl : steps.val.length ≤ κ.length := hway.1
  apply loop.spec_decr_nat
    (measure := fun (s : Usize × Option Usize × eval.paths.PathIndex ×
      alloc.vec.Vec eval.query.graph.SegPat × eval.table.KeyTable ×
      alloc.vec.Vec (Usize × Usize × Usize) × eval.table.KeyTable × eval.query.table.IdSet ×
      Usize × Usize) => s.2.2.2.2.2.2.2.2.2.val)
    (inv := fun s => s.2.2.2.2.2.2.2.2.2.val ≤ steps.val.length ∧
      ∃ m', m1 <+: m' ∧ m'.length = m1.length + (steps.val.length - s.2.2.2.2.2.2.2.2.2.val) ∧
        TrieRep heap (afterB s) m' c ∧ (afterB s).last = b1.last ∧
        (∀ k, EndLang heap (afterB s) m' k ↔ EndLang heap b1 m1 k) ∧
        (∃ p, (p, s.2.2.2.2.2.2.2.2.1) ∈ m' ∧
          PathRep heap p.val (κ.take (κ.length - s.2.2.2.2.2.2.2.2.2.val))) ∧
        ∀ (j : Nat) st, j < s.2.2.2.2.2.2.2.2.2.val → steps.val[j]? = some st →
          st.1 ∉ m'.map (·.1))
  · rintro ⟨nn, ll, pi, pp, pk, ee, ek, en, nd, i⟩ ⟨hi, m', hpre, hlen, hrep, hlast, hlang,
      ⟨pa, hpa, hpak⟩, hfree⟩
    simp only at hi hlen hpa hpak hfree ⊢
    unfold eval.query.graph.GraphBuilder.after_loop.body
    by_cases hc : i > 0#usize
    · have hi0 : 0 < i.val := by simpa using hc
      simp only [hc, ↓reduceIte]
      obtain ⟨i2, hi2, hi2v⟩ := usize_sub_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi2, bind_ok]
      have hi2l : i2.val < steps.val.length := by rw [hi2v]; simp; omega
      obtain ⟨⟨p, before, sg⟩, hst⟩ : ∃ st, steps.val[i2.val]? = some st :=
        ⟨_, List.getElem?_eq_getElem hi2l⟩
      rw [vec_index_ok hst, bind_ok]
      show (do
          let (next, self) ← eval.query.graph.GraphBuilder.fresh
            { nodes := nn, last := ll, paths := pi, pats := pp, pat_index := pk, edges := ee,
              edge_index := ek, ends := en }
          let sp ← eval.query.graph.of_segment sg
          let (_, self1) ← eval.query.graph.GraphBuilder.edge self nd sp next
          let (_, pi1) ← eval.paths.PathIndex.insert self1.paths p 0#usize next
          ok (cont (self1.nodes, self1.last, pi1, self1.pats, self1.pat_index, self1.edges,
            self1.edge_index, self1.ends, next, i2))) ⦃ _ ⦄
      obtain ⟨hpk, -, -, ⟨g, hg, hsg⟩, -, -⟩ := hway.2 i2.val _ hst
      simp only at hpk hsg
      have hkey : κ.take (κ.length - i2.val) = κ.take (κ.length - i.val) ++ [g] := by
        obtain ⟨j, hj1, hj2⟩ : ∃ j, κ.length - i2.val = j + 1 ∧ κ.length - i.val = j :=
          ⟨κ.length - i.val, by rw [hi2v]; simp; omega, rfl⟩
        have hjl : j < κ.length := by omega
        have hgj : κ[j]? = some g := by
          rw [← hg]; congr 1; rw [hi2v]; simp; omega
        rw [hj1, hj2, List.take_succ_eq_append_getElem hjl]
        rw [List.getElem?_eq_getElem hjl] at hgj
        simp [Option.some.inj hgj]
      rw [hkey] at hpk
      have hpnot : p ∉ m'.map (·.1) := hfree i2.val _ (by rw [hi2v]; simp; omega) hst
      set B := afterB (nn, ll, pi, pp, pk, ee, ek, en, nd, i) with hB
      have hml := hrep.length_le
      have hnl := hrep.nodes_le
      have hel := hrep.edges_le
      have hpl := hrep.pats_le
      have hBl : B.last = ll := rfl
      -- fresh
      obtain ⟨⟨next, B1⟩, hfr, hnext, hn1, hl1, hpa1, hpp1, hpk1, hee1, hek1, hen1⟩ :=
        spec_imp_exists (fresh_spec B (by
          have : (if B.last.isSome then 1 else 0) ≤ 1 := by split <;> omega
          omega))
      rw [show eval.query.graph.GraphBuilder.fresh
        { nodes := nn, last := ll, paths := pi, pats := pp, pat_index := pk, edges := ee,
          edge_index := ek, ends := en } = eval.query.graph.GraphBuilder.fresh B from rfl,
        hfr, bind_ok]
      show (do
          let sp ← eval.query.graph.of_segment sg
          let (_, self1) ← eval.query.graph.GraphBuilder.edge B1 nd sp next
          let (_, pi1) ← eval.paths.PathIndex.insert self1.paths p 0#usize next
          ok (cont (self1.nodes, self1.last, pi1, self1.pats, self1.pat_index, self1.edges,
            self1.edge_index, self1.ends, next, i2))) ⦃ _ ⦄
      simp only at hnext hn1 hl1 hpa1 hpp1 hpk1 hee1 hek1 hen1
      -- the part
      obtain ⟨sp, hsp, hspv⟩ := spec_imp_exists (of_segment_spec hsg)
      rw [hsp, bind_ok]
      -- the edge
      have ht1 : GraphTables B1 :=
        tables_of hrep.tables (by omega) hpp1 hpk1 hee1 hek1
      have hndlt : nd.val < B1.nodes.val := by
        have h3 : nd.val < B.nodes.val := (hrep.held _ hpa).2
        omega
      have hnxlt : next.val < B1.nodes.val := by rw [hnext]; omega
      obtain ⟨⟨added, B2⟩, hed, hn2, hl2, hpa2, hen2, hpk2, hpl2, hps2, hel2, ht2, hE2, -⟩ :=
        spec_imp_exists (edge_raw_spec ht1 hndlt hnxlt sp
          (by rw [hpp1]; omega) (by rw [hee1]; omega))
      rw [hed, bind_ok]
      show (do
          let (_, pi1) ← eval.paths.PathIndex.insert B2.paths p 0#usize next
          ok (cont (B2.nodes, B2.last, pi1, B2.pats, B2.pat_index, B2.edges,
            B2.edge_index, B2.ends, next, i2))) ⦃ _ ⦄
      simp only at hn2 hl2 hpa2 hen2 hpk2 hpl2 hps2 hel2 ht2 hE2
      -- the index
      have hix1 : IxMap B2.paths m' := by rw [hpa2, hpa1]; exact hrep.ix
      have hroomix : m'.length + 1 ≤ Usize.max := by omega
      obtain ⟨⟨added2, pi1⟩, hins, -, hix⟩ :=
        spec_imp_exists (ix_insert_map hix1 p next hpnot hroomix)
      rw [hins, bind_ok]
      show (ok (cont (B2.nodes, B2.last, pi1, B2.pats, B2.pat_index, B2.edges,
            B2.edge_index, B2.ends, next, i2)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      simp only at hix
      have hg1 : (builderGraph B1).edges = (builderGraph B).edges :=
        builderGraph_edges_congr hee1 (fun e _ => by rw [hpp1])
      rw [hnext] at hix
      have hE : ∀ e, e ∈ (builderGraph B2).edges ↔
          e ∈ (builderGraph B).edges ∨ e = (nd.val, SegPat.ofSegment g, B.nodes.val) := by
        intro e
        rw [hE2 e, hg1, hspv, hnext]
      obtain ⟨hrep', hlang'⟩ := hrep.add hpa hpak hpk (by rw [hn2, hn1]) (by rw [hl2, hl1])
        (by rw [hen2, hen1]) ht2 hE (by rw [← hee1]; omega) (by rw [← hpp1]; omega) hix
      refine ⟨⟨by rw [hi2v]; simp; omega, m' ++ [(p, B.nodes)], hpre.trans (List.prefix_append _ _),
        by simp [hlen, hi2v]; omega, ?_, ?_, ?_, ⟨p, ?_, ?_⟩, ?_⟩, by rw [hi2v]; simp; omega⟩
      · exact hrep'
      · show B2.last = b1.last
        rw [hl2, hl1]; exact hlast
      · intro k; exact (hlang' k).trans (hlang k)
      · simp only [List.mem_append, List.mem_singleton]
        exact Or.inr (by rw [hnext])
      · show PathRep heap p.val (κ.take (κ.length - i2.val))
        rw [hkey]; exact hpk
      · intro j st hj hjs
        simp only at hj
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_singleton, not_or]
        refine ⟨hfree j st (by omega) hjs, ?_⟩
        intro e
        have := hway.ne (i := j) (j := i2.val) (by omega) hjs hst
        exact this (by simp only; exact e.symm)
    · simp only [hc, ↓reduceIte, spec_ok]
      have hi0 : i.val = 0 := by
        have : ¬ 0 < i.val := by simpa using hc
        omega
      rw [hi0, Nat.sub_zero, List.take_length] at hpak
      exact ⟨m', hpre, hrep, hlast, hlang, pa, hpa, hpak⟩
  · refine ⟨by simp, m1, List.prefix_refl _, by simp, h1, rfl, fun k => Iff.rfl, ⟨p0, hat, ?_⟩, ?_⟩
    · simpa using hp0
    · intro j st _ hjs
      exact hnot st (List.mem_of_getElem? hjs)

/-- **`GraphBuilder::after`**: the node of a path, after the nodes of the paths above it; the builder
holds the path and spells the same keys. -/
theorem after_spec {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    (h : TrieRep heap b m c) (path : Usize) {κ : Key} (hp : PathRep heap path.val κ)
    (hroom : heap.cells.val.length + c + 4 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.after b heap path ⦃ r =>
      ∃ m', m <+: m' ∧ TrieRep heap r.2 m' c ∧ r.2.last = b.last ∧
        (∀ k, EndLang heap r.2 m' k ↔ EndLang heap b m k) ∧ (path, r.1) ∈ m' ⦄ := by
  unfold eval.query.graph.GraphBuilder.after
  refine spec_bind (h.root_spec hw) ?_
  rintro ⟨added, pi⟩ ⟨m1, hpre1, h01, -, h1, hl1⟩
  show (do
    let (nd, steps) ← eval.paths.known_above heap pi 0#usize path
    let (i1, o, pi1, v, kt, v1, kt1, ens, at1) ←
      eval.query.graph.GraphBuilder.after_loop b.nodes b.last pi b.pats b.pat_index b.edges
        b.edge_index b.ends nd steps (alloc.vec.Vec.len steps)
    ok (at1, afterR (i1, o, pi1, v, kt, v1, kt1, ens, at1))) ⦃ _ ⦄
  refine spec_bind (known_above_spec_of hw (fun p => p ∈ m1.map (·.1)) (fun p v => (p, v) ∈ m1)
    (ix_get_map h1.ix) (List.mem_map.mpr ⟨_, h01, rfl⟩) path κ hp) ?_
  rintro ⟨nd, steps⟩ ⟨hway, hnot, p0, hp0, hpr0, -⟩
  show (do
    let (i1, o, pi1, v, kt, v1, kt1, ens, at1) ←
      eval.query.graph.GraphBuilder.after_loop b.nodes b.last pi b.pats b.pat_index b.edges
        b.edge_index b.ends nd steps (alloc.vec.Vec.len steps)
    ok (at1, afterR (i1, o, pi1, v, kt, v1, kt1, ens, at1))) ⦃ _ ⦄
  refine spec_bind (after_loop_spec (b1 := { b with paths := pi }) steps hway h1 hnot hp0 hpr0
    hroom) ?_
  rintro ⟨i1, o, pi1, v, kt, v1, kt1, ens, at1⟩ ⟨m', hpre, hrep, hlast, hlang, p, hpm, hpk⟩
  show (ok (at1, afterR (i1, o, pi1, v, kt, v1, kt1, ens, at1)) : Result _) ⦃ _ ⦄
  rw [spec_ok]
  have hpp : p = path := UScalar.eq_of_val_eq (hw.2.2.1 _ _ _ hpk hp)
  subst hpp
  exact ⟨m', hpre1.trans hpre, hrep, hlast, fun k => (hlang k).trans (hl1 k), hpm⟩

/-- **`GraphBuilder::end_node`**: the end node, made when there is none; the builder spells the
same keys. -/
theorem end_node_spec (h : TrieRep heap b m c) (hm : m ≠ [])
    (hroom : heap.cells.val.length + 3 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.end_node b ⦃ r =>
      TrieRep heap r.2 m c ∧ r.2.last = some r.1 ∧
        ∀ k, EndLang heap r.2 m k ↔ EndLang heap b m k ⦄ := by
  unfold eval.query.graph.GraphBuilder.end_node
  have hlast := h.last
  cases hl : b.last with
  | some n =>
    show (ok (n, b) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨h, hl, fun k => Iff.rfl⟩
  | none =>
    simp only
    rw [hl] at hlast
    obtain ⟨hends, hheld⟩ := hlast
    have hml := h.length_le
    have hnl := h.nodes_le
    rw [hl] at hnl
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero] at hnl
    obtain ⟨⟨n, b1⟩, hfr, hn, hn1, hl1, hpa1, hpp1, hpk1, hee1, hek1, hen1⟩ :=
      spec_imp_exists (fresh_spec b (by omega))
    rw [hfr, bind_ok]
    simp only at hn hn1 hl1 hpa1 hpp1 hpk1 hee1 hek1 hen1
    have hends1 : IdSetRep ({ b1 with last := some n } : eval.query.graph.GraphBuilder).ends [] := by
      show IdSetRep b1.ends []; rw [hen1]; exact hends
    obtain ⟨⟨added, b2⟩, hend, -, hends2, hb2⟩ :=
      spec_imp_exists (end_raw_spec hends1 (n := n) (by show n.val < b1.nodes.val; rw [hn]; omega)
        (by simp; scalar_tac))
    show (do
      let (_, self2) ← eval.query.graph.GraphBuilder.end { b1 with last := some n } n
      ok (n, self2)) ⦃ _ ⦄
    rw [hend, bind_ok]
    show (ok (n, b2) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    simp only at hends2 hb2
    simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at hends2
    have hg : (builderGraph b2).edges = (builderGraph b).edges := by
      rw [hb2]
      exact builderGraph_edges_congr hee1 (fun e _ => by rw [hpp1])
    have h0 := h.root hm
    have hlt : ∀ q ∈ m, q.2.val < n.val := fun q hq => by rw [hn]; exact h.values_lt hq
    have hrep : TrieRep heap b2 m c := by
      rw [hb2]
      refine
        { tables := tables_of h.tables (by simp only; omega) hpp1 hpk1 hee1 hek1
          ix := by show IxMap b1.paths m; rw [hpa1]; exact h.ix
          start := by show 0 < b1.nodes.val; omega
          held := fun q hq => ⟨(h.held q hq).1,
            (by show q.2.val < b1.nodes.val; have := h.values_lt hq; omega)⟩
          root := h.root
          apart := h.apart
          from_held := fun e he => h.from_held e (by rw [← hg, hb2]; exact he)
          into_start := fun e he => h.into_start e (by rw [← hg, hb2]; exact he)
          into_held := fun x pat q he hq => by
            obtain ⟨q', hq', κ, s, hx, hk, hks, hpat⟩ :=
              h.into_held x pat q (by rw [← hg, hb2]; exact he) hq
            exact ⟨q', hq', κ, s, hx, hk, hks, hpat⟩
          parent := fun q hq κ s hk => by
            obtain ⟨q', hq', hk', he⟩ := h.parent q hq κ s hk
            exact ⟨q', hq', hk', by rw [← hb2, hg]; exact he⟩
          last := ⟨by show n.val < b1.nodes.val; rw [hn]; omega, hends2, h0,
            fun q hq e => by have := hlt q hq; rw [e] at this; exact lt_irrefl _ this,
            fun e he => Or.inl (hheld e (by rw [← hg, hb2]; exact he))⟩
          nodes_le := by show b1.nodes.val ≤ _; simp; omega
          edges_le := by show b1.edges.val.length ≤ _; rw [hee1]; exact h.edges_le
          pats_le := by show b1.pats.val.length ≤ _; rw [hpp1]; exact h.pats_le }
    refine ⟨hrep, by rw [hb2], fun k => ⟨?_, ?_⟩⟩
    · rintro ⟨n', hl', q, hq, κ, pat, w, x, hk, he, -⟩
      rw [hb2] at hl'
      simp only [Option.some.injEq] at hl'
      subst hl'
      rw [hg] at he
      obtain ⟨q', hq', hy⟩ := hheld _ he
      have := hlt q' hq'
      simp only at hy
      omega
    · rintro ⟨n', hl', -⟩
      exact absurd hl' (by rw [hl]; simp)

/-- **An edge into the end node** from a node of a path: the builder spells the keys it spelled,
and the keys whose last part the edge spells after a key that the path matches. -/
theorem end_edge_spec (h : TrieRep heap b m c) {n : Usize} (hl : b.last = some n) {x : Usize}
    (hx : Holds m x.val) (pat : eval.query.graph.SegPat)
    (hroom : heap.cells.val.length + c + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.edge b x pat n ⦃ r =>
      TrieRep heap r.2 m (c + 1) ∧ r.2.last = b.last ∧
        ∀ k, EndLang heap r.2 m k ↔ EndLang heap b m k ∨
          ∃ q ∈ m, q.2.val = x.val ∧ ∃ κ w s, PathRep heap q.1.val κ ∧ k = w ++ [s] ∧
            Key.Matches κ w ∧ (decodeSegPat pat).Spells s ⦄ := by
  have hlast := h.last
  rw [hl] at hlast
  obtain ⟨hn, hends, h0, hne, hin⟩ := hlast
  have hml := h.length_le
  have hel := h.edges_le
  have hpl := h.pats_le
  obtain ⟨q0, hq0, hqx⟩ := hx
  have hxl : x.val < b.nodes.val := by rw [← hqx]; exact h.values_lt hq0
  refine spec_mono (edge_raw_spec h.tables hxl hn pat (by omega) (by omega)) ?_
  rintro ⟨added, b2⟩ ⟨hn2, hl2, hpa2, hen2, -, hpl2, -, hel2, ht2, hE2, -⟩
  simp only at hn2 hl2 hpa2 hen2 hpl2 hel2 ht2 hE2
  have hn0 : n.val ≠ 0 := by
    intro e
    exact hne _ h0 (UScalar.eq_of_val_eq (by simp [e]))
  have hrep : TrieRep heap b2 m (c + 1) := by
    refine
      { tables := ht2
        ix := by rw [hpa2]; exact h.ix
        start := by rw [hn2]; exact h.start
        held := fun q hq => ⟨(h.held q hq).1, by rw [hn2]; exact h.values_lt hq⟩
        root := h.root
        apart := h.apart
        from_held := ?_
        into_start := ?_
        into_held := ?_
        parent := fun q hq κ s hk => by
          obtain ⟨q', hq', hk', he⟩ := h.parent q hq κ s hk
          exact ⟨q', hq', hk', (hE2 _).mpr (Or.inl he)⟩
        last := ?_
        nodes_le := by rw [hn2, hl2]; exact h.nodes_le
        edges_le := by omega
        pats_le := by omega }
    · intro e he
      rcases (hE2 e).mp he with he | rfl
      · exact h.from_held e he
      · exact ⟨q0, hq0, hqx⟩
    · intro e he
      rcases (hE2 e).mp he with he | rfl
      · exact h.into_start e he
      · exact hn0
    · intro y pat' q he hq
      rcases (hE2 _).mp he with he | he
      · exact h.into_held y pat' q he hq
      · simp only [Prod.mk.injEq] at he
        exact absurd (UScalar.eq_of_val_eq he.2.2) (hne q hq)
    · show match b2.last with
        | none => _
        | some n => _
      rw [hl2, hl]
      refine ⟨by rw [hn2]; exact hn, by rw [hen2]; exact hends, h0, hne, fun e he => ?_⟩
      rcases (hE2 e).mp he with he | rfl
      · exact hin e he
      · exact Or.inr rfl
  refine ⟨hrep, hl2, fun k => ⟨?_, ?_⟩⟩
  · rintro ⟨n', hl', q, hq, κ, pat', w, s, hk, he, hkw, hm, hs⟩
    rw [hl2, hl] at hl'
    simp only [Option.some.injEq] at hl'
    subst hl'
    rcases (hE2 _).mp he with he | he
    · exact Or.inl ⟨n, hl, q, hq, κ, pat', w, s, hk, he, hkw, hm, hs⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨hqx', rfl, -⟩ := he
      exact Or.inr ⟨q, hq, hqx', κ, w, s, hk, hkw, hm, hs⟩
  · rintro (⟨n', hl', q, hq, κ, pat', w, s, hk, he, hkw, hm, hs⟩ |
      ⟨q, hq, hqx', κ, w, s, hk, hkw, hm, hs⟩)
    · exact ⟨n', by rw [hl2]; exact hl', q, hq, κ, pat', w, s, hk, (hE2 _).mpr (Or.inl he), hkw,
        hm, hs⟩
    · exact ⟨n, by rw [hl2]; exact hl, q, hq, κ, decodeSegPat pat, w, s, hk,
        (hE2 _).mpr (Or.inr (by rw [hqx'])), hkw, hm, hs⟩

theorem TrieRep.mono (h : TrieRep heap b m c) {c' : Nat} (hc : c ≤ c') : TrieRep heap b m c' :=
  { h with
    edges_le := le_trans h.edges_le (by omega)
    pats_le := le_trans h.pats_le (by omega) }

/-- A key ends with a label exactly when it is a key the label follows. -/
theorem matches_label_iff {κ k : Key} {l : Nat} :
    Key.Matches (κ ++ [Segment.label l]) k ↔
      ∃ w s, k = w ++ [s] ∧ Key.Matches κ w ∧ (SegPat.label l).Spells s := by
  constructor
  · intro hm
    obtain ⟨w, s, rfl, hw, hs⟩ := matches_snoc_inv hm
    exact ⟨w, s, rfl, hw, (SegPat.ofSegment_spells _ _).mpr hs⟩
  · rintro ⟨w, s, rfl, hw, hs⟩
    exact matches_snoc hw ((SegPat.ofSegment_spells (.label l) s).mp hs)

/-- **`end_given`**: the chain of the key of a `given` (the path of its instance, then its label)
to the end node; the builder spells the keys it spelled and those that the key matches. -/
theorem end_given_spec {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    (h : TrieRep heap b m c) (g : eval.query.machine.GivenAt) {κ : Key}
    (hp : PathRep heap g.instance.val κ) (hroom : heap.cells.val.length + c + 4 ≤ Usize.max) :
    eval.query.graph.end_given heap b g ⦃ r =>
      ∃ m', m <+: m' ∧ TrieRep heap r m' (c + 1) ∧
        ∀ k, EndLang heap r m' k ↔ EndLang heap b m k ∨
          Key.Matches (κ ++ [Segment.label g.label.val]) k ⦄ := by
  unfold eval.query.graph.end_given
  refine spec_bind (after_spec hw h g.instance hp hroom) ?_
  rintro ⟨nd, b1⟩ ⟨m', hpre, h1, hl1, hlang1, hmem⟩
  show (do
    let (e, b2) ← eval.query.graph.GraphBuilder.end_node b1
    let (_, b3) ← eval.query.graph.GraphBuilder.edge b2 nd
      (eval.query.graph.SegPat.Label g.label) e
    ok b3) ⦃ _ ⦄
  have hm' : m' ≠ [] := List.ne_nil_of_mem hmem
  refine spec_bind (end_node_spec h1 hm' (by omega)) ?_
  rintro ⟨e, b2⟩ ⟨h2, hl2, hlang2⟩
  show (do
    let (_, b3) ← eval.query.graph.GraphBuilder.edge b2 nd
      (eval.query.graph.SegPat.Label g.label) e
    ok b3) ⦃ _ ⦄
  refine spec_bind (end_edge_spec h2 hl2 ⟨_, hmem, rfl⟩ (.Label g.label) (by omega)) ?_
  rintro ⟨added, b3⟩ ⟨h3, -, hlang3⟩
  show (ok b3 : Result _) ⦃ _ ⦄
  rw [spec_ok]
  refine ⟨m', hpre, h3, fun k => ?_⟩
  rw [hlang3 k, hlang2 k, hlang1 k, matches_label_iff]
  apply or_congr_right
  constructor
  · rintro ⟨q, hq, hqn, κ', w, s, hk, hkw, hw', hs⟩
    have : q = (g.instance, nd) := h1.apart q hq _ hmem (UScalar.eq_of_val_eq hqn)
    subst this
    obtain rfl := given_pathRep_functional hp hk
    exact ⟨w, s, hkw, hw', hs⟩
  · rintro ⟨w, s, hkw, hw', hs⟩
    exact ⟨_, hmem, rfl, κ, w, s, hp, hkw, hw', hs⟩

end Trie

end Lemma.Link.QueryGraph
