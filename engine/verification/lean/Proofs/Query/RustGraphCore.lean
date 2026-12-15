module
public import Proofs.Query.RustGraphRuns
public import Proofs.Query.RustIdSet
public import Proofs.KeyGraphChain

/-! Part C5 of goal 5, the stable core of `engine/src/core/eval/query/graph.rs` (proof plan 2.8): the parts
of a key graph (`seg_spells`, `of_segment`), `KeyGraph::size`, `KeyGraph::chain` (the Lean
`KeyGraph.chain`) and `KeyGraph::spells`, which decides `KeyGraph.Spells` (G8, `spells_spec`), and
every operation of `GraphBuilder` but `finish` (`Proofs/Query/RustGraphFinish.lean`): each returns
`ok` and keeps `BuilderRep`, with what the builder has been given growing by the edge (a run of one
part), the chain (the run of the parts of its key) or the end that it adds. So the graph of a
builder spells exactly the keys that the runs and ends given to it spell (`builderRep_spells`). The
room is a bound on the lengths of the lists of the builder and on its number of nodes (`Usize.max`),
stated in each. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable

/-! ## Parts of key graphs -/

theorem decodeSegPat_inj {p q : eval.query.graph.SegPat} (h : decodeSegPat p = decodeSegPat q) :
    p = q := by
  cases p <;> cases q <;> simp only [decodeSegPat, reduceCtorEq, SegPat.label.injEq,
    SegPat.application.injEq, SegPat.positions.injEq] at h
  all_goals first
    | rfl
    | rw [usize_ext h.1, usize_ext h.2]
    | rw [usize_ext h]

theorem patKey_inj {p q : eval.query.graph.SegPat} (h : patKey p = patKey q) : p = q := by
  cases p <;> cases q <;> simp only [patKey, Prod.mk.injEq] at h
  all_goals first
    | rfl
    | (exfalso; omega)
    | rw [usize_ext h.2.1, usize_ext h.2.2]
    | rw [usize_ext h.2.1]

/-- The numbers of `pat_key`. -/
def patKeyU : eval.query.graph.SegPat → Usize × Usize × Usize
  | .Label l => (0#usize, l, 0#usize)
  | .Application n => (1#usize, n, 0#usize)
  | .Positions lo hi => (2#usize, lo, hi)
  | .AnyPosition => (3#usize, 0#usize, 0#usize)

theorem pat_key_eq (p : eval.query.graph.SegPat) :
    eval.query.graph.pat_key p = ok (patKeyU p) := by
  cases p <;> rfl

theorem patKeyU_val (p : eval.query.graph.SegPat) :
    (patKeyU p).1.val = (patKey p).1 ∧ (patKeyU p).2.1.val = (patKey p).2.1 ∧
      (patKeyU p).2.2.val = (patKey p).2.2 := by
  cases p <;> simp [patKeyU, patKey]

/-- `seg_spells`: whether a part of a key graph spells a part of a key (`SegPat.Spells`). -/
theorem seg_spells_spec (p : eval.query.graph.SegPat) {s : eval.heap.Seg} {x : Segment}
    (hs : SegRep s x) :
    eval.query.graph.seg_spells p s ⦃ r => (r = true ↔ (decodeSegPat p).Spells x) ⦄ := by
  cases s <;> cases x <;> simp only [SegRep, NatRep] at hs
  all_goals obtain ⟨rfl, -⟩ := hs
  all_goals cases p
  all_goals simp [eval.query.graph.seg_spells, decodeSegPat, SegPat.Spells]
  all_goals first
    | exact ⟨fun h => h ▸ rfl, fun h => (usize_ext h).symm⟩
    | (split_ifs <;> simp_all)

/-- `of_segment`: the part of a key graph that a part of a key of the world spells
(`SegPat.ofSegment`). -/
theorem of_segment_spec {s : eval.heap.Seg} {x : Segment} (hs : SegRep s x) :
    eval.query.graph.of_segment s ⦃ p => decodeSegPat p = SegPat.ofSegment x ⦄ := by
  unfold eval.query.graph.of_segment
  cases s <;> cases x <;> simp only [SegRep, NatRep] at hs
  · simp [decodeSegPat, SegPat.ofSegment, hs.1]
  · simp [decodeSegPat, SegPat.ofSegment, hs.1]
  · rename_i u j
    obtain ⟨hu, -⟩ := hs
    subst hu
    cases hj : u.val with
    | zero => simp [decodeSegPat, SegPat.ofSegment, hj]
    | succ j => simp [decodeSegPat, SegPat.ofSegment, hj]

/-- `pat_key` and `patKey` agree. -/
theorem patKeyU_keyGet (t : eval.table.KeyTable) (p : eval.query.graph.SegPat) :
    keyGet t (patKeyU p).1.val (patKeyU p).2.1.val (patKeyU p).2.2.val =
      keyGet t (patKey p).1 (patKey p).2.1 (patKey p).2.2 := by
  obtain ⟨h1, h2, h3⟩ := patKeyU_val p
  rw [h1, h2, h3]

/-! ## Tables -/

/-- A key has no value exactly when no entry has it. -/
theorem keyGet_none_iff (t : eval.table.KeyTable) (key : Usize × Usize × Usize) :
    keyGet t key.1.val key.2.1.val key.2.2.val = none ↔ ∀ e ∈ t.entries.val, e.key ≠ key := by
  constructor
  · intro h e he hek
    have := keyGet_entry he
    rw [hek] at this
    exact this h
  · intro h
    by_contra hne
    obtain ⟨e, he, h1, h2, h3⟩ := entry_of_keyGet hne
    exact h e he (Prod.ext (usize_ext h1) (Prod.ext (usize_ext h2) (usize_ext h3)))

/-- A well formed table whose keys with a value are all in a list has no more entries than it. -/
theorem entries_le {t : eval.table.KeyTable} (hw : WfKeyTable t) (L : List (Nat × Nat × Nat))
    (h : ∀ a b c, keyGet t a b c ≠ none → (a, b, c) ∈ L) : t.entries.val.length ≤ L.length := by
  have hsub : (t.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)) ⊆ L := by
    intro k hk'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk'
    exact h _ _ _ (keyGet_entry he)
  have := (hw.1.subperm hsub).length_le
  simpa using this

/-- The tables of the parts and of the edges of a builder: well formed, and each finds exactly its
items; the edges are between its nodes and their parts are in `pats`. -/
structure GraphTables (b : eval.query.graph.GraphBuilder) : Prop where
  pat_index : WfKeyTable b.pat_index
  pats_find : ∀ i p, b.pats.val[i]? = some p →
    keyGet b.pat_index (patKey p).1 (patKey p).2.1 (patKey p).2.2 = some i
  pats_index : ∀ a c d i, keyGet b.pat_index a c d = some i →
    ∃ p, b.pats.val[i]? = some p ∧ patKey p = (a, c, d)
  edge_index : WfKeyTable b.edge_index
  edges_find : ∀ a i c, keyGet b.edge_index a i c ≠ none ↔
    ∃ e ∈ b.edges.val, e.1.val = a ∧ e.2.1.val = i ∧ e.2.2.val = c
  edges_lt : ∀ e ∈ b.edges.val,
    e.1.val < b.nodes.val ∧ e.2.1.val < b.pats.val.length ∧ e.2.2.val < b.nodes.val

section Builder

variable {b : eval.query.graph.GraphBuilder} {A : Built}

theorem builderRep_tables (h : BuilderRep b A) : GraphTables b :=
  ⟨h.pat_index, h.pats_find, h.pats_index, h.edge_index, h.edges_find, h.edges_lt⟩

theorem GraphTables.pat_entries (ht : GraphTables b) :
    b.pat_index.entries.val.length ≤ b.pats.val.length := by
  have := entries_le ht.pat_index (b.pats.val.map patKey) (fun a c d hne => by
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨p, hp, hk⟩ := ht.pats_index a c d i hi
    exact List.mem_map.mpr ⟨p, List.mem_of_getElem? hp, hk⟩)
  simpa using this

theorem GraphTables.edge_entries (ht : GraphTables b) :
    b.edge_index.entries.val.length ≤ b.edges.val.length := by
  have := entries_le ht.edge_index (b.edges.val.map fun e => (e.1.val, e.2.1.val, e.2.2.val))
    (fun a i c hne => by
      obtain ⟨e, he, h1, h2, h3⟩ := (ht.edges_find a i c).mp hne
      exact List.mem_map.mpr ⟨e, he, by rw [h1, h2, h3]⟩)
  simpa using this

/-- The part of a position of `pats` has that position. -/
theorem GraphTables.pat_pos (ht : GraphTables b) {i j : Nat} {p : eval.query.graph.SegPat}
    (hi : b.pats.val[i]? = some p) (hj : b.pats.val[j]? = some p) : i = j := by
  have h1 := ht.pats_find i p hi
  have h2 := ht.pats_find j p hj
  rw [h1] at h2
  exact Option.some.inj h2

/-- An edge of the graph of a builder with the part `p` at the position `i` of `pats` is an edge of
the builder with that position. -/
theorem GraphTables.edge_of_graph (ht : GraphTables b) {x y i : Nat} {p : eval.query.graph.SegPat}
    (hi : b.pats.val[i]? = some p) (he : (x, decodeSegPat p, y) ∈ (builderGraph b).edges) :
    ∃ e ∈ b.edges.val, e.1.val = x ∧ e.2.1.val = i ∧ e.2.2.val = y := by
  obtain ⟨e, he', q, hq, rfl, hqp, rfl⟩ := mem_builderGraph_edges.mp he
  have hpq := decodeSegPat_inj hqp
  subst hpq
  exact ⟨e, he', rfl, ht.pat_pos hq hi, rfl⟩

theorem builderGraph_edges_congr {b' : eval.query.graph.GraphBuilder} (he : b'.edges = b.edges)
    (hp : ∀ e ∈ b.edges.val, b'.pats.val[e.2.1.val]? = b.pats.val[e.2.1.val]?) :
    (builderGraph b').edges = (builderGraph b).edges := by
  simp only [builderGraph, he]
  exact List.filterMap_congr (fun e h => by rw [hp e h])

/-! ## Keeping `BuilderRep` -/

theorem run_congr {g g' : KeyGraph} {S : Nat → Prop} (hg : ∀ e, e ∈ g'.edges ↔ e ∈ g.edges)
    {x z : Nat} {ps : List SegPat} : Run g' S x ps z ↔ Run g S x ps z := by
  constructor
  · rintro ⟨p, y, ps', he, hz, rfl⟩
    exact ⟨p, y, ps', (hg _).mp he, suffixPath_transfer (P := fun _ => True)
      (fun _ _ => Iff.rfl) (fun y q w _ _ h => ⟨(hg _).mp h, trivial⟩) hz trivial, rfl⟩
  · rintro ⟨p, y, ps', he, hz, rfl⟩
    exact ⟨p, y, ps', (hg _).mpr he, suffixPath_transfer (P := fun _ => True)
      (fun _ _ => Iff.rfl) (fun y q w _ _ h => ⟨(hg _).mpr h, trivial⟩) hz trivial, rfl⟩

/-- A builder with the same keys, ends and edges of its graph, its tables well formed, its parts
kept, and at least the nodes, stands for what the first stands for. -/
theorem rep_of_same {b' : eval.query.graph.GraphBuilder} (h : BuilderRep b A) (ht : GraphTables b')
    (hn : b.nodes.val ≤ b'.nodes.val) (hk : b'.keys = b.keys) (he : b'.ends = b.ends)
    (hp : ∀ (c : Nat) q, b.pats.val[c]? = some q → b'.pats.val[c]? = some q)
    (hg : ∀ e, e ∈ (builderGraph b').edges ↔ e ∈ (builderGraph b).edges) : BuilderRep b' A := by
  have hS : IsSuffix b' = IsSuffix b := by unfold IsSuffix; rw [hk]
  refine ⟨⟨by have := h.start.1; omega, by rw [hS]; exact h.start.2⟩, hk ▸ h.keys,
    fun a c d n hn' => ?_, fun a c d n hn' ha => ?_, fun a c n hn' => ?_, ht.pat_index,
    ht.pats_find, ht.pats_index, ht.edge_index, ht.edges_find, ht.edges_lt, he ▸ h.ends,
    fun n hn' => ?_, fun r hr => ?_, fun x hx ps z => ?_⟩
  · rw [hk] at hn'; have := h.keys_lt a c d n hn'; omega
  · rw [hk] at hn'; rw [hS]; exact h.keys_apart a c d n hn' ha
  · rw [hk] at hn'
    obtain ⟨hlt, hne, p, hpc, hout⟩ := h.suffix a c n hn'
    exact ⟨hlt, hne, p, hp c p hpc, fun q y => (hg _).trans (hout q y)⟩
  · have := h.ends_lt n hn'; omega
  · obtain ⟨h1, h2, h3, h4⟩ := h.runs_lt r hr
    rw [hS]; exact ⟨by omega, by omega, h3, h4⟩
  · rw [hS] at hx ⊢
    exact (run_congr hg).trans (h.runs x hx ps z)

theorem suffixPath_lt {g : KeyGraph} {S : Nat → Prop} {N : Nat}
    (hE : ∀ e ∈ g.edges, e.2.2 < N) {y z : Nat} {ps : List SegPat} (h : SuffixPath g S y ps z)
    (hy : y < N) : z < N := by
  induction h with
  | stop _ => exact hy
  | step _ he _ ih => exact ih (hE _ he)

theorem graph_edges_lt (ht : GraphTables b) : ∀ e ∈ (builderGraph b).edges,
    e.1 < b.nodes.val ∧ e.2.2 < b.nodes.val := by
  rintro ⟨x, q, y⟩ he
  obtain ⟨e, he', -, -, rfl, -, rfl⟩ := mem_builderGraph_edges.mp he
  exact ⟨(ht.edges_lt e he').1, (ht.edges_lt e he').2.2⟩

/-- **Adding a run**: a builder with the same nodes, keys and ends, whose graph gains an edge from a
node not of a suffix to a node with a suffix path, stands for what the first stands for and the run
of that edge and that suffix path. -/
theorem rep_add_run {b' : eval.query.graph.GraphBuilder} (h : BuilderRep b A) (ht : GraphTables b')
    (hn : b'.nodes = b.nodes) (hk : b'.keys = b.keys) (he : b'.ends = b.ends)
    (hp : ∀ (c : Nat) q, b.pats.val[c]? = some q → b'.pats.val[c]? = some q)
    {x y z : Nat} {q : SegPat} {ps : List SegPat} (hx : x < b.nodes.val) (hxs : ¬ IsSuffix b x)
    (hy : SuffixPath (builderGraph b) (IsSuffix b) y ps z) (hyl : y < b.nodes.val)
    (hg : ∀ e, e ∈ (builderGraph b').edges ↔ e ∈ (builderGraph b).edges ∨ e = (x, q, y)) :
    BuilderRep b' ⟨A.runs ++ [(x, q :: ps, z)], A.ends⟩ := by
  have hS : IsSuffix b' = IsSuffix b := by unfold IsSuffix; rw [hk]
  have hSOK := builderRep_suffixOK h
  have hz : z < b.nodes.val :=
    suffixPath_lt (fun e he => (graph_edges_lt (builderRep_tables h) e he).2) hy hyl
  have hzs : ¬ IsSuffix b z := suffixPath_last hy
  -- the edges out of the nodes of suffixes are kept
  have hout : ∀ n, IsSuffix b n → ∀ q' w, (n, q', w) ∈ (builderGraph b').edges ↔
      (n, q', w) ∈ (builderGraph b).edges := by
    intro n hn' q' w
    rw [hg]
    constructor
    · rintro (h1 | h1)
      · exact h1
      · simp only [Prod.mk.injEq] at h1
        exact absurd (h1.1 ▸ hn') hxs
    · exact Or.inl
  have hsp : ∀ {y z : Nat} {ps : List SegPat}, SuffixPath (builderGraph b') (IsSuffix b) y ps z ↔
      SuffixPath (builderGraph b) (IsSuffix b) y ps z := by
    intro y z ps
    constructor
    · intro h'
      exact suffixPath_transfer (P := fun _ => True) (fun _ _ => Iff.rfl)
        (fun n q' w _ hs he' => ⟨(hout n hs q' w).mp he', trivial⟩) h' trivial
    · intro h'
      exact suffixPath_transfer (P := fun _ => True) (fun _ _ => Iff.rfl)
        (fun n q' w _ hs he' => ⟨(hout n hs q' w).mpr he', trivial⟩) h' trivial
  have hrun : ∀ x' ps' z', Run (builderGraph b') (IsSuffix b) x' ps' z' ↔
      Run (builderGraph b) (IsSuffix b) x' ps' z' ∨ (x' = x ∧ ps' = q :: ps ∧ z' = z) := by
    intro x' ps' z'
    constructor
    · rintro ⟨q', y', ps'', he', hz', rfl⟩
      rcases (hg _).mp he' with he'' | he''
      · exact Or.inl ⟨q', y', ps'', he'', hsp.mp hz', rfl⟩
      · simp only [Prod.mk.injEq] at he''
        obtain ⟨rfl, rfl, rfl⟩ := he''
        obtain ⟨rfl, rfl⟩ := suffixPath_unique hSOK (hsp.mp hz') hy
        exact Or.inr ⟨rfl, rfl, rfl⟩
    · rintro (⟨q', y', ps'', he', hz', rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨q', y', ps'', (hg _).mpr (Or.inl he'), hsp.mpr hz', rfl⟩
      · exact ⟨q, y, ps, (hg _).mpr (Or.inr rfl), hsp.mpr hy, rfl⟩
  refine ⟨⟨by rw [hn]; exact h.start.1, by rw [hS]; exact h.start.2⟩, hk ▸ h.keys,
    fun a c d n hn' => ?_, fun a c d n hn' ha => ?_, fun a c n hn' => ?_, ht.pat_index,
    ht.pats_find, ht.pats_index, ht.edge_index, ht.edges_find, ht.edges_lt, he ▸ h.ends,
    fun n hn' => ?_, fun r hr => ?_, fun x' hx' ps' z' => ?_⟩
  · rw [hk] at hn'; rw [hn]; exact h.keys_lt a c d n hn'
  · rw [hk] at hn'; rw [hS]; exact h.keys_apart a c d n hn' ha
  · rw [hk] at hn'
    obtain ⟨hlt, hne, p, hpc, hout'⟩ := h.suffix a c n hn'
    exact ⟨hlt, hne, p, hp c p hpc, fun q' w => (hout n ⟨a, c, hn'⟩ q' w).trans (hout' q' w)⟩
  · rw [hn]; exact h.ends_lt n hn'
  · rw [hS, hn]
    rcases List.mem_append.mp hr with hr | hr
    · exact h.runs_lt r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨hx, hz, hxs, hzs⟩
  · rw [hS] at hx' ⊢
    rw [hrun, h.runs x' hx' ps' z']
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]

/-- **Adding a node of a suffix**: a builder with one more node, the key `(0, a, c)` of it, and the
edge from it to `a` that spells the part `c`, stands for what the first stands for. -/
theorem rep_add_suffix {b' : eval.query.graph.GraphBuilder} (h : BuilderRep b A)
    (ht : GraphTables b') (hn : b'.nodes.val = b.nodes.val + 1) (he : b'.ends = b.ends)
    (hp : ∀ (c : Nat) q, b.pats.val[c]? = some q → b'.pats.val[c]? = some q)
    (hkw : WfKeyTable b'.keys) {a c : Nat} {p : eval.query.graph.SegPat} (ha : a < b.nodes.val)
    (hpc : b'.pats.val[c]? = some p)
    (hnone : keyGet b.keys 0 a c = none)
    (hkey : ∀ a' c' d', keyGet b'.keys a' c' d' = (keyGet b.keys a' c' d').or
      (if 0 = a' ∧ a = c' ∧ c = d' then some b.nodes.val else none))
    (hg : ∀ e, e ∈ (builderGraph b').edges ↔
      e ∈ (builderGraph b).edges ∨ e = (b.nodes.val, decodeSegPat p, a)) :
    BuilderRep b' A ∧ (∀ y, y < b.nodes.val → (IsSuffix b' y ↔ IsSuffix b y)) ∧
      IsSuffix b' b.nodes.val := by
  have hN := h.start.1
  have hlt := graph_edges_lt (builderRep_tables h)
  -- a key of the new builder is a key of the first, or the new one
  have hkey' : ∀ a' c' d' n, keyGet b'.keys a' c' d' = some n →
      keyGet b.keys a' c' d' = some n ∨ (0 = a' ∧ a = c' ∧ c = d' ∧ n = b.nodes.val) := by
    intro a' c' d' n hk'
    rw [hkey] at hk'
    cases hold : keyGet b.keys a' c' d' with
    | some m => rw [hold] at hk'; exact Or.inl hk'
    | none =>
      rw [hold] at hk'
      simp only [Option.none_or] at hk'
      split at hk'
      · rename_i hc
        exact Or.inr ⟨hc.1, hc.2.1, hc.2.2, (Option.some.inj hk').symm⟩
      · exact absurd hk' (by simp)
  have hSlt : ∀ y, y < b.nodes.val → (IsSuffix b' y ↔ IsSuffix b y) := by
    intro y hy
    constructor
    · rintro ⟨a', c', hk'⟩
      rcases hkey' 0 a' c' y hk' with h1 | ⟨-, -, -, rfl⟩
      · exact ⟨a', c', h1⟩
      · omega
    · rintro ⟨a', c', hk'⟩
      refine ⟨a', c', ?_⟩
      rw [hkey, hk']
      rfl
  have hSN : IsSuffix b' b.nodes.val := by
    refine ⟨a, c, ?_⟩
    rw [hkey, hnone]
    simp
  -- the edges out of the old nodes are kept
  have hold : ∀ y q w, y < b.nodes.val → ((y, q, w) ∈ (builderGraph b').edges ↔
      (y, q, w) ∈ (builderGraph b).edges) := by
    intro y q w hy
    rw [hg]
    constructor
    · rintro (h1 | h1)
      · exact h1
      · simp only [Prod.mk.injEq] at h1; omega
    · exact Or.inl
  have hnew : ∀ q w, (b.nodes.val, q, w) ∈ (builderGraph b').edges ↔
      q = decodeSegPat p ∧ w = a := by
    intro q w
    rw [hg]
    constructor
    · rintro (h1 | h1)
      · have := (hlt _ h1).1; simp at this
      · simp only [Prod.mk.injEq] at h1; exact ⟨h1.2.1, h1.2.2⟩
    · rintro ⟨rfl, rfl⟩; exact Or.inr rfl
  refine ⟨⟨⟨by omega, fun h0 => h.start.2 ((hSlt 0 hN).mp h0)⟩, hkw,
    fun a' c' d' n hn' => ?_, fun a' c' d' n hn' ha' => ?_, fun a' c' n hn' => ?_, ht.pat_index,
    ht.pats_find, ht.pats_index, ht.edge_index, ht.edges_find, ht.edges_lt, he ▸ h.ends,
    fun n hn' => ?_, fun r hr => ?_, fun x hx ps z => ?_⟩, hSlt, hSN⟩
  · rcases hkey' a' c' d' n hn' with h1 | ⟨-, -, -, rfl⟩
    · have := h.keys_lt _ _ _ _ h1; omega
    · omega
  · rcases hkey' a' c' d' n hn' with h1 | ⟨h0, -⟩
    · have hn'' := h.keys_lt _ _ _ _ h1
      rw [hSlt n hn'']
      exact h.keys_apart _ _ _ _ h1 ha'
    · exact absurd h0.symm ha'
  · rcases hkey' 0 a' c' n hn' with h1 | ⟨-, rfl, rfl, rfl⟩
    · have hn'' := h.keys_lt _ _ _ _ h1
      obtain ⟨hlt', hne, p', hpc', hout⟩ := h.suffix a' c' n h1
      exact ⟨hlt', hne, p', hp _ _ hpc', fun q w => (hold n q w hn'').trans (hout q w)⟩
    · refine ⟨ha, fun hm => ?_, p, hpc, hnew⟩
      have := h.ends_lt _ hm; omega
  · have := h.ends_lt n hn'; omega
  · obtain ⟨h1, h2, h3, h4⟩ := h.runs_lt r hr
    exact ⟨by omega, by omega, fun h' => h3 ((hSlt _ h1).mp h'), fun h' => h4 ((hSlt _ h2).mp h')⟩
  · by_cases hxN : x < b.nodes.val
    · have hxs : ¬ IsSuffix b x := fun h' => hx ((hSlt x hxN).mpr h')
      rw [← h.runs x hxs ps z]
      constructor
      · rintro ⟨q, y, ps', he', hz, rfl⟩
        have he'' := (hold x q y hxN).mp he'
        have hy := (hlt _ he'').2
        exact ⟨q, y, ps', he'', suffixPath_transfer (P := fun y => y < b.nodes.val)
          (fun y hy => hSlt y hy)
          (fun y q w hy _ he3 => by
            have := (hold y q w hy).mp he3
            exact ⟨this, (hlt _ this).2⟩) hz hy, rfl⟩
      · rintro ⟨q, y, ps', he', hz, rfl⟩
        have hy := (hlt _ he').2
        exact ⟨q, y, ps', (hold x q y hxN).mpr he', suffixPath_transfer
          (P := fun y => y < b.nodes.val) (fun y hy => (hSlt y hy).symm)
          (fun y q w hy _ he3 => ⟨(hold y q w hy).mpr he3, (hlt _ he3).2⟩) hz hy, rfl⟩
    · constructor
      · rintro ⟨q, y, ps', he', -, rfl⟩
        rcases (hg _).mp he' with h1 | h1
        · have := (hlt _ h1).1; omega
        · simp only [Prod.mk.injEq] at h1
          obtain ⟨rfl, -⟩ := h1
          exact absurd hSN hx
      · intro hr
        have := (h.runs_lt _ hr).1
        omega

/-! ## The raw operations -/

/-- `pat`: the position of a part in `pats`, added after them when it is not there; the graph of the
builder is kept. -/
theorem pat_spec (ht : GraphTables b) (p : eval.query.graph.SegPat)
    (hroom : b.pats.val.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.pat b p ⦃ r =>
      r.2.nodes = b.nodes ∧ r.2.keys = b.keys ∧ r.2.edges = b.edges ∧
      r.2.edge_index = b.edge_index ∧ r.2.ends = b.ends ∧
      r.2.pats.val[r.1.val]? = some p ∧
      (∀ (c : Nat) q, b.pats.val[c]? = some q → r.2.pats.val[c]? = some q) ∧
      r.2.pats.val.length ≤ b.pats.val.length + 1 ∧
      (∀ (c : Nat), b.pats.val[c]? = some p → r.2.pats = b.pats) ∧
      GraphTables r.2 ∧ (builderGraph r.2).edges = (builderGraph b).edges ⦄ := by
  unfold eval.query.graph.GraphBuilder.pat
  rw [pat_key_eq, bind_ok]
  obtain ⟨o, ho, hov⟩ := spec_imp_exists (get_spec b.pat_index (patKeyU p) ht.pat_index)
  rw [ho, bind_ok]
  rw [patKeyU_keyGet] at hov
  cases o with
  | some i =>
    rw [spec_ok]
    dsimp only
    obtain ⟨q, hq, hqk⟩ := ht.pats_index _ _ _ _ hov.symm
    have hqp : q = p := patKey_inj hqk
    subst hqp
    exact ⟨rfl, rfl, rfl, rfl, rfl, hq, fun _ _ h => h, by omega, fun _ _ => rfl, ht, rfl⟩
  | none =>
    have hnone : keyGet b.pat_index (patKey p).1 (patKey p).2.1 (patKey p).2.2 = none := by
      simpa using hov.symm
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec b.pats p (by omega))
    rw [hv, bind_ok]
    have hlv : (alloc.vec.Vec.len v).val = b.pats.val.length + 1 := by
      rw [alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length, hvv]
    obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := alloc.vec.Vec.len v) (y := 1#usize)
      (by rw [hlv]; simp)
    have hent := ht.pat_entries
    obtain ⟨⟨added, kt⟩, hpr, hins, hw'⟩ := spec_imp_exists (insert_spec b.pat_index (patKeyU p)
      i1 ht.pat_index (fun _ => by omega))
    have hget := keyGet_inserted hins
    simp only at hget
    simp only [hi1, bind_ok, hpr]
    show (ok (i1, { b with pats := v, pat_index := kt }) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    have hi1' : i1.val = b.pats.val.length := by rw [hi1v, hlv]; simp
    have hvp : ∀ (c : Nat) q, b.pats.val[c]? = some q → v.val[c]? = some q := by
      intro c q hc
      rw [hvv, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]
      exact hc
    have hvi : v.val[i1.val]? = some p := by rw [hvv, hi1']; simp
    obtain ⟨u1, u2, u3⟩ := patKeyU_val p
    refine ⟨rfl, rfl, rfl, rfl, rfl, hvi, hvp, by rw [hvv]; simp, fun c hc => ?_,
      ⟨hw', fun i q hq => ?_, fun a c d i hi => ?_, ht.edge_index, ht.edges_find,
        fun e he => ?_⟩, ?_⟩
    · have := ht.pats_find c p hc
      rw [hnone] at this
      exact absurd this (by simp)
    · simp only
      rw [hget, u1, u2, u3]
      rw [hvv] at hq
      by_cases hil : i < b.pats.val.length
      · rw [List.getElem?_append_left hil] at hq
        rw [ht.pats_find i q hq]
        rfl
      · rw [List.getElem?_append_right (by omega)] at hq
        have hi0 : i - b.pats.val.length = 0 := by
          by_contra hne
          rw [List.getElem?_eq_none (by simp; omega)] at hq
          exact absurd hq (by simp)
        rw [hi0] at hq
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
        subst hq
        rw [hnone]
        simp only [and_self, ↓reduceIte, Option.none_or, hi1']
        congr 1
        omega
    · simp only at hi
      rw [hget] at hi
      cases hold : keyGet b.pat_index a c d with
      | some m =>
        rw [hold] at hi
        have hmi : m = i := by simpa using hi
        subst hmi
        obtain ⟨q, hq, hqk⟩ := ht.pats_index a c d m hold
        exact ⟨q, hvp _ _ hq, hqk⟩
      | none =>
        rw [hold] at hi
        simp only [Option.none_or] at hi
        split at hi
        · rename_i hc
          cases hi
          refine ⟨p, hvi, ?_⟩
          obtain ⟨h1, h2, h3⟩ := hc
          rw [← h1, ← h2, ← h3, u1, u2, u3]
        · exact absurd hi (by simp)
    · obtain ⟨h1, h2, h3⟩ := ht.edges_lt e he
      exact ⟨h1, by simp only; rw [hvv]; simp; omega, h3⟩
    · exact builderGraph_edges_congr rfl (fun e he => by
        simp only
        rw [hvv, List.getElem?_append_left (ht.edges_lt e he).2.1])

/-- `fresh`: a new node. -/
theorem fresh_spec (b : eval.query.graph.GraphBuilder) (hroom : b.nodes.val + 1 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.fresh b ⦃ r => r.1 = b.nodes ∧ r.2.nodes.val = b.nodes.val + 1 ∧
      r.2.keys = b.keys ∧ r.2.pats = b.pats ∧ r.2.pat_index = b.pat_index ∧ r.2.edges = b.edges ∧
      r.2.edge_index = b.edge_index ∧ r.2.ends = b.ends ⦄ := by
  unfold eval.query.graph.GraphBuilder.fresh
  obtain ⟨i, hi, hiv⟩ := usize_add_ok (x := b.nodes) (y := 1#usize) (by simpa using hroom)
  rw [hi, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := i) (y := 1#usize) (by rw [hiv]; simp)
  rw [hi1, bind_ok, spec_ok]
  refine ⟨usize_ext (by rw [hi1v, hiv]; simp), by rw [hiv]; simp, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `node` on a well formed table of keys: the node of the key, or a new node for it. -/
theorem node_raw_spec (b : eval.query.graph.GraphBuilder) (key : Usize × Usize × Usize)
    (hk : WfKeyTable b.keys) (hroom1 : b.nodes.val + 1 ≤ Usize.max)
    (hroom2 : b.keys.entries.val.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.node b key ⦃ r =>
      (∀ m, keyGet b.keys key.1.val key.2.1.val key.2.2.val = some m → r.1.val = m ∧ r.2 = b) ∧
      (keyGet b.keys key.1.val key.2.1.val key.2.2.val = none →
        r.1.val = b.nodes.val ∧ r.2.nodes.val = b.nodes.val + 1 ∧ r.2.pats = b.pats ∧
        r.2.pat_index = b.pat_index ∧ r.2.edges = b.edges ∧ r.2.edge_index = b.edge_index ∧
        r.2.ends = b.ends ∧ WfKeyTable r.2.keys ∧
        r.2.keys.entries.val.length = b.keys.entries.val.length + 1 ∧
        ∀ a c d, keyGet r.2.keys a c d = (keyGet b.keys a c d).or
          (if key.1.val = a ∧ key.2.1.val = c ∧ key.2.2.val = d then some b.nodes.val
            else none)) ⦄ := by
  unfold eval.query.graph.GraphBuilder.node
  obtain ⟨o, ho, hov⟩ := spec_imp_exists (get_spec b.keys key hk)
  rw [ho, bind_ok]
  cases o with
  | some n =>
    rw [spec_ok]
    refine ⟨fun m hm => ?_, fun hm => ?_⟩
    · rw [hm] at hov
      exact ⟨Option.some.inj hov, rfl⟩
    · rw [hm] at hov
      exact absurd hov (by simp)
  | none =>
    obtain ⟨⟨n, b1⟩, hfr, hn, hn1, hk1, hp1, hpi1, he1, hei1, hen1⟩ :=
      spec_imp_exists (fresh_spec b hroom1)
    simp only at hn hn1 hk1 hp1 hpi1 he1 hei1 hen1
    subst hn
    have hnone : keyGet b.keys key.1.val key.2.1.val key.2.2.val = none := by simpa using hov.symm
    obtain ⟨⟨added, kt⟩, hpr, hins, hw'⟩ := spec_imp_exists (insert_spec b1.keys key b.nodes
      (hk1 ▸ hk) (fun _ => by rw [hk1]; omega))
    show (do
      let r1 ← eval.query.graph.GraphBuilder.fresh b
      let r2 ← eval.table.KeyTable.insert r1.2.keys key r1.1
      ok (r1.1, { r1.2 with keys := r2.2 })) ⦃ _ ⦄
    rw [hfr, bind_ok]
    dsimp only
    rw [hpr, bind_ok, spec_ok]
    dsimp only
    have hget := keyGet_inserted hins
    rw [hk1] at hins hget
    refine ⟨fun m hm => absurd (hnone ▸ hm) (by simp), fun _ => ⟨rfl, hn1, hp1, hpi1, he1, hei1,
      hen1, hw', ?_, hget⟩⟩
    rcases hins with ⟨-, -, he⟩ | ⟨-, ⟨e, he, hek⟩, -⟩
    · rw [he]; simp
    · exact absurd hnone ((keyGet_none_iff _ _).not.mpr (fun h' => h' e he hek))

/-- `edge` on well formed tables: the edge is added, after the edges, when it is not there, and
whether it was not there. -/
theorem edge_raw_spec (ht : GraphTables b) {x y : Usize} (hx : x.val < b.nodes.val)
    (hy : y.val < b.nodes.val) (p : eval.query.graph.SegPat)
    (hrp : b.pats.val.length + 2 ≤ Usize.max) (hre : b.edges.val.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.edge b x p y ⦃ r =>
      r.2.nodes = b.nodes ∧ r.2.keys = b.keys ∧ r.2.ends = b.ends ∧
      (∀ (c : Nat) q, b.pats.val[c]? = some q → r.2.pats.val[c]? = some q) ∧
      r.2.pats.val.length ≤ b.pats.val.length + 1 ∧
      (∀ (c : Nat), b.pats.val[c]? = some p → r.2.pats = b.pats) ∧
      r.2.edges.val.length ≤ b.edges.val.length + 1 ∧ GraphTables r.2 ∧
      (∀ e, e ∈ (builderGraph r.2).edges ↔
        e ∈ (builderGraph b).edges ∨ e = (x.val, decodeSegPat p, y.val)) ∧
      (r.1 = true ↔ (x.val, decodeSegPat p, y.val) ∉ (builderGraph b).edges) ⦄ := by
  unfold eval.query.graph.GraphBuilder.edge
  rw [(massert_ok _).mpr (by scalar_tac), bind_ok, (massert_ok _).mpr (by scalar_tac), bind_ok]
  obtain ⟨⟨i, b1⟩, hpr, hn1, hk1, he1, hei1, hen1, hpi, hpk, hpl, hps, ht1, hg1⟩ :=
    spec_imp_exists (pat_spec ht p hrp)
  rw [hpr, bind_ok]
  simp only at hn1 hk1 he1 hei1 hen1 hpi hpk hpl hps ht1 hg1
  have hent := ht1.edge_entries
  rw [he1] at hent
  obtain ⟨⟨added, kt⟩, hqr, hins, hw'⟩ := spec_imp_exists (insert_spec b1.edge_index (x, i, y)
    (alloc.vec.Vec.len b1.edges) ht1.edge_index (fun _ => by omega))
  show (do
    let pr ← eval.table.KeyTable.insert b1.edge_index (x, i, y) (alloc.vec.Vec.len b1.edges)
    if pr.1 then
      let v ← alloc.vec.Vec.push b1.edges (x, i, y)
      ok (pr.1, { b1 with edges := v, edge_index := pr.2 })
    else ok (pr.1, { b1 with edge_index := pr.2 })) ⦃ _ ⦄
  rw [hqr, bind_ok]
  have hget := keyGet_inserted hins
  simp only at hget
  -- the edge of the graph that the new edge of the builder gives
  have hgraph : (x.val, decodeSegPat p, y.val) ∈ (builderGraph b).edges ↔
      ∃ e ∈ b1.edges.val, e.1.val = x.val ∧ e.2.1.val = i.val ∧ e.2.2.val = y.val := by
    rw [← hg1]
    constructor
    · exact ht1.edge_of_graph hpi
    · rintro ⟨e, he, h1, h2, h3⟩
      exact mem_builderGraph_edges.mpr ⟨e, he, p, by rw [h2]; exact hpi, h1.symm, rfl, h3.symm⟩
  rcases hins with ⟨rfl, hnew, hkt⟩ | ⟨rfl, ⟨e, he, hek⟩, hkt⟩
  · -- a new edge
    have hnot : (x.val, decodeSegPat p, y.val) ∉ (builderGraph b).edges := by
      rw [hgraph]
      rintro ⟨e, he, h1, h2, h3⟩
      obtain ⟨e', he', hk'⟩ := entry_of_keyGet ((ht1.edges_find _ _ _).mpr ⟨e, he, h1, h2, h3⟩)
      exact hnew e' he' (Prod.ext (usize_ext hk'.1) (Prod.ext (usize_ext hk'.2.1)
        (usize_ext hk'.2.2)))
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec b1.edges (x, i, y)
      (by rw [he1]; omega))
    show (do
      let v ← alloc.vec.Vec.push b1.edges (x, i, y)
      ok (true, { b1 with edges := v, edge_index := kt })) ⦃ _ ⦄
    rw [hv, bind_ok, spec_ok]
    have hil : i.val < b1.pats.val.length := (List.getElem?_eq_some_iff.mp hpi).1
    refine ⟨hn1, hk1, hen1, hpk, hpl, hps, by simp only; rw [hvv, he1]; simp,
      ⟨ht1.pat_index, ht1.pats_find, ht1.pats_index, hw', fun a i' c => ?_, fun e he => ?_⟩,
      fun e => ?_, ⟨fun _ => hnot, fun _ => rfl⟩⟩
    · simp only
      rw [hget, hvv]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · intro hne
        cases hold : keyGet b1.edge_index a i' c with
        | some m =>
          obtain ⟨e, he, h1⟩ := (ht1.edges_find a i' c).mp (by rw [hold]; simp)
          exact ⟨e, Or.inl he, h1⟩
        | none =>
          rw [hold] at hne
          simp only [Option.none_or] at hne
          split at hne
          · rename_i hc
            exact ⟨(x, i, y), Or.inr rfl, hc⟩
          · exact absurd rfl hne
      · rintro ⟨e, he | rfl, h1⟩
        · have := (ht1.edges_find a i' c).mpr ⟨e, he, h1⟩
          cases hold : keyGet b1.edge_index a i' c with
          | some m => simp
          | none => exact absurd hold this
        · cases keyGet b1.edge_index a i' c <;> simp [h1]
    · simp only at he
      rw [hvv] at he
      rcases List.mem_append.mp he with he | he
      · exact ht1.edges_lt e he
      · simp only [List.mem_singleton] at he
        subst he
        dsimp only
        rw [hn1]
        exact ⟨hx, hil, hy⟩
    · show e ∈ (List.filterMap _ v.val) ↔ _
      rw [← hg1]
      show e ∈ (List.filterMap _ v.val) ↔ e ∈ (List.filterMap _ b1.edges.val) ∨ _
      rw [hvv, List.filterMap_append]
      simp only [List.filterMap_cons, List.filterMap_nil, hpi, Option.map_some,
        List.mem_append, List.mem_singleton]
  · -- the edge is there
    have hthere : (x.val, decodeSegPat p, y.val) ∈ (builderGraph b).edges := by
      rw [hgraph]
      have := keyGet_entry he
      rw [hek] at this
      exact (ht1.edges_find _ _ _).mp this
    show (ok (false, { b1 with edge_index := kt }) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    subst hkt
    refine ⟨hn1, hk1, hen1, hpk, hpl, hps, by simp only; rw [he1]; omega, ht1, fun e' => ?_,
      ⟨fun h' => absurd h' (by simp), fun h' => absurd hthere h'⟩⟩
    show e' ∈ (builderGraph b1).edges ↔ _
    rw [hg1]
    constructor
    · exact Or.inl
    · rintro (h' | rfl)
      · exact h'
      · exact hthere

/-! ## The operations of a builder -/

theorem tables_of {b' : eval.query.graph.GraphBuilder} (ht : GraphTables b)
    (hn : b.nodes.val ≤ b'.nodes.val) (hp : b'.pats = b.pats) (hpi : b'.pat_index = b.pat_index)
    (he : b'.edges = b.edges) (hei : b'.edge_index = b.edge_index) : GraphTables b' := by
  refine ⟨hpi ▸ ht.pat_index, ?_, ?_, hei ▸ ht.edge_index, ?_, ?_⟩
  · rw [hp, hpi]; exact ht.pats_find
  · rw [hp, hpi]; exact ht.pats_index
  · rw [he, hei]; exact ht.edges_find
  · rw [he, hp]
    intro e he'
    have := ht.edges_lt e he'
    exact ⟨by omega, this.2.1, by omega⟩

/-- **Adding a key of a kind other than `NODE_SUFFIX`**, bound to a node not of a suffix. -/
theorem rep_add_key {b' : eval.query.graph.GraphBuilder} (h : BuilderRep b A)
    (hn : b.nodes.val ≤ b'.nodes.val) (hp : b'.pats = b.pats) (hpi : b'.pat_index = b.pat_index)
    (he : b'.edges = b.edges) (hei : b'.edge_index = b.edge_index) (hen : b'.ends = b.ends)
    (hkw : WfKeyTable b'.keys) {k1 k2 k3 n : Nat} (hk1 : k1 ≠ 0) (hnl : n < b'.nodes.val)
    (hns : ¬ IsSuffix b n)
    (hkey : ∀ a c d, keyGet b'.keys a c d =
      (keyGet b.keys a c d).or (if k1 = a ∧ k2 = c ∧ k3 = d then some n else none)) :
    BuilderRep b' A := by
  have hk0 : ∀ a c, keyGet b'.keys 0 a c = keyGet b.keys 0 a c := by
    intro a c
    rw [hkey]
    have : ¬ (k1 = 0 ∧ k2 = a ∧ k3 = c) := fun h' => hk1 h'.1
    simp [this]
  have hS : IsSuffix b' = IsSuffix b := by
    funext x
    unfold IsSuffix
    simp only [hk0]
  have hg : builderGraph b' = { builderGraph b with nodes := b'.nodes.val } := by
    simp only [builderGraph, he, hp, hen]
  have hge : (builderGraph b').edges = (builderGraph b).edges := by rw [hg]
  have hkey' : ∀ a c d m, keyGet b'.keys a c d = some m →
      keyGet b.keys a c d = some m ∨ (k1 = a ∧ m = n) := by
    intro a c d m hm
    rw [hkey] at hm
    cases hold : keyGet b.keys a c d with
    | some m' => rw [hold] at hm; exact Or.inl hm
    | none =>
      rw [hold] at hm
      simp only [Option.none_or] at hm
      split at hm
      · rename_i hc; exact Or.inr ⟨hc.1, (Option.some.inj hm).symm⟩
      · exact absurd hm (by simp)
  have ht := tables_of (builderRep_tables h) hn hp hpi he hei
  refine ⟨⟨by have := h.start.1; omega, by rw [hS]; exact h.start.2⟩, hkw,
    fun a c d m hm => ?_, fun a c d m hm ha => ?_, fun a c m hm => ?_, ht.pat_index,
    ht.pats_find, ht.pats_index, ht.edge_index, ht.edges_find, ht.edges_lt, hen ▸ h.ends,
    fun m hm => ?_, fun r hr => ?_, fun x hx ps z => ?_⟩
  · rcases hkey' a c d m hm with h1 | ⟨-, rfl⟩
    · have := h.keys_lt _ _ _ _ h1; omega
    · exact hnl
  · rw [hS]
    rcases hkey' a c d m hm with h1 | ⟨-, rfl⟩
    · exact h.keys_apart _ _ _ _ h1 ha
    · exact hns
  · rw [hk0] at hm
    obtain ⟨hlt, hne, p, hpc, hout⟩ := h.suffix a c m hm
    exact ⟨hlt, hne, p, by rw [hp]; exact hpc, by rw [hge]; exact hout⟩
  · have := h.ends_lt m hm; omega
  · rw [hS]
    obtain ⟨h1, h2, h3, h4⟩ := h.runs_lt r hr
    exact ⟨by omega, by omega, h3, h4⟩
  · rw [hS] at hx ⊢
    exact (run_congr (fun e => by rw [hge])).trans (h.runs x hx ps z)

/-- `GraphBuilder::new`: the start only, nothing given. -/
theorem graphBuilder_new_spec : eval.query.graph.GraphBuilder.new ⦃ b =>
    BuilderRep b ⟨[], []⟩ ∧ b.nodes.val = 1 ∧ (∀ a c d, keyGet b.keys a c d = none) ∧
      b.keys.entries.val.length = 0 ∧ b.pats.val.length = 0 ∧ b.edges.val.length = 0 ⦄ := by
  unfold eval.query.graph.GraphBuilder.new
  obtain ⟨kt, hkt, hkte, hktw⟩ := spec_imp_exists new_spec
  rw [hkt, bind_ok]
  obtain ⟨is, his, hisr⟩ := spec_imp_exists idSet_new_spec
  rw [his, bind_ok, spec_ok]
  have hnone : ∀ a c d, keyGet kt a c d = none := by
    intro a c d
    simp [keyGet_eq, hkte]
  have hnS : ∀ (b0 : eval.query.graph.GraphBuilder), b0.keys = kt → ∀ x, ¬ IsSuffix b0 x := by
    rintro b0 hb0 x ⟨a, c, h⟩
    rw [hb0, hnone] at h
    exact absurd h (by simp)
  refine ⟨⟨⟨by simp, hnS _ rfl 0⟩, hktw, fun a c d n h => ?_, fun a c d n h => ?_,
    fun a c n h => ?_, hktw, fun i p h => ?_, fun a c d i h => ?_, hktw, fun a i c => ?_,
    fun e he => ?_, hisr, fun n h => ?_, fun r h => ?_, fun x _ ps z => ?_⟩,
    by simp, hnone, by simp [hkte], by simp, by simp⟩
  all_goals try first
    | (simp only [hnone] at h; exact absurd h (by simp))
    | (simp at he)
  · simp only [hnone]
    simp
  · simp only [Run, builderGraph, List.not_mem_nil, iff_false]
    rintro ⟨p, y, ps', he, -⟩
    simp at he

/-- `GraphBuilder::node_count`: the number of nodes. -/
theorem node_count_spec (b : eval.query.graph.GraphBuilder) :
    eval.query.graph.GraphBuilder.node_count b ⦃ n => n = b.nodes ⦄ := by
  unfold eval.query.graph.GraphBuilder.node_count
  rw [spec_ok]

/-- `GraphBuilder::find`: the node of a key, if it has one. -/
theorem find_spec (h : BuilderRep b A) (key : Usize × Usize × Usize) :
    eval.query.graph.GraphBuilder.find b key ⦃ r =>
      r.map (·.val) = keyGet b.keys key.1.val key.2.1.val key.2.2.val ⦄ := by
  unfold eval.query.graph.GraphBuilder.find
  exact get_spec b.keys key h.keys

/-- `GraphBuilder::node` of a key of a kind other than `NODE_SUFFIX`: the node of the key, made when
it has none; not of a suffix. Nothing is given. -/
theorem node_spec (h : BuilderRep b A) (key : Usize × Usize × Usize) (hk : key.1.val ≠ 0)
    (hroom1 : b.nodes.val + 1 ≤ Usize.max) (hroom2 : b.keys.entries.val.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.node b key ⦃ r =>
      BuilderRep r.2 A ∧ r.1.val < r.2.nodes.val ∧ ¬ IsSuffix r.2 r.1.val ∧
      keyGet r.2.keys key.1.val key.2.1.val key.2.2.val = some r.1.val ∧
      (∀ a c d, ¬ (key.1.val = a ∧ key.2.1.val = c ∧ key.2.2.val = d) →
        keyGet r.2.keys a c d = keyGet b.keys a c d) ∧
      (∀ y, y < b.nodes.val → (IsSuffix r.2 y ↔ IsSuffix b y)) ∧
      b.nodes.val ≤ r.2.nodes.val ∧ r.2.nodes.val ≤ b.nodes.val + 1 ∧
      r.2.keys.entries.val.length ≤ b.keys.entries.val.length + 1 ∧
      r.2.pats = b.pats ∧ r.2.edges = b.edges ∧ r.2.ends = b.ends ⦄ := by
  refine spec_mono (node_raw_spec b key h.keys hroom1 hroom2) ?_
  rintro ⟨n, b'⟩ ⟨hsome, hnone⟩
  cases hold : keyGet b.keys key.1.val key.2.1.val key.2.2.val with
  | some m =>
    obtain ⟨hnm, rfl⟩ := hsome m hold
    simp only at hnm
    subst hnm
    exact ⟨h, h.keys_lt _ _ _ _ hold, h.keys_apart _ _ _ _ hold hk, hold, fun _ _ _ _ => rfl,
      fun _ _ => Iff.rfl, le_refl _, by omega, by omega, rfl, rfl, rfl⟩
  | none =>
    obtain ⟨hn, hn1, hp1, hpi1, he1, hei1, hen1, hw, hlen, hkey⟩ := hnone hold
    simp only at hn hn1 hp1 hpi1 he1 hei1 hen1 hw hlen hkey ⊢
    have hnS : ¬ IsSuffix b n.val := by
      rintro ⟨a, c, h'⟩
      have := h.keys_lt _ _ _ _ h'
      omega
    have hrep := rep_add_key h (by omega) hp1 hpi1 he1 hei1 hen1 hw hk (by omega) hnS
      (fun a c d => by rw [hkey, hn])
    have hk0 : ∀ a c, keyGet b'.keys 0 a c = keyGet b.keys 0 a c := by
      intro a c
      rw [hkey]
      have : ¬ (key.1.val = 0 ∧ key.2.1.val = a ∧ key.2.2.val = c) := fun h' => hk h'.1
      simp [this]
    have hS : ∀ y, IsSuffix b' y ↔ IsSuffix b y := by
      intro y; unfold IsSuffix; simp only [hk0]
    refine ⟨hrep, by omega, by rw [hS]; exact hnS, by rw [hkey, hold, hn]; simp,
      fun a c d hne => by rw [hkey]; simp [hne], fun y _ => hS y, by omega, by omega,
      by omega, hp1, he1, hen1⟩

/-- `GraphBuilder::bind`: give a key of a kind other than `NODE_SUFFIX` a node not of a suffix, when
it has none; whether it had none. Nothing is given. -/
theorem bind_spec (h : BuilderRep b A) (key : Usize × Usize × Usize) (hk : key.1.val ≠ 0)
    {node : Usize} (hn : node.val < b.nodes.val) (hs : ¬ IsSuffix b node.val)
    (hroom : b.keys.entries.val.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.bind b key node ⦃ r =>
      BuilderRep r.2 A ∧
      (r.1 = true ↔ keyGet b.keys key.1.val key.2.1.val key.2.2.val = none) ∧
      (∀ a c d, keyGet r.2.keys a c d = (keyGet b.keys a c d).or
        (if key.1.val = a ∧ key.2.1.val = c ∧ key.2.2.val = d then some node.val else none)) ∧
      (∀ y, IsSuffix r.2 y ↔ IsSuffix b y) ∧
      r.2.nodes = b.nodes ∧ r.2.keys.entries.val.length ≤ b.keys.entries.val.length + 1 ∧
      r.2.pats = b.pats ∧ r.2.edges = b.edges ∧ r.2.ends = b.ends ⦄ := by
  unfold eval.query.graph.GraphBuilder.bind
  rw [(massert_ok _).mpr (by scalar_tac), bind_ok]
  obtain ⟨⟨added, kt⟩, hpr, hins, hw'⟩ := spec_imp_exists (insert_spec b.keys key node h.keys
    (fun _ => by omega))
  simp only [hpr, bind_ok]
  show (ok (added, { b with keys := kt }) : Result _) ⦃ _ ⦄
  rw [spec_ok]
  dsimp only
  have hget := keyGet_inserted hins
  simp only at hget
  have hk0 : ∀ a c, keyGet kt 0 a c = keyGet b.keys 0 a c := by
    intro a c
    rw [hget]
    have : ¬ (key.1.val = 0 ∧ key.2.1.val = a ∧ key.2.2.val = c) := fun h' => hk h'.1
    simp [this]
  have hS : ∀ y, IsSuffix { b with keys := kt } y ↔ IsSuffix b y := by
    intro y; unfold IsSuffix; simp only [hk0]
  have hlen : kt.entries.val.length ≤ b.keys.entries.val.length + 1 := by
    rcases hins with ⟨-, -, he⟩ | ⟨-, -, he⟩
    · rw [he]; simp
    · rw [he]; omega
  refine ⟨rep_add_key h (le_refl _) rfl rfl rfl rfl rfl hw' hk hn hs hget, ?_, hget, hS, rfl,
    hlen, rfl, rfl, rfl⟩
  rw [keyGet_none_iff]
  rcases hins with ⟨rfl, hnew, -⟩ | ⟨rfl, ⟨e, he, hek⟩, -⟩
  · simp only [true_iff]; exact hnew
  · simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
    exact ⟨e, he, hek⟩

/-- `GraphBuilder::end`: a node not of a suffix becomes an end; whether it was none. -/
theorem end_spec (h : BuilderRep b A) {n : Usize} (hn : n.val < b.nodes.val)
    (hs : ¬ IsSuffix b n.val) (hroom : A.ends.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.end b n ⦃ r =>
      r.1 = decide (n.val ∉ A.ends) ∧
      BuilderRep r.2 ⟨A.runs, if n.val ∈ A.ends then A.ends else A.ends ++ [n.val]⟩ ∧
      r.2.nodes = b.nodes ∧ r.2.keys = b.keys ∧ r.2.pats = b.pats ∧ r.2.edges = b.edges ⦄ := by
  unfold eval.query.graph.GraphBuilder.end
  rw [(massert_ok _).mpr (by scalar_tac), bind_ok]
  obtain ⟨⟨added, is⟩, hpr, hb, his⟩ := spec_imp_exists (idSet_insert_spec h.ends n hroom)
  simp only [hpr, bind_ok]
  show (ok (added, { b with ends := is }) : Result _) ⦃ _ ⦄
  rw [spec_ok]
  dsimp only
  simp only at hb his
  have hS : IsSuffix { b with ends := is } = IsSuffix b := rfl
  have hge : (builderGraph { b with ends := is }).edges = (builderGraph b).edges := rfl
  refine ⟨hb, ⟨h.start, h.keys, h.keys_lt, h.keys_apart, fun a c m hm => ?_, h.pat_index,
    h.pats_find, h.pats_index, h.edge_index, h.edges_find, h.edges_lt, his, fun m hm => ?_,
    h.runs_lt, fun x hx ps z => (run_congr (fun e => by rw [hge])).trans (h.runs x hx ps z)⟩,
    rfl, rfl, rfl, rfl⟩
  · obtain ⟨hlt, hne, p, hpc, hout⟩ := h.suffix a c m hm
    refine ⟨hlt, ?_, p, hpc, hout⟩
    split
    · exact hne
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hne, fun hmn => hs (hmn ▸ ⟨a, c, hm⟩)⟩
  · split at hm
    · exact h.ends_lt m hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact h.ends_lt m hm
      · simp only [List.mem_singleton] at hm; rw [hm]; exact hn

/-- `GraphBuilder::end_node`: the node of the key `(NODE_END, 0, 0)`, made when it has none, and an
end; not of a suffix. -/
theorem end_node_spec (h : BuilderRep b A) (hroom1 : b.nodes.val + 1 ≤ Usize.max)
    (hroom2 : b.keys.entries.val.length + 2 ≤ Usize.max) (hroom3 : A.ends.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.end_node b ⦃ r =>
      BuilderRep r.2 ⟨A.runs, if r.1.val ∈ A.ends then A.ends else A.ends ++ [r.1.val]⟩ ∧
      r.1.val < r.2.nodes.val ∧ ¬ IsSuffix r.2 r.1.val ∧ keyGet r.2.keys 1 0 0 = some r.1.val ∧
      (∀ a c d, ¬ (1 = a ∧ 0 = c ∧ 0 = d) → keyGet r.2.keys a c d = keyGet b.keys a c d) ∧
      (∀ y, y < b.nodes.val → (IsSuffix r.2 y ↔ IsSuffix b y)) ∧
      b.nodes.val ≤ r.2.nodes.val ∧ r.2.nodes.val ≤ b.nodes.val + 1 ∧
      r.2.keys.entries.val.length ≤ b.keys.entries.val.length + 1 ∧
      r.2.pats = b.pats ∧ r.2.edges = b.edges ⦄ := by
  unfold eval.query.graph.GraphBuilder.end_node
  have hE : eval.query.graph.NODE_END = 1#usize := by unfold eval.query.graph.NODE_END; rfl
  rw [hE]
  obtain ⟨⟨n, b1⟩, hpr, hrep, hlt, hns, hkn, hko, hS, hn1, hn2, hkl, hp, he, hen⟩ :=
    spec_imp_exists (node_spec h (1#usize, 0#usize, 0#usize) (by simp) hroom1 hroom2)
  simp only at hrep hlt hns hkn hko hS hn1 hn2 hkl hp he hen
  obtain ⟨⟨added, b2⟩, hqr, hb, hrep2, hn3, hk3, hp3, he3⟩ :=
    spec_imp_exists (end_spec hrep hlt hns hroom3)
  show (do
    let r1 ← eval.query.graph.GraphBuilder.node b (1#usize, 0#usize, 0#usize)
    let r2 ← eval.query.graph.GraphBuilder.end r1.2 r1.1
    ok (r1.1, r2.2)) ⦃ _ ⦄
  rw [hpr, bind_ok]
  dsimp only
  rw [hqr, bind_ok, spec_ok]
  simp only at hb hrep2 hn3 hk3 hp3 he3 ⊢
  have hS2 : IsSuffix b2 = IsSuffix b1 := by unfold IsSuffix; rw [hk3]
  refine ⟨hrep2, by rw [hn3]; exact hlt, by rw [hS2]; exact hns, by rw [hk3]; simpa using hkn,
    fun a c d hne => by rw [hk3]; exact hko a c d (by simpa using hne), fun y hy => by
      rw [hS2]; exact hS y hy, by rw [hn3]; exact hn1, by rw [hn3]; exact hn2, by rw [hk3]; exact hkl,
    by rw [hp3, hp], by rw [he3, he]⟩

end Builder

end Lemma.Link.QueryGraph

namespace Lemma.Link.QueryGraphKnown

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryGraph

theorem pat_hit {b : eval.query.graph.GraphBuilder} (tables : GraphTables b)
    {i : Nat} {p : eval.query.graph.SegPat} (atI : b.pats.val[i]? = some p) :
    ∃ j : Usize, eval.query.graph.GraphBuilder.pat b p = ok (j, b) ∧ j.val = i := by
  obtain ⟨o, lookup, val⟩ := spec_imp_exists (get_spec b.pat_index (patKeyU p) tables.pat_index)
  rw [patKeyU_keyGet, tables.pats_find _ _ atI] at val
  cases o with
  | none => cases val
  | some j =>
    exact ⟨j, by simp [eval.query.graph.GraphBuilder.pat, pat_key_eq, lookup], Option.some.inj val⟩

theorem edge_hit {b : eval.query.graph.GraphBuilder} (tables : GraphTables b)
    (x y : Usize) (p : eval.query.graph.SegPat)
    (edge : (x.val, decodeSegPat p, y.val) ∈ (builderGraph b).edges) :
    eval.query.graph.GraphBuilder.edge b x p y = ok (false, b) := by
  obtain ⟨e, he, q, hq, ex, ep, ey⟩ := mem_builderGraph_edges.mp edge
  obtain rfl := decodeSegPat_inj ep
  obtain ⟨i, pat, pos⟩ := pat_hit tables hq
  have found : keyGet b.edge_index x.val i.val y.val ≠ none :=
    (tables.edges_find ..).mpr ⟨e, he, ex.symm, pos.symm, ey.symm⟩
  have present : ¬ ∀ e ∈ b.edge_index.entries.val, e.key ≠ (x, i, y) :=
    fun absent => found ((keyGet_none_iff ..).mpr absent)
  obtain ⟨⟨added, kt⟩, insert, casesI, -⟩ := spec_imp_exists
    (insert_spec b.edge_index (x,i,y) (alloc.vec.Vec.len b.edges) tables.edge_index
      (fun absent => (present absent).elim))
  rcases casesI with ⟨-, absent, -⟩ | ⟨rfl, -, rfl⟩
  · exact (present absent).elim
  · obtain ⟨ltx, -, lty⟩ := tables.edges_lt e he
    rw [← ex] at ltx
    rw [← ey] at lty
    simp [eval.query.graph.GraphBuilder.edge, show ¬ x >= b.nodes by scalar_tac,
      show ¬ y >= b.nodes by scalar_tac, pat, insert]

end Lemma.Link.QueryGraphKnown

namespace Lemma.Link.QueryTop

open Lemma.Link Lemma.Ir Lemma.Link.QueryGraph

/-- Two builder suffix nodes are equal exactly when their remaining patterns and destination
are equal. In particular the source of the original chain has no effect on a suffix. -/
theorem interned_suffix_eq {b : eval.query.graph.GraphBuilder} {A : Built} (rep : BuilderRep b A)
    {x y u v : Nat} {ps qs : List SegPat}
    (left : SuffixPath (builderGraph b) (IsSuffix b) x ps u)
    (right : SuffixPath (builderGraph b) (IsSuffix b) y qs v) :
    x = y ↔ ps = qs ∧ u = v := by
  constructor
  · rintro rfl
    exact suffixPath_unique (builderRep_suffixOK rep) left right
  · rintro ⟨rfl, rfl⟩
    induction left generalizing y with
    | stop => cases right; rfl
    | @step x next u p ps sx ex tail ih =>
      cases right with
      | @step y next' _ _ _ sy ey tail' =>
        cases ih tail'
        obtain ⟨a, i, hit⟩ := sx
        obtain ⟨a', j, hit'⟩ := sy
        obtain ⟨-, -, q, iq, out⟩ := rep.suffix _ _ _ hit
        obtain ⟨-, -, q', jq, out'⟩ := rep.suffix _ _ _ hit'
        obtain ⟨lab, rfl⟩ := (out _ _).mp ex
        obtain ⟨lab', rfl⟩ := (out' _ _).mp ey
        cases decodeSegPat_inj (lab.symm.trans lab')
        cases (builderRep_tables rep).pat_pos iq jq
        exact Option.some.inj (hit.symm.trans hit')

end Lemma.Link.QueryTop

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable

section Builder

variable {b : eval.query.graph.GraphBuilder} {A : Built}

/-! ## Chains -/

open Classical

/-- Each nonempty tail has one suffix node at this destination. -/
noncomputable def suffixSlots (z : Nat) : List SegPat → Finset (List SegPat × Nat)
  | [] => ∅
  | p :: ps => insert (p :: ps, z) (suffixSlots z ps)

open Classical in
/-- The suffix nodes needed by the completed runs. Their first edge starts at the source. -/
noncomputable def runSlots : List (Nat × List SegPat × Nat) → Finset (List SegPat × Nat)
  | [] => ∅
  | r :: rs => suffixSlots r.2.2 r.2.1.tail ∪ runSlots rs

theorem suffixSlots_card_le (ps : List SegPat) (z : Nat) : (suffixSlots z ps).card ≤ ps.length := by
  induction ps with
  | nil => simp [suffixSlots]
  | cons p ps ih => exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ih)

theorem suffixSlots_path {g : KeyGraph} {S : Nat → Prop} {x z : Nat} {ps : List SegPat}
    (path : SuffixPath g S x ps z) {q : List SegPat × Nat} (mem : q ∈ suffixSlots z ps) :
    ∃ n, SuffixPath g S n q.1 q.2 := by
  induction path with
  | stop => simp [suffixSlots] at mem
  | step sx edge tail ih =>
    rcases Finset.mem_insert.mp mem with rfl | m
    · exact ⟨_, .step sx edge tail⟩
    · exact ih m

theorem mem_runSlots {q : List SegPat × Nat} {rs : List (Nat × List SegPat × Nat)} :
    q ∈ runSlots rs ↔ ∃ r ∈ rs, q ∈ suffixSlots r.2.2 r.2.1.tail := by
  induction rs with
  | nil => simp [runSlots]
  | cons r rs ih => simp [runSlots, ih]

theorem runSlots_path (rep : BuilderRep b A) {q : List SegPat × Nat} (mem : q ∈ runSlots A.runs) :
    ∃ n, SuffixPath (builderGraph b) (IsSuffix b) n q.1 q.2 := by
  obtain ⟨⟨fr, ps, dst⟩, used, hm⟩ := mem_runSlots.mp mem
  obtain ⟨p, y, qs, -, path, rfl⟩ := (rep.runs _ (rep.runs_lt _ used).2.2.1 _ _).mpr used
  exact suffixSlots_path path hm

open Classical in
/-- Suffixes of this partial chain that had no completed run paying for them at entry. -/
noncomputable def newSuffixCount (A : Built) (dst : Nat) (ps : List SegPat) : Nat :=
  (suffixSlots dst ps \ runSlots A.runs).card

theorem newSuffixCount_le (A : Built) (dst : Nat) (ps : List SegPat) :
    newSuffixCount A dst ps ≤ ps.length :=
  (Finset.card_le_card Finset.sdiff_subset).trans (suffixSlots_card_le ..)

theorem newSuffixCount_step (A : Built) (dst : Nat) (p : SegPat) (ps : List SegPat) :
    newSuffixCount A dst ps ≤ newSuffixCount A dst (p :: ps) := by
  classical
  exact Finset.card_le_card (Finset.sdiff_subset_sdiff_left _ (Finset.subset_insert ..))

theorem newSuffixCount_fresh (rep : BuilderRep b A) {p : eval.query.graph.SegPat}
    {cur dst k : Nat} {ps : List SegPat} (pos : b.pats.val[k]? = some p)
    (tail : SuffixPath (builderGraph b) (IsSuffix b) cur ps dst)
    (absent : keyGet b.keys 0 cur k = none) :
    newSuffixCount A dst ps + 1 = newSuffixCount A dst (decodeSegPat p :: ps) := by
  classical
  let slot := (decodeSegPat p :: ps, dst)
  have impossible (path : ∃ n, SuffixPath (builderGraph b) (IsSuffix b) n slot.1 slot.2) : False := by
    obtain ⟨n, hp⟩ := path
    change SuffixPath _ _ n (decodeSegPat p :: ps) dst at hp
    cases hp with
    | step sn edge rest =>
      obtain ⟨a, ix, hit⟩ := sn
      obtain ⟨-, -, q, iq, out⟩ := rep.suffix _ _ _ hit
      obtain ⟨lab, next⟩ := (out _ _).mp edge
      cases decodeSegPat_inj lab
      cases (builderRep_tables rep).pat_pos pos iq
      have same := (QueryTop.interned_suffix_eq rep rest tail).mpr ⟨rfl, rfl⟩
      simp_all
  have fresh : slot ∉ runSlots A.runs := fun hm => impossible (runSlots_path rep hm)
  have shorter : slot ∉ suffixSlots dst ps := fun hm => impossible (suffixSlots_path tail hm)
  unfold newSuffixCount
  change _ = (insert slot (suffixSlots dst ps) \ runSlots A.runs).card
  rw [Finset.insert_sdiff_of_notMem _ fresh, Finset.card_insert_of_notMem]
  exact fun h => shorter (Finset.mem_sdiff.mp h).1

theorem suffixSlots_drop_mono (ps : List SegPat) (z i : Nat) :
    suffixSlots z (ps.drop (i+1)) ⊆ suffixSlots z (ps.drop i) := by
  by_cases hi : i < ps.length
  · rw [List.drop_eq_getElem_cons hi]
    exact Finset.subset_insert ..
  · simp [List.drop_eq_nil_of_le (by omega : ps.length ≤ i),
      List.drop_eq_nil_of_le (by omega : ps.length ≤ i + 1)]

theorem newSuffixCount_drop_le (A : Built) (z : Nat) (ps : List SegPat) (i : Nat) :
    newSuffixCount A z (ps.drop (i+1)) ≤ newSuffixCount A z ps.tail := by
  induction i with
  | zero => cases ps <;> rfl
  | succ i ih =>
    exact (Finset.card_le_card (Finset.sdiff_subset_sdiff_left _ (suffixSlots_drop_mono ps z (i+1)))).trans ih

/-- Unpaid nodes after the reverse loop has consumed positions strictly above `i`. -/
noncomputable def suffixGrowth (A : Built) (κ : Key) (dst i : Nat) : Nat :=
  newSuffixCount A dst ((κ.drop (i+1)).map SegPat.ofSegment)

theorem suffixGrowth_le (A : Built) (κ : Key) (dst i : Nat) :
    suffixGrowth A κ dst i ≤ suffixGrowth A κ dst 0 := by
  simpa [suffixGrowth, List.drop_one] using newSuffixCount_drop_le A dst (κ.map SegPat.ofSegment) i

theorem suffixGrowth_length (A : Built) (κ : Key) (dst : Nat) :
    suffixGrowth A κ dst 0 ≤ κ.length - 1 := by
  simpa [suffixGrowth] using newSuffixCount_le A dst ((κ.drop 1).map SegPat.ofSegment)

/-- What the loop of `chain_to` keeps, after the parts from `i + 1` on: the builder stands for what
the first stands for, `cur` has the suffix path of those parts to `dst`, the old nodes and the keys of
other kinds are kept, the ends are kept, and each vector grows by at most one per new suffix. -/
structure ChainInv (b : eval.query.graph.GraphBuilder) (A : Built) (κ : Key) (dst : Nat)
    (bb : eval.query.graph.GraphBuilder) (cur : Nat) (i : Nat) : Prop where
  rep : BuilderRep bb A
  lt : i < κ.length
  at_lt : cur < bb.nodes.val
  path : SuffixPath (builderGraph bb) (IsSuffix bb) cur ((κ.drop (i + 1)).map SegPat.ofSegment) dst
  old : ∀ y, y < b.nodes.val → (IsSuffix bb y ↔ IsSuffix b y)
  keys : ∀ a c d, a ≠ 0 → keyGet bb.keys a c d = keyGet b.keys a c d
  ends : bb.ends = b.ends
  nodes : b.nodes.val ≤ bb.nodes.val ∧ bb.nodes.val ≤ b.nodes.val + suffixGrowth A κ dst i
  entries : bb.keys.entries.val.length ≤ b.keys.entries.val.length + suffixGrowth A κ dst i
  pats : bb.pats.val.length ≤ b.pats.val.length + suffixGrowth A κ dst i
  edges : bb.edges.val.length ≤ b.edges.val.length + suffixGrowth A κ dst i

theorem drop_cons_map {κ : Key} {i : Nat} (hi : i < κ.length) :
    (κ.drop i).map SegPat.ofSegment = SegPat.ofSegment κ[i] :: (κ.drop (i + 1)).map SegPat.ofSegment := by
  rw [List.drop_eq_getElem_cons hi, List.map_cons]

/-- The loop of `chain_to`: from the last part down to the second, the node before each part is the
node of the key (the node after it, the part), with the edge of the part. -/
theorem chain_to_loop_spec (segs : Slice eval.heap.Seg) {κ : Key}
    (hκ : List.Forall₂ SegRep segs.val κ) {dst : Nat}
    (hroom : b.nodes.val + suffixGrowth A κ dst 0 + 1 ≤ Usize.max ∧
      b.keys.entries.val.length + suffixGrowth A κ dst 0 + 3 ≤ Usize.max ∧
      b.pats.val.length + suffixGrowth A κ dst 0 + 3 ≤ Usize.max ∧ b.edges.val.length + suffixGrowth A κ dst 0 + 3 ≤ Usize.max)
    (bb : eval.query.graph.GraphBuilder) (cur i : Usize) (hinv : ChainInv b A κ dst bb cur.val i.val) :
    eval.query.graph.GraphBuilder.chain_to_loop bb segs cur i ⦃ r =>
      ChainInv b A κ dst r.1 r.2.val 0 ⦄ := by
  have hlen : segs.val.length = κ.length := hκ.length_eq
  unfold eval.query.graph.GraphBuilder.chain_to_loop
  apply loop.spec_decr_nat (measure := fun q : eval.query.graph.GraphBuilder × Usize × Usize =>
      q.2.2.val)
    (inv := fun q => ChainInv b A κ dst q.1 q.2.1.val q.2.2.val)
  · rintro ⟨bb, cur, i⟩ hI
    dsimp only at hI ⊢
    unfold eval.query.graph.GraphBuilder.chain_to_loop.body
    by_cases hi0 : i > 0#usize
    · simp only [hi0, ↓reduceIte]
      have hi0' : 0 < i.val := by scalar_tac
      have hil : i.val < κ.length := hI.lt
      obtain ⟨s, hs⟩ : ∃ s, segs.val[i.val]? = some s :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [slice_index_ok hs, bind_ok]
      have hsr : SegRep s κ[i.val] := by
        obtain ⟨-, hsr⟩ := List.forall₂_iff_get.mp hκ
        have := hsr i.val (by omega) hil
        simp only [List.get_eq_getElem] at this
        rw [List.getElem?_eq_getElem (by omega)] at hs
        rw [← Option.some.inj hs]
        exact this
      obtain ⟨p, hp, hpv⟩ := spec_imp_exists (of_segment_spec hsr)
      rw [hp, bind_ok]
      have hrep := hI.rep
      obtain ⟨hn1, hn2⟩ := hI.nodes
      have credit := suffixGrowth_le A κ dst i.val
      have he' := hI.edges
      have hpl' := hI.pats
      have hkl' := hI.entries
      obtain ⟨⟨k, b1⟩, hpr, hpn, hpk, hpe, hpei, hpen, hpi, hpkeep, hpl, hps, hpt, hpg⟩ :=
        spec_imp_exists (pat_spec (builderRep_tables hrep) p (by omega))
      show (do
        let r1 ← eval.query.graph.GraphBuilder.pat bb p
        let r2 ← eval.query.graph.GraphBuilder.node r1.2 (eval.query.graph.NODE_SUFFIX, cur, r1.1)
        let r3 ← eval.query.graph.GraphBuilder.edge r2.2 r2.1 p cur
        let i1 ← i - 1#usize
        ok (cont (r3.2, r2.1, i1))) ⦃ _ ⦄
      rw [hpr, bind_ok]
      dsimp only
      simp only at hpn hpk hpe hpei hpen hpi hpkeep hpl hps hpt hpg
      have hrep1 : BuilderRep b1 A := rep_of_same hrep hpt (by rw [hpn]) hpk hpen hpkeep
        (fun e => by rw [hpg])
      have hS1 : IsSuffix b1 = IsSuffix bb := by unfold IsSuffix; rw [hpk]
      have hN : eval.query.graph.NODE_SUFFIX = 0#usize := by
        unfold eval.query.graph.NODE_SUFFIX; rfl
      rw [hN]
      have hpath1 : SuffixPath (builderGraph b1) (IsSuffix b1) cur.val
          ((κ.drop (i.val + 1)).map SegPat.ofSegment) dst := by
        rw [hS1]
        exact suffixPath_transfer (P := fun _ => True) (fun _ _ => Iff.rfl)
          (fun y q w _ _ h => ⟨by rw [hpg]; exact h, trivial⟩) hI.path trivial
      obtain ⟨⟨before, b2⟩, hnr, hfound, hnew⟩ := spec_imp_exists (node_raw_spec b1
        (0#usize, cur, k) hrep1.keys (by rw [hpn]; omega) (by rw [hpk]; omega))
      rw [hnr, bind_ok]
      dsimp only
      cases hold : keyGet b1.keys (0#usize : Usize).val cur.val k.val with
      | some m =>
        -- the node of the suffix is there, with its edge
        obtain ⟨hbm, hb21⟩ := hfound m hold
        have hb21' : b2 = b1 := hb21
        have hbm' : before.val = m := hbm
        clear hb21 hbm
        subst b2
        have hold' : keyGet b1.keys 0 cur.val k.val = some m := by simpa using hold
        obtain ⟨hatm, -, p', hp'k, hout⟩ := hrep1.suffix cur.val k.val m hold'
        rw [hpi] at hp'k
        cases hp'k
        have hthere := (hout (decodeSegPat p) cur.val).mpr ⟨rfl, rfl⟩
        rw [← hbm'] at hthere
        have hml : before.val < b1.nodes.val := by rw [hbm']; exact hrep1.keys_lt _ _ _ _ hold'
        obtain ⟨⟨added, b3⟩, her, hen, hek, heen, hekeep, hepl, heps, heel, het, heg, -⟩ :=
          spec_imp_exists (edge_raw_spec (builderRep_tables hrep1) hml
            (by rw [hpn]; exact hI.at_lt) p (by omega) (by rw [hpe]; omega))
        rw [her, bind_ok]
        dsimp only
        simp only at hen hek heen hekeep hepl heps heel het heg
        have hb3 : b3.pats = b1.pats := heps k.val hpi
        have hrep3 : BuilderRep b3 A := rep_of_same hrep1 het (by rw [hen]) hek heen hekeep
          (fun e => by
            rw [heg]
            constructor
            · rintro (h' | rfl)
              · exact h'
              · exact hthere
            · exact Or.inl)
        have hS3 : IsSuffix b3 = IsSuffix b1 := by unfold IsSuffix; rw [hek]
        obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := i) (y := 1#usize) (by simp; omega)
        rw [hi1, bind_ok, spec_ok]
        dsimp only
        have hi1' : i1.val = i.val - 1 := by simpa using hi1v
        have oldKey : keyGet bb.keys 0 cur.val k.val = some m := by rwa [hpk] at hold'
        obtain ⟨-, -, oldPat, atPat, -⟩ := hrep.suffix _ _ _ oldKey
        have atPat' := hpkeep _ _ atPat
        rw [hpi] at atPat'
        cases Option.some.inj atPat'
        have patsSame := hps _ atPat
        have hit := QueryGraphKnown.edge_hit (builderRep_tables hrep1) before cur p hthere
        have sameBuilder : b3 = b1 := by
          have eq := her.symm.trans hit
          have both : added = false ∧ b3 = b1 := by simpa using eq
          exact both.2
        have credit' : suffixGrowth A κ dst i.val ≤ suffixGrowth A κ dst i1.val := by
          unfold suffixGrowth
          rw [show i1.val + 1 = i.val by omega, drop_cons_map hil]
          exact newSuffixCount_step ..
        refine ⟨⟨hrep3, by omega, by rw [hen]; exact hml, ?_, fun y hy => ?_, fun a c d ha => ?_,
          by rw [heen, hpen]; exact hI.ends, ⟨by rw [hen, hpn]; exact hn1, by rw [hen, hpn]; omega⟩,
          by rw [hek, hpk]; omega, by rw [hb3, patsSame]; omega, by rw [sameBuilder, hpe]; omega⟩, by omega⟩
        · rw [hi1', show i.val - 1 + 1 = i.val by omega, drop_cons_map hil, ← hpv]
          refine .step ⟨cur.val, k.val, by rw [hek]; rw [hbm']; exact hold'⟩
            ((heg _).mpr (Or.inl hthere)) ?_
          rw [hS3]
          exact suffixPath_transfer (P := fun _ => True) (fun _ _ => Iff.rfl)
            (fun y q w _ _ h => ⟨(heg _).mpr (Or.inl h), trivial⟩) hpath1 trivial
        · rw [hS3, hS1]; exact hI.old y hy
        · rw [hek, hpk]; exact hI.keys a c d ha
      | none =>
        -- a new node of the suffix, with its edge
        have hnone' : keyGet b1.keys 0 cur.val k.val = none := by simpa using hold
        obtain ⟨hbn, hn2', hp2, hpi2, he2, hei2, hen2, hw2, hlen2, hkey2⟩ := hnew hold
        simp only at hbn hn2' hp2 hpi2 he2 hei2 hen2 hw2 hlen2 hkey2
        have ht2 : GraphTables b2 := tables_of (builderRep_tables hrep1) (by omega) hp2 hpi2 he2 hei2
        obtain ⟨⟨added, b3⟩, her, hen, hek, heen, hekeep, hepl, heps, heel, het, heg, -⟩ :=
          spec_imp_exists (edge_raw_spec ht2 (x := before) (y := cur) (by omega)
            (by have := hI.at_lt; rw [hpn] at *; omega) p (by rw [hp2]; omega)
            (by rw [he2, hpe]; omega))
        rw [her, bind_ok]
        dsimp only
        simp only at hen hek heen hekeep hepl heps heel het heg
        have hb3 : b3.pats = b1.pats := by rw [heps k.val (by rw [hp2]; exact hpi), hp2]
        have hg2 : (builderGraph b2).edges = (builderGraph b1).edges :=
          builderGraph_edges_congr he2 (fun e _ => by rw [hp2])
        obtain ⟨hrep3, hSlt, hSN⟩ := rep_add_suffix (b' := b3) hrep1 het (by rw [hen, hn2'])
          (by rw [heen, hen2]) (fun c q h' => by rw [hb3]; exact h')
          (by rw [hek]; exact hw2) (a := cur.val) (c := k.val) (p := p)
          (by have := hI.at_lt; rw [hpn]; exact this) (by rw [hb3]; exact hpi) hnone'
          (fun a' c' d' => by rw [hek, hkey2]; simp)
          (fun e => by rw [heg, hg2, hbn])
        obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := i) (y := 1#usize) (by simp; omega)
        rw [hi1, bind_ok, spec_ok]
        dsimp only
        have hi1' : i1.val = i.val - 1 := by simpa using hi1v
        have credit' : suffixGrowth A κ dst i.val + 1 = suffixGrowth A κ dst i1.val := by
          unfold suffixGrowth
          rw [show i1.val + 1 = i.val by omega, drop_cons_map hil, ← hpv]
          exact newSuffixCount_fresh hrep1 hpi hpath1 hnone'
        refine ⟨⟨hrep3, by omega, by rw [hen, hn2', hbn]; omega, ?_, fun y hy => ?_,
          fun a c d ha => ?_, by rw [heen, hen2, hpen]; exact hI.ends,
          ⟨by rw [hen, hn2', hpn]; omega, by rw [hen, hn2', hpn]; omega⟩,
          by rw [hek, hlen2, hpk]; omega, by rw [hb3]; omega,
          by rw [he2, hpe] at heel; omega⟩, by omega⟩
        · rw [hi1', show i.val - 1 + 1 = i.val by omega, drop_cons_map hil, ← hpv, hbn]
          refine .step hSN ((heg _).mpr (Or.inr (by rw [hbn]))) ?_
          exact suffixPath_transfer (P := fun y => y < b1.nodes.val)
            (fun y hy => (hSlt y hy).symm)
            (fun y q w hy _ h => ⟨(heg _).mpr (Or.inl (by rw [hg2]; exact h)),
              (graph_edges_lt (builderRep_tables hrep1) _ h).2⟩) hpath1 (by rw [hpn]; exact hI.at_lt)
        · rw [hSlt y (by rw [hpn]; omega), hS1]; exact hI.old y hy
        · rw [hek, hkey2]
          have : ¬ ((0#usize : Usize).val = a ∧ cur.val = c ∧ k.val = d) :=
            fun h' => ha (by rw [← h'.1]; rfl)
          simp only [this, ↓reduceIte, Option.or_none]
          rw [hpk]; exact hI.keys a c d ha
    · simp only [hi0, ↓reduceIte, spec_ok]
      have : i.val = 0 := by scalar_tac
      rw [this] at hI
      exact hI
  · exact hinv

/-- **`GraphBuilder::chain_to`**: the chain of a key of the world (at least one part) from a node to
a node, neither of a suffix: what the builder has been given gains the run of the parts of the key
between them. -/
theorem chain_to_charged_spec (h : BuilderRep b A) {fr dst : Usize} (segs : Slice eval.heap.Seg) {κ : Key}
    (hκ : List.Forall₂ SegRep segs.val κ) (hne : κ ≠ [])
    (hf : fr.val < b.nodes.val) (hfs : ¬ IsSuffix b fr.val)
    (ht : dst.val < b.nodes.val) (hts : ¬ IsSuffix b dst.val)
    (hroom : b.nodes.val + suffixGrowth A κ dst.val 0 + 1 ≤ Usize.max ∧
      b.keys.entries.val.length + suffixGrowth A κ dst.val 0 + 3 ≤ Usize.max ∧
      b.pats.val.length + suffixGrowth A κ dst.val 0 + 3 ≤ Usize.max ∧ b.edges.val.length + suffixGrowth A κ dst.val 0 + 3 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.chain_to b fr segs dst ⦃ b' =>
      BuilderRep b' ⟨A.runs ++ [(fr.val, κ.map SegPat.ofSegment, dst.val)], A.ends⟩ ∧
      (∀ y, y < b.nodes.val → (IsSuffix b' y ↔ IsSuffix b y)) ∧
      (∀ a c d, a ≠ 0 → keyGet b'.keys a c d = keyGet b.keys a c d) ∧
      b.nodes.val ≤ b'.nodes.val ∧ b'.nodes.val ≤ b.nodes.val + suffixGrowth A κ dst.val 0 ∧
      b'.keys.entries.val.length ≤ b.keys.entries.val.length + suffixGrowth A κ dst.val 0 ∧
      b'.pats.val.length ≤ b.pats.val.length + suffixGrowth A κ dst.val 0 + 1 ∧
      b'.edges.val.length ≤ b.edges.val.length + suffixGrowth A κ dst.val 0 + 1 ⦄ := by
  have hlen : segs.val.length = κ.length := hκ.length_eq
  have hκl : 0 < κ.length := List.length_pos_iff.mpr hne
  unfold eval.query.graph.GraphBuilder.chain_to
  simp only [core.slice.Slice.is_empty, bind_ok]
  have hsne : segs.val ≠ [] := by
    intro h0
    rw [h0, List.length_nil] at hlen
    omega
  rw [(massert_ok _).mpr (by simpa [Slice.length] using hsne), bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := Slice.len segs) (y := 1#usize)
    (by simp; omega)
  rw [hi1, bind_ok]
  have hi1' : i1.val = κ.length - 1 := by simp at hi1v; omega
  have initial : suffixGrowth A κ dst.val i1.val = 0 := by
    simp [suffixGrowth, show i1.val + 1 = κ.length by omega, newSuffixCount, suffixSlots]
  have hinv0 : ChainInv b A κ dst.val b dst.val i1.val := by
    refine ⟨h, by omega, ht, ?_, fun _ _ => Iff.rfl, fun _ _ _ _ => rfl, rfl, ⟨le_refl _, by omega⟩,
      by omega, by omega, by omega⟩
    rw [hi1', show κ.length - 1 + 1 = κ.length by omega, List.drop_length, List.map_nil]
    exact .stop hts
  obtain ⟨⟨b1, cur⟩, hlr, hI⟩ := spec_imp_exists (chain_to_loop_spec segs hκ hroom b dst i1 hinv0)
  show (do
    let r1 ← eval.query.graph.GraphBuilder.chain_to_loop b segs dst i1
    let s ← Slice.index_usize segs 0#usize
    let sp ← eval.query.graph.of_segment s
    let r2 ← eval.query.graph.GraphBuilder.edge r1.1 fr sp r1.2
    ok r2.2) ⦃ _ ⦄
  rw [hlr, bind_ok]
  dsimp only
  simp only at hI
  obtain ⟨s, hs⟩ : ∃ s, segs.val[0]? = some s := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [slice_index_ok (u := 0#usize) hs, bind_ok]
  have hsr : SegRep s κ[0] := by
    obtain ⟨-, hsr⟩ := List.forall₂_iff_get.mp hκ
    have := hsr 0 (by omega) hκl
    simp only [List.get_eq_getElem] at this
    rw [List.getElem?_eq_getElem (by omega)] at hs
    rw [← Option.some.inj hs]
    exact this
  obtain ⟨p, hp, hpv⟩ := spec_imp_exists (of_segment_spec hsr)
  rw [hp, bind_ok]
  have hrep1 := hI.rep
  obtain ⟨hn1, hn2⟩ := hI.nodes
  have hfs1 : ¬ IsSuffix b1 fr.val := fun h' => hfs ((hI.old _ hf).mp h')
  obtain ⟨⟨added, b2⟩, her, hen, hek, heen, hekeep, hepl, -, heel, het, heg, -⟩ :=
    spec_imp_exists (edge_raw_spec (builderRep_tables hrep1) (x := fr) (y := cur) (by omega)
      hI.at_lt p (by have := hI.pats; omega) (by have := hI.edges; omega))
  rw [her, bind_ok, spec_ok]
  dsimp only
  simp only at hen hek heen hekeep hepl heel het heg
  have hrep2 := rep_add_run hrep1 het hen hek heen hekeep (by omega) hfs1 hI.path hI.at_lt heg
  have hrun : SegPat.ofSegment κ[0] :: (κ.drop (0 + 1)).map SegPat.ofSegment =
      κ.map SegPat.ofSegment := by
    rw [← drop_cons_map hκl, List.drop_zero]
  rw [hpv, hrun] at hrep2
  have hS2 : IsSuffix b2 = IsSuffix b1 := by unfold IsSuffix; rw [hek]
  refine ⟨hrep2, fun y hy => by rw [hS2]; exact hI.old y hy,
    fun a c d ha => by rw [hek]; exact hI.keys a c d ha, by rw [hen]; exact hn1,
    by rw [hen]; omega, by rw [hek]; have := hI.entries; omega, by have := hI.pats; omega,
    by have := hI.edges; omega⟩

/-- Whole-label room also suffices for clients that already count every segment. -/
theorem chain_to_spec (h : BuilderRep b A) {fr dst : Usize} (segs : Slice eval.heap.Seg) {κ : Key}
    (hκ : List.Forall₂ SegRep segs.val κ) (hne : κ ≠ [])
    (hf : fr.val < b.nodes.val) (hfs : ¬ IsSuffix b fr.val)
    (ht : dst.val < b.nodes.val) (hts : ¬ IsSuffix b dst.val)
    (hroom : b.nodes.val + κ.length ≤ Usize.max ∧
      b.keys.entries.val.length + κ.length + 2 ≤ Usize.max ∧
      b.pats.val.length + κ.length + 2 ≤ Usize.max ∧ b.edges.val.length + κ.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.chain_to b fr segs dst ⦃ b' =>
      BuilderRep b' ⟨A.runs ++ [(fr.val, κ.map SegPat.ofSegment, dst.val)], A.ends⟩ ∧
      (∀ y, y < b.nodes.val → (IsSuffix b' y ↔ IsSuffix b y)) ∧
      (∀ a c d, a ≠ 0 → keyGet b'.keys a c d = keyGet b.keys a c d) ∧
      b.nodes.val ≤ b'.nodes.val ∧ b'.nodes.val ≤ b.nodes.val + κ.length ∧
      b'.keys.entries.val.length ≤ b.keys.entries.val.length + κ.length ∧
      b'.pats.val.length ≤ b.pats.val.length + κ.length ∧
      b'.edges.val.length ≤ b.edges.val.length + κ.length ⦄ := by
  have bounded := suffixGrowth_length A κ dst.val
  have pos := List.length_pos_iff.mpr hne
  refine spec_mono (chain_to_charged_spec h segs hκ hne hf hfs ht hts
    ⟨by omega, by omega, by omega, by omega⟩) ?_
  rintro b' ⟨rep, old, keys, lo, hi, entries, pats, edges⟩
  exact ⟨rep, old, keys, lo, by omega, by omega, by omega, by omega⟩

/-- **`GraphBuilder::fresh`**: a new node, not of a suffix; the builder stands for what it stood
for. -/
theorem fresh_rep_spec (h : BuilderRep b A) (hroom : b.nodes.val + 1 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.fresh b ⦃ r =>
      BuilderRep r.2 A ∧ r.1 = b.nodes ∧ r.2.nodes.val = b.nodes.val + 1 ∧
      ¬ IsSuffix r.2 r.1.val ∧ (∀ y, IsSuffix r.2 y ↔ IsSuffix b y) ∧ r.2.keys = b.keys ⦄ := by
  refine spec_mono (fresh_spec b hroom) ?_
  rintro r ⟨h1, h2, hk, hp, hpi, he, hei, hen⟩
  have hS : ∀ y, IsSuffix r.2 y ↔ IsSuffix b y := by
    intro y
    unfold IsSuffix
    rw [hk]
  refine ⟨rep_of_same h (tables_of (builderRep_tables h) (by omega) hp hpi he hei) (by omega) hk
    hen (fun c q hq => by rw [hp]; exact hq)
    (fun e => by rw [builderGraph_edges_congr he (fun e _ => by rw [hp])]), h1, h2, ?_, hS, hk⟩
  rw [hS, h1]
  rintro ⟨a, c, hac⟩
  have := h.keys_lt 0 a c _ hac
  omega

/-- **`GraphBuilder::edge`** between nodes not of suffixes: the builder stands for what it stood
for and the run of the one part. -/
theorem edge_spec (h : BuilderRep b A) {x y : Usize} (hx : x.val < b.nodes.val)
    (hxs : ¬ IsSuffix b x.val) (hy : y.val < b.nodes.val) (hys : ¬ IsSuffix b y.val)
    (p : eval.query.graph.SegPat)
    (hrp : b.pats.val.length + 2 ≤ Usize.max) (hre : b.edges.val.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.edge b x p y ⦃ r =>
      BuilderRep r.2 ⟨A.runs ++ [(x.val, [decodeSegPat p], y.val)], A.ends⟩ ∧
      r.2.nodes = b.nodes ∧ r.2.keys = b.keys ∧
      (r.1 = true ↔ (x.val, decodeSegPat p, y.val) ∉ (builderGraph b).edges) ⦄ := by
  refine spec_mono (edge_raw_spec (builderRep_tables h) hx hy p hrp hre) ?_
  rintro r ⟨hn, hk, he, hp, -, -, -, ht, hg, hr⟩
  exact ⟨rep_add_run h ht hn hk he hp hx hxs (.stop hys) hy hg, hn, hk, hr⟩

end Builder

end Lemma.Link.QueryGraph
