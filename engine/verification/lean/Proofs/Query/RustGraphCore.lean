module
public import Specification.Link.QueryReps
public import Proofs.Query.RustIdSet
public import Proofs.Paths.Index
public import Proofs.KeyGraphChain

/-! The stable core of `engine/src/core/eval/query/graph.rs`: the parts of a key graph
(`seg_spells`, `of_segment`), the tables of a builder (`GraphTables`) and its raw operations
(`pat`, `fresh`, `edge`, `end`, `new`, `node_count`). What a builder stands for is in
`Proofs/Query/GraphTrie.lean`, its `finish` in `Proofs/Query/RustGraphFinish.lean`. The room is a
bound on the lengths of the lists of the builder and on its number of nodes (`Usize.max`), stated
in each. -/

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

variable {b : eval.query.graph.GraphBuilder}

theorem mem_builderGraph_edges {x y : Nat} {q : SegPat} :
    (x, q, y) ∈ (builderGraph b).edges ↔ ∃ e ∈ b.edges.val, ∃ p, b.pats.val[e.2.1.val]? = some p ∧
      x = e.1.val ∧ q = decodeSegPat p ∧ y = e.2.2.val := by
  simp only [builderGraph, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨e, he, p, hp, rfl, rfl, rfl⟩
    exact ⟨e, he, p, hp, rfl, rfl, rfl⟩
  · rintro ⟨e, he, p, hp, rfl, rfl, rfl⟩
    exact ⟨e, he, p, hp, rfl, rfl, rfl⟩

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

theorem graph_edges_lt (ht : GraphTables b) : ∀ e ∈ (builderGraph b).edges,
    e.1 < b.nodes.val ∧ e.2.2 < b.nodes.val := by
  rintro ⟨x, q, y⟩ he
  obtain ⟨e, he', -, -, rfl, -, rfl⟩ := mem_builderGraph_edges.mp he
  exact ⟨(ht.edges_lt e he').1, (ht.edges_lt e he').2.2⟩

/-! ## The raw operations -/

open plan.occurrences.Direct.Insts

abbrev directEdges := Lemma_irEvalQueryGraphEdgeBuffer

/-- Interning a pattern preserves the graph and existing positions. -/
theorem pat_spec (ht : GraphTables b) (p : eval.query.graph.SegPat)
    (hroom : b.pats.val.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.try_pat directEdges b p () ⦃ r =>
      ∃ (idx : Usize) (dst : eval.query.graph.GraphBuilder), r = (.Ok idx,dst,()) ∧
      dst.nodes = b.nodes ∧ dst.last = b.last ∧ dst.paths = b.paths ∧ dst.edges = b.edges ∧
      dst.edge_index = b.edge_index ∧ dst.ends = b.ends ∧
      dst.pats.val[idx.val]? = some p ∧
      (∀ (c : Nat) q, b.pats.val[c]? = some q → dst.pats.val[c]? = some q) ∧
      dst.pats.val.length ≤ b.pats.val.length + 1 ∧
      (∀ (c : Nat), b.pats.val[c]? = some p → dst.pats = b.pats) ∧
      GraphTables dst ∧ (builderGraph dst).edges = (builderGraph b).edges ⦄ := by
  unfold eval.query.graph.GraphBuilder.try_pat
  rw [pat_key_eq, bind_ok]
  obtain ⟨o, ho, hov⟩ := spec_imp_exists (get_spec b.pat_index (patKeyU p) ht.pat_index)
  rw [ho, bind_ok]
  rw [patKeyU_keyGet] at hov
  cases o with
  | some i =>
    rw [spec_ok]
    refine ⟨i,b,rfl,?_⟩
    obtain ⟨q, hq, hqk⟩ := ht.pats_index _ _ _ _ hov.symm
    have hqp : q = p := patKey_inj hqk
    subst hqp
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hq, fun _ _ h => h, by omega, fun _ _ => rfl, ht, rfl⟩
  | none =>
    have hnone : keyGet b.pat_index (patKey p).1 (patKey p).2.1 (patKey p).2.2 = none := by
      simpa using hov.symm
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec b.pats p (by omega))
    have hlv : (alloc.vec.Vec.len v).val = b.pats.val.length + 1 := by
      rw [alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length, hvv]
    obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := alloc.vec.Vec.len v) (y := 1#usize)
      (by rw [hlv]; simp)
    have hent := ht.pat_entries
    obtain ⟨⟨added, kt⟩, hpr, hins, hw'⟩ := spec_imp_exists (insert_spec b.pat_index (patKeyU p)
      i1 ht.pat_index (fun _ => by omega))
    have hget := keyGet_inserted hins
    simp only at hget
    simp only [Lemma_irPlanTypingSlot.store,
      hv, hi1, Lemma_irEvalTableIndexBuffer.remember, hpr, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, spec_ok]
    refine ⟨i1,{ b with pats := v, pat_index := kt },rfl,?_⟩
    have hi1' : i1.val = b.pats.val.length := by rw [hi1v, hlv]; simp
    have hvp : ∀ (c : Nat) q, b.pats.val[c]? = some q → v.val[c]? = some q := by
      intro c q hc
      rw [hvv, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]
      exact hc
    have hvi : v.val[i1.val]? = some p := by rw [hvv, hi1']; simp
    obtain ⟨u1, u2, u3⟩ := patKeyU_val p
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hvi, hvp, by rw [hvv]; simp, fun c hc => ?_,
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
      r.2.last = b.last ∧ r.2.paths = b.paths ∧ r.2.pats = b.pats ∧ r.2.pat_index = b.pat_index ∧ r.2.edges = b.edges ∧
      r.2.edge_index = b.edge_index ∧ r.2.ends = b.ends ⦄ := by
  unfold eval.query.graph.GraphBuilder.fresh
  obtain ⟨i, hi, hiv⟩ := usize_add_ok (x := b.nodes) (y := 1#usize) (by simpa using hroom)
  rw [hi, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := i) (y := 1#usize) (by rw [hiv]; simp)
  rw [hi1, bind_ok, spec_ok]
  refine ⟨usize_ext (by rw [hi1v, hiv]; simp), by rw [hiv]; simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `edge` on well formed tables: the edge is added, after the edges, when it is not there, and
whether it was not there. -/
theorem edge_raw_spec (ht : GraphTables b) {x y : Usize} (hx : x.val < b.nodes.val)
    (hy : y.val < b.nodes.val) (p : eval.query.graph.SegPat)
    (hrp : b.pats.val.length + 2 ≤ Usize.max) (hre : b.edges.val.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.edge b x p y ⦃ r =>
      r.2.nodes = b.nodes ∧ r.2.last = b.last ∧ r.2.paths = b.paths ∧ r.2.ends = b.ends ∧
      (∀ (c : Nat) q, b.pats.val[c]? = some q → r.2.pats.val[c]? = some q) ∧
      r.2.pats.val.length ≤ b.pats.val.length + 1 ∧
      (∀ (c : Nat), b.pats.val[c]? = some p → r.2.pats = b.pats) ∧
      r.2.edges.val.length ≤ b.edges.val.length + 1 ∧ GraphTables r.2 ∧
      (∀ e, e ∈ (builderGraph r.2).edges ↔
        e ∈ (builderGraph b).edges ∨ e = (x.val, decodeSegPat p, y.val)) ∧
      (r.1 = true ↔ (x.val, decodeSegPat p, y.val) ∉ (builderGraph b).edges) ⦄ := by
  unfold eval.query.graph.GraphBuilder.edge eval.query.graph.GraphBuilder.try_edge
  rw [(massert_ok _).mpr (by scalar_tac), bind_ok, (massert_ok _).mpr (by scalar_tac), bind_ok]
  obtain ⟨_, hpr, i, b1, rfl, hn1, hk1, hpa1, he1, hei1, hen1, hpi, hpk, hpl, hps, ht1, hg1⟩ :=
    spec_imp_exists (pat_spec ht p hrp)
  simp only [directEdges] at hpr
  simp only [hpr, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  have hent := ht1.edge_entries
  rw [he1] at hent
  obtain ⟨⟨added, kt⟩, hqr, hins, hw'⟩ := spec_imp_exists (insert_spec b1.edge_index (x, i, y)
    (alloc.vec.Vec.len b1.edges) ht1.edge_index (fun _ => by omega))
  simp only [Lemma_irEvalTableIndexBuffer.remember,
    hqr, Lemma_irPlanTypingSlot.store, uncurry, bind_ok, plan.types.copied]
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
    simp only [ite_true, hv, bind_ok, uncurry]
    rw [spec_ok]
    have hil : i.val < b1.pats.val.length := (List.getElem?_eq_some_iff.mp hpi).1
    refine ⟨hn1, hk1, hpa1, hen1, hpk, hpl, hps, by simp only; rw [hvv, he1]; simp,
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
    simp only [Bool.false_eq_true, ite_false, uncurry, bind_ok]
    rw [spec_ok]
    subst hkt
    refine ⟨hn1, hk1, hpa1, hen1, hpk, hpl, hps, by simp only; rw [he1]; omega, ht1, fun e' => ?_,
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

/-- `GraphBuilder::new`: the start only. -/
theorem graphBuilder_new_spec : eval.query.graph.GraphBuilder.new ⦃ b =>
    GraphTables b ∧ b.nodes.val = 1 ∧ b.last = none ∧ PathsSpec.IxMap b.paths [] ∧
      b.pats.val = [] ∧ b.edges.val = [] ∧ IdSetRep b.ends [] ⦄ := by
  unfold eval.query.graph.GraphBuilder.new eval.query.graph.GraphBuilder.try_new
  obtain ⟨pi, hpi, hpir⟩ := spec_imp_exists PathsSpec.ix_new_map
  rw [hpi, bind_ok]
  obtain ⟨kt, hkt, hkte, hktw⟩ := spec_imp_exists new_spec
  obtain ⟨is, his, hisr⟩ := spec_imp_exists idSet_new_spec
  simp only [direct_new_ids, his, Lemma_irEvalTableIndexBuffer.index, hkt, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    plan.types.copied, spec_ok]
  have hnone : ∀ a c d, keyGet kt a c d = none := by
    intro a c d
    simp [keyGet_eq, hkte]
  refine ⟨⟨hktw, fun i p h => (by simp at h), fun a c d i h => (by rw [hnone] at h; cases h), hktw,
    fun a i c => (by simp [hnone]), fun e he => (by simp at he)⟩, by simp, True.intro, hpir, rfl, rfl, hisr⟩

/-- `GraphBuilder::end`: a node becomes an end; whether it was none. -/
theorem end_raw_spec {E : List Nat} (h : IdSetRep b.ends E) {n : Usize} (hn : n.val < b.nodes.val)
    (hroom : E.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.end b n ⦃ r =>
      r.1 = decide (n.val ∉ E) ∧ IdSetRep r.2.ends (if n.val ∈ E then E else E ++ [n.val]) ∧
      r.2 = { b with ends := r.2.ends } ⦄ := by
  unfold eval.query.graph.GraphBuilder.end eval.query.graph.GraphBuilder.try_end
  rw [(massert_ok _).mpr (by scalar_tac), bind_ok]
  obtain ⟨⟨added, is⟩, hpr, hb, his⟩ := spec_imp_exists (idSet_insert_spec h n hroom)
  simp only [direct_insert_id, hpr, uncurry, bind_ok, plan.types.copied]
  show (ok (added, { b with ends := is }) : Result _) ⦃ _ ⦄
  rw [spec_ok]
  exact ⟨hb, his, rfl⟩

end Builder

end Lemma.Link.QueryGraph

