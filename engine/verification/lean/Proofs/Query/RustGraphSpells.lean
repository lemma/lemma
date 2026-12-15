module
public import Proofs.Query.RustGraphCore
public import Proofs.Plan.OccParts

/-! Part C5 of goal 5, the key graphs of `engine/src/core/eval/query/graph.rs` (proof plan 2.8):
`KeyGraph::size` is `KeyGraph.size`, `KeyGraph::chain` is `KeyGraph.chain` (`chain_spec`), and
`KeyGraph::spells` decides `KeyGraph.Spells` on a well formed graph (G8, `spells_spec`): the set of
nodes it keeps after the first `i` parts of the key is the set of nodes that a walk from the start
reaches spelling them (`Walk`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable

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

/-! ## `size` and `chain` -/

/-- `KeyGraph::size`: the nodes and the edges (`KeyGraph.size`). -/
theorem size_spec (g : eval.query.graph.KeyGraph)
    (hroom : g.nodes.val + g.edges.val.length ≤ Usize.max) :
    eval.query.graph.KeyGraph.size g ⦃ n => n.val = (decodeGraph g).size ⦄ := by
  unfold eval.query.graph.KeyGraph.size
  obtain ⟨z, hz, hzv⟩ := usize_add_ok (x := g.nodes) (y := alloc.vec.Vec.len g.edges)
    (by rw [alloc.vec.Vec.len_val]; simpa [alloc.vec.Vec.length] using hroom)
  rw [hz, spec_ok, hzv, alloc.vec.Vec.len_val]
  simp [KeyGraph.size, decodeGraph, alloc.vec.Vec.length]

/-- The edges of the chain of the first `i` parts. -/
def chainEdges (κ : Key) (i : Nat) : List (Nat × SegPat × Nat) :=
  (κ.take i).zipIdx.map fun p => (p.2, SegPat.ofSegment p.1, p.2 + 1)

theorem chainEdges_succ {κ : Key} {i : Nat} (hi : i < κ.length) :
    chainEdges κ (i + 1) = chainEdges κ i ++ [(i, SegPat.ofSegment κ[i], i + 1)] := by
  unfold chainEdges
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.zipIdx_append]
  simp [List.length_take, Nat.min_eq_left hi.le]

/-- `KeyGraph::chain`: the chain of a key of the world (`KeyGraph.chain`). -/
theorem chain_spec (segs : Slice eval.heap.Seg) {κ : Key} (hκ : List.Forall₂ SegRep segs.val κ)
    (hroom : κ.length + 1 ≤ Usize.max) :
    eval.query.graph.KeyGraph.chain segs ⦃ g => GraphRep g (KeyGraph.chain κ) ⦄ := by
  have hlen : segs.val.length = κ.length := hκ.length_eq
  unfold eval.query.graph.KeyGraph.chain
  have hloop : eval.query.graph.KeyGraph.chain_loop segs
      (alloc.vec.Vec.new (Usize × eval.query.graph.SegPat × Usize)) 0#usize ⦃ edges =>
        edges.val.map (fun e => (e.1.val, decodeSegPat e.2.1, e.2.2.val)) =
          chainEdges κ κ.length ∧
        ∀ e ∈ edges.val, e.1.val < κ.length + 1 ∧ e.2.2.val < κ.length + 1 ⦄ := by
    unfold eval.query.graph.KeyGraph.chain_loop
    apply loop.spec_decr_nat
      (measure := fun q : alloc.vec.Vec (Usize × eval.query.graph.SegPat × Usize) × Usize =>
        κ.length - q.2.val)
      (inv := fun q => q.2.val ≤ κ.length ∧ q.1.val.length = q.2.val ∧
        q.1.val.map (fun e => (e.1.val, decodeSegPat e.2.1, e.2.2.val)) = chainEdges κ q.2.val ∧
        ∀ e ∈ q.1.val, e.1.val < κ.length + 1 ∧ e.2.2.val < κ.length + 1)
    · rintro ⟨edges, i⟩ ⟨hi, hel, hem, hlt⟩
      dsimp only at hi hel hem hlt ⊢
      unfold eval.query.graph.KeyGraph.chain_loop.body
      by_cases hc : i < Slice.len segs
      · simp only [hc, ↓reduceIte]
        have hc' : i.val < κ.length := by scalar_tac
        obtain ⟨s, hs⟩ : ∃ s, segs.val[i.val]? = some s :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [slice_index_ok hs, bind_ok]
        have hsr : SegRep s κ[i.val] := by
          obtain ⟨-, hsr⟩ := List.forall₂_iff_get.mp hκ
          have := hsr i.val (by omega) hc'
          simp only [List.get_eq_getElem] at this
          rw [List.getElem?_eq_getElem (by omega)] at hs
          rw [← Option.some.inj hs]
          exact this
        obtain ⟨p, hp, hpv⟩ := spec_imp_exists (of_segment_spec hsr)
        rw [hp, bind_ok]
        obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
        rw [hi2, bind_ok]
        obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec edges (i, p, i2)
          (by rw [hel]; omega))
        rw [hv, bind_ok, spec_ok]
        dsimp only
        have hi2' : i2.val = i.val + 1 := by simpa using hi2v
        refine ⟨⟨by omega, by rw [hvv]; simp [hel, hi2'], ?_, fun e he => ?_⟩, by omega⟩
        · rw [hvv, hi2', chainEdges_succ hc', List.map_append, hem]
          simp [hpv, hi2']
        · rw [hvv] at he
          rcases List.mem_append.mp he with he | he
          · exact hlt e he
          · simp only [List.mem_singleton] at he
            subst he
            simp only
            omega
      · simp only [hc, ↓reduceIte, spec_ok]
        have : i.val = κ.length := by scalar_tac
        refine ⟨?_, hlt⟩
        rw [← this]
        exact hem
    · exact ⟨by simp, by simp, by simp [chainEdges], by simp⟩
  obtain ⟨edges, he, hem, hlt⟩ := spec_imp_exists hloop
  rw [he, bind_ok]
  simp only [lift, bind_ok]
  obtain ⟨ends, hends, hendsv⟩ := spec_imp_exists (extend_usize_spec (alloc.vec.Vec.new Usize)
    (Array.to_slice (Array.make 1#usize [Slice.len segs])) (by simp [Array.to_slice]; omega))
  rw [hends, bind_ok]
  obtain ⟨n, hn, hnv⟩ := usize_add_ok (x := Slice.len segs) (y := 1#usize) (by simp; omega)
  rw [hn, bind_ok, spec_ok]
  have hendsv' : ends.val = [Slice.len segs] := by
    rw [hendsv]; simp [Array.to_slice, Array.make]
  have hn' : n.val = κ.length + 1 := by simp at hnv; omega
  refine ⟨⟨fun e he' => by rw [hn']; exact hlt e he', fun m hm => ?_⟩, ?_⟩
  · rw [hendsv'] at hm
    simp only [List.mem_singleton] at hm
    rw [hm, hn']
    simp; omega
  · simp only [decodeGraph, KeyGraph.chain, hn', hem, hendsv']
    simp only [chainEdges, List.take_length, List.map_cons, List.map_nil, KeyGraph.mk.injEq,
      true_and, List.cons.injEq, and_true]
    simp [hlen]

/-! ## `spells` (G8) -/

theorem walk_nil_iff {g : KeyGraph} {x y : Nat} : Walk g x [] y ↔ x = y := by
  constructor
  · intro h
    generalize hw : ([] : Key) = w at h
    cases h with
    | nil => rfl
    | snoc => simp at hw
  · rintro rfl; exact .nil x

theorem mem_decodeGraph_edges {g : eval.query.graph.KeyGraph} {x y : Nat} {p : SegPat} :
    (x, p, y) ∈ (decodeGraph g).edges ↔
      ∃ e ∈ g.edges.val, e.1.val = x ∧ decodeSegPat e.2.1 = p ∧ e.2.2.val = y := by
  simp only [decodeGraph, List.mem_map, Prod.mk.injEq]

/-- The inner loop of `spells`: the nodes at the end of an edge out of a kept node that spells the
part `i`. -/
theorem spells_inner_spec (g : eval.query.graph.KeyGraph) (hw : GraphWf g)
    (segs : Slice eval.heap.Seg) {κ : Key} (hκ : List.Forall₂ SegRep segs.val κ)
    (current : alloc.vec.Vec Bool) (hc : current.val.length = g.nodes.val) (i : Usize)
    (hi : i.val < κ.length) (next : alloc.vec.Vec Bool) (hn : next.val.length = g.nodes.val)
    (hnf : ∀ (y : Nat) b, next.val[y]? = some b → b = false) :
    eval.query.graph.KeyGraph.spells_loop0_loop0 g.edges segs current i next 0#usize ⦃ r =>
      r.val.length = g.nodes.val ∧ ∀ (y : Nat) b, r.val[y]? = some b → (b = true ↔
        ∃ e ∈ g.edges.val, current.val[e.1.val]? = some true ∧
          (decodeSegPat e.2.1).Spells κ[i.val] ∧ e.2.2.val = y) ⦄ := by
  have hlen : segs.val.length = κ.length := hκ.length_eq
  obtain ⟨s, hs⟩ : ∃ s, segs.val[i.val]? = some s := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hsr : SegRep s κ[i.val] := by
    obtain ⟨-, hsr⟩ := List.forall₂_iff_get.mp hκ
    have := hsr i.val (by omega) hi
    simp only [List.get_eq_getElem] at this
    rw [List.getElem?_eq_getElem (by omega)] at hs
    rw [← Option.some.inj hs]
    exact this
  unfold eval.query.graph.KeyGraph.spells_loop0_loop0
  apply loop.spec_decr_nat (measure := fun q : alloc.vec.Vec Bool × Usize =>
      g.edges.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ g.edges.val.length ∧ q.1.val.length = g.nodes.val ∧
      ∀ (y : Nat) b, q.1.val[y]? = some b → (b = true ↔
        ∃ e ∈ g.edges.val.take q.2.val, current.val[e.1.val]? = some true ∧
          (decodeSegPat e.2.1).Spells κ[i.val] ∧ e.2.2.val = y))
  · rintro ⟨nx, e⟩ ⟨he, hnl, hnx⟩
    dsimp only at he hnl hnx ⊢
    unfold eval.query.graph.KeyGraph.spells_loop0_loop0.body
    by_cases hlt : e < alloc.vec.Vec.len g.edges
    · simp only [hlt, ↓reduceIte]
      have hlt' : e.val < g.edges.val.length := by
        have := alloc.vec.Vec.len_val g.edges; simp [alloc.vec.Vec.length] at this; scalar_tac
      obtain ⟨ed, hed⟩ : ∃ ed, g.edges.val[e.val]? = some ed :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hed, bind_ok]
      obtain ⟨fr, p, t⟩ := ed
      show (do
        let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) current fr
        let next1 ← if b then do
            let s ← Slice.index_usize segs i
            let b1 ← eval.query.graph.seg_spells p s
            if b1 then do
              let r ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) nx t
              ok (r.2 true)
            else ok nx
          else ok nx
        let e1 ← e + 1#usize
        ok (cont (next1, e1))) ⦃ _ ⦄
      have hwf := hw.1 _ (List.mem_of_getElem? hed)
      simp only at hwf
      obtain ⟨cb, hcb⟩ : ∃ cb, current.val[fr.val]? = some cb :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [vec_index_ok hcb, bind_ok]
      obtain ⟨e1, he1, he1v⟩ := usize_add_ok (x := e) (y := 1#usize) (by simp; scalar_tac)
      have htake : g.edges.val.take (e.val + 1) = g.edges.val.take e.val ++ [(fr, p, t)] := by
        rw [List.take_add_one, hed, Option.toList_some]
      -- the new node set, from whether this edge is taken
      have key : ∀ (nx' : alloc.vec.Vec Bool) (taken : Bool),
          (taken = true ↔ cb = true ∧ (decodeSegPat p).Spells κ[i.val]) →
          nx'.val = (if taken then nx.val.set t.val true else nx.val) →
          nx'.val.length = g.nodes.val ∧ ∀ (y : Nat) b, nx'.val[y]? = some b → (b = true ↔
            ∃ e' ∈ g.edges.val.take e1.val, current.val[e'.1.val]? = some true ∧
              (decodeSegPat e'.2.1).Spells κ[i.val] ∧ e'.2.2.val = y) := by
        intro nx' taken htk hnx'
        have he1' : e1.val = e.val + 1 := by simpa using he1v
        rw [he1', htake]
        refine ⟨by rw [hnx']; split <;> simp [hnl], fun y b hy => ?_⟩
        simp only [List.mem_append, List.mem_singleton]
        cases htaken : taken
        · rw [htaken] at hnx'
          simp only [Bool.false_eq_true, ↓reduceIte] at hnx'
          rw [hnx'] at hy
          rw [hnx _ _ hy]
          constructor
          · rintro ⟨e', he', h1⟩; exact ⟨e', Or.inl he', h1⟩
          · rintro ⟨e', he' | rfl, h1, h2, h3⟩
            · exact ⟨e', he', h1, h2, h3⟩
            · exfalso
              rw [hcb] at h1
              have := htk.mpr ⟨Option.some.inj h1, h2⟩
              rw [htaken] at this
              exact absurd this (by simp)
        · rw [htaken] at hnx'
          simp only [↓reduceIte] at hnx'
          rw [hnx'] at hy
          obtain ⟨hcbt, hsp⟩ := htk.mp htaken
          by_cases hyt : y = t.val
          · subst hyt
            rw [List.getElem?_set_self (by rw [hnl]; omega)] at hy
            cases hy
            simp only [true_iff]
            exact ⟨(fr, p, t), Or.inr rfl, by rw [hcb, hcbt], hsp, rfl⟩
          · rw [List.getElem?_set_ne (fun h' => hyt h'.symm)] at hy
            rw [hnx _ _ hy]
            constructor
            · rintro ⟨e', he', h1⟩; exact ⟨e', Or.inl he', h1⟩
            · rintro ⟨e', he' | rfl, h1, h2, h3⟩
              · exact ⟨e', he', h1, h2, h3⟩
              · exact absurd h3.symm hyt
      cases hcbv : cb
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        rw [he1, bind_ok, spec_ok]
        dsimp only
        refine ⟨⟨by simp at he1v; omega, key nx false (by simp [hcbv]) (by simp)⟩,
          by simp at he1v; omega⟩
      · simp only [↓reduceIte]
        rw [slice_index_ok hs, bind_ok]
        obtain ⟨sb, hsb, hsbv⟩ := spec_imp_exists (seg_spells_spec p hsr)
        rw [hsb, bind_ok]
        cases hsbb : sb
        · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          rw [he1, bind_ok, spec_ok]
          dsimp only
          refine ⟨⟨by simp at he1v; omega, key nx false ?_ (by simp)⟩, by simp at he1v; omega⟩
          rw [hsbb] at hsbv
          simp only [Bool.false_eq_true, false_iff] at hsbv
          simp [hsbv]
        · simp only [↓reduceIte]
          obtain ⟨old, hold⟩ : ∃ b, nx.val[t.val]? = some b :=
            ⟨_, List.getElem?_eq_getElem (by rw [hnl]; omega)⟩
          rw [vec_index_mut_ok hold, bind_ok, bind_ok]
          rw [he1, bind_ok, spec_ok]
          dsimp only
          refine ⟨⟨by simp at he1v; omega, key _ true ?_ (by simp [alloc.vec.Vec.set_val_eq])⟩,
            by simp at he1v; omega⟩
          rw [hsbb] at hsbv
          simp only [true_iff] at hsbv
          simp [hsbv, hcbv]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : e.val = g.edges.val.length := by
        have := alloc.vec.Vec.len_val g.edges; simp [alloc.vec.Vec.length] at this; scalar_tac
      rw [this, List.take_length] at hnx
      exact ⟨hnl, hnx⟩
  · refine ⟨by simp, hn, fun y b hy => ?_⟩
    rw [hnf y b hy]
    simp

/-- **`KeyGraph::spells` (G8)**: on a well formed graph, whether the Lean graph spells the key. -/
theorem spells_spec (g : eval.query.graph.KeyGraph) (hw : GraphWf g) (segs : Slice eval.heap.Seg)
    {κ : Key} (hκ : List.Forall₂ SegRep segs.val κ) :
    eval.query.graph.KeyGraph.spells g segs ⦃ r => (r = true ↔ (decodeGraph g).Spells κ) ⦄ := by
  have hlen : segs.val.length = κ.length := hκ.length_eq
  have hnodes : g.nodes.val ≤ Usize.max := by scalar_tac
  unfold eval.query.graph.KeyGraph.spells
  obtain ⟨cur, hcur, hcurv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneBool false g.nodes (by rfl))
  rw [hcur, bind_ok]
  by_cases h0 : g.nodes = 0#usize
  · simp only [h0, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
    intro hs
    obtain ⟨z, -, hz⟩ := (spells_iff_walk κ).mp hs
    simp only [decodeGraph, List.mem_map] at hz
    obtain ⟨n, hn, -⟩ := hz
    have := hw.2 n hn
    rw [h0] at this
    simp at this
  · simp only [h0, ↓reduceIte]
    have h0' : 0 < g.nodes.val := by
      have : g.nodes.val ≠ 0 := fun h' => h0 (usize_ext (by simpa using h'))
      omega
    rw [vec_index_mut_ok (x := false) (by rw [hcurv]; simp [h0']), bind_ok]
    show (do
      let current2 ← eval.query.graph.KeyGraph.spells_loop0 g.nodes g.edges segs
        (alloc.vec.Vec.set cur 0#usize true) 0#usize
      eval.query.graph.KeyGraph.spells_loop1 g.ends current2 false 0#usize) ⦃ _ ⦄
    -- the outer loop
    have houter : eval.query.graph.KeyGraph.spells_loop0 g.nodes g.edges segs
        (alloc.vec.Vec.set cur 0#usize true) 0#usize ⦃ r => r.val.length = g.nodes.val ∧
          ∀ (y : Nat) b, r.val[y]? = some b → (b = true ↔ Walk (decodeGraph g) 0 κ y) ⦄ := by
      unfold eval.query.graph.KeyGraph.spells_loop0
      apply loop.spec_decr_nat (measure := fun q : alloc.vec.Vec Bool × Usize =>
          κ.length - q.2.val)
        (inv := fun q => q.2.val ≤ κ.length ∧ q.1.val.length = g.nodes.val ∧
          ∀ (y : Nat) b, q.1.val[y]? = some b → (b = true ↔ Walk (decodeGraph g) 0 (κ.take q.2.val) y))
      · rintro ⟨c, i⟩ ⟨hi, hcl, hcw⟩
        dsimp only at hi hcl hcw ⊢
        unfold eval.query.graph.KeyGraph.spells_loop0.body
        by_cases hlt : i < Slice.len segs
        · simp only [hlt, ↓reduceIte]
          have hlt' : i.val < κ.length := by scalar_tac
          obtain ⟨nx, hnx, hnxv, -⟩ := spec_imp_exists
            (alloc.vec.from_elem_spec core.clone.CloneBool false g.nodes (by rfl))
          rw [hnx, bind_ok]
          obtain ⟨nx1, hnx1, hnl, hnw⟩ := spec_imp_exists (spells_inner_spec g hw segs hκ c hcl i
            hlt' nx (by rw [hnxv]; simp) (fun y b hy => by
              rw [hnxv, List.getElem?_replicate] at hy
              split at hy
              · exact (Option.some.inj hy).symm
              · exact absurd hy (by simp)))
          rw [hnx1, bind_ok]
          obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
          rw [hi3, bind_ok, spec_ok]
          dsimp only
          have hi3' : i3.val = i.val + 1 := by simpa using hi3v
          refine ⟨⟨by omega, hnl, fun y b hy => ?_⟩, by omega⟩
          rw [hnw y b hy, hi3', walk_take_succ hlt']
          constructor
          · rintro ⟨e, he, h1, h2, rfl⟩
            exact ⟨e.1.val, decodeSegPat e.2.1, (hcw _ _ h1).mp rfl,
              mem_decodeGraph_edges.mpr ⟨e, he, rfl, rfl, rfl⟩, h2⟩
          · rintro ⟨x, p, hwk, hxe, hsp⟩
            obtain ⟨e, he, rfl, rfl, rfl⟩ := mem_decodeGraph_edges.mp hxe
            have hxl := (hw.1 e he).1
            obtain ⟨cb, hcb⟩ : ∃ cb, c.val[e.1.val]? = some cb :=
              ⟨_, List.getElem?_eq_getElem (by omega)⟩
            have : cb = true := (hcw _ _ hcb).mpr hwk
            subst this
            exact ⟨e, he, hcb, hsp, rfl⟩
        · simp only [hlt, ↓reduceIte, spec_ok]
          have : i.val = κ.length := by scalar_tac
          rw [this, List.take_length] at hcw
          exact ⟨hcl, hcw⟩
      · refine ⟨by simp, by simp [alloc.vec.Vec.set_val_eq, hcurv], fun y b hy => ?_⟩
        have h00 : (0#usize : Usize).val = 0 := by simp
        rw [h00, List.take_zero, walk_nil_iff]
        rw [alloc.vec.Vec.set_val_eq, hcurv, h00] at hy
        by_cases hy0 : y = 0
        · subst hy0
          rw [List.getElem?_set_self (by simp [h0'])] at hy
          cases hy
          simp
        · rw [List.getElem?_set_ne (fun h' => hy0 h'.symm), List.getElem?_replicate] at hy
          split at hy
          · cases hy
            simp only [Bool.false_eq_true, false_iff]
            exact fun h' => hy0 h'.symm
          · exact absurd hy (by simp)
    obtain ⟨c, hc, hcl, hcw⟩ := spec_imp_exists houter
    rw [hc, bind_ok]
    -- the ends
    unfold eval.query.graph.KeyGraph.spells_loop1
    apply loop.spec_decr_nat (measure := fun q : Bool × Usize =>
        if q.1 then 0 else g.ends.val.length - q.2.val + 1)
      (inv := fun q => q.2.val ≤ g.ends.val.length ∧
        (q.1 = true → ∃ n ∈ g.ends.val, c.val[n.val]? = some true) ∧
        (q.1 = false → ∀ n ∈ g.ends.val.take q.2.val, c.val[n.val]? = some false))
    · rintro ⟨found, k⟩ ⟨hk, hft, hff⟩
      dsimp only at hk hft hff ⊢
      unfold eval.query.graph.KeyGraph.spells_loop1.body
      cases hfound : found
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : k < alloc.vec.Vec.len g.ends
        · simp only [hlt, ↓reduceIte]
          have hlt' : k.val < g.ends.val.length := by
            have := alloc.vec.Vec.len_val g.ends; simp [alloc.vec.Vec.length] at this; scalar_tac
          obtain ⟨n, hn⟩ : ∃ n, g.ends.val[k.val]? = some n :=
            ⟨_, List.getElem?_eq_getElem hlt'⟩
          rw [vec_index_ok hn, bind_ok]
          have hnl := hw.2 n (List.mem_of_getElem? hn)
          obtain ⟨cb, hcb⟩ : ∃ cb, c.val[n.val]? = some cb :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          rw [vec_index_ok hcb, bind_ok]
          obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
          rw [hk1, bind_ok, spec_ok]
          dsimp only
          have hk1' : k1.val = k.val + 1 := by simpa using hk1v
          refine ⟨⟨by omega, fun hcbt => ⟨n, List.mem_of_getElem? hn, by rw [hcb, hcbt]⟩,
            fun hcbf => ?_⟩, ?_⟩
          · rw [hk1', List.take_add_one, hn, Option.toList_some]
            intro m hm
            rcases List.mem_append.mp hm with hm | hm
            · exact hff hfound m hm
            · simp only [List.mem_singleton] at hm
              rw [hm, hcb, hcbf]
          · cases cb <;> simp; omega
        · simp only [hlt, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
          have : k.val = g.ends.val.length := by
            have := alloc.vec.Vec.len_val g.ends; simp [alloc.vec.Vec.length] at this; scalar_tac
          have hall := hff hfound
          rw [this, List.take_length] at hall
          intro hs
          obtain ⟨z, hwk, hz⟩ := (spells_iff_walk κ).mp hs
          simp only [decodeGraph, List.mem_map] at hz
          obtain ⟨n, hn, rfl⟩ := hz
          have := (hcw n.val false (hall n hn)).mpr hwk
          exact absurd this (by simp)
      · simp only [↓reduceIte, spec_ok, true_iff]
        obtain ⟨n, hn, hcn⟩ := hft hfound
        exact (spells_iff_walk κ).mpr ⟨n.val, (hcw _ _ hcn).mp rfl,
          by simp only [decodeGraph, List.mem_map]; exact ⟨n, hn, rfl⟩⟩
    · exact ⟨by simp, fun h' => absurd h' (by simp), fun _ => by simp⟩

end Lemma.Link.QueryGraph
