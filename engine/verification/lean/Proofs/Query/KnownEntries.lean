module
public import Proofs.Query.GraphTrie
public import Proofs.Heap.Slots
public import Proofs.Query.RustIdSet
public import Proofs.QueryStepFacts
public import Proofs.QueryBasic

/-! The keys of the request that a key graph spells (`Spelling` and `known_entries` of
`engine/src/core/eval/query/graph.rs`): the out-edges of each node (`out_edges`), the nodes an edge
spelling a part leads to from a set (`follow`), the start (`start`), whether a set holds an end
(`ends_in`), and the sets of the nodes reached along the paths asked about, shared with the paths
above them (`Spelling::at`, `Spelling::spells`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.PathsSpec
  Lemma.Link.QueryTable

/-! ## The out-edges -/

/-- The out-edges of each node of a graph: the indices of the edges that leave it. -/
def OutsRep (g : eval.query.graph.KeyGraph) (outs : List (alloc.vec.Vec Usize)) : Prop :=
  outs.length = g.nodes.val ∧ ∀ n es, outs[n]? = some es → ∀ e : Usize,
    e ∈ es.val ↔ ∃ ed, g.edges.val[e.val]? = some ed ∧ ed.1.val = n

theorem out_edges_loop0_spec (g : eval.query.graph.KeyGraph) (outs : alloc.vec.Vec (alloc.vec.Vec Usize))
    (n : Usize) (h : outs.val = List.replicate n.val (alloc.vec.Vec.new Usize))
    (hn : n.val ≤ g.nodes.val) :
    eval.query.graph.KeyGraph.out_edges_loop0 g outs n ⦃ r =>
      r.1 = g.edges ∧ r.2.val = List.replicate g.nodes.val (alloc.vec.Vec.new Usize) ⦄ := by
  unfold eval.query.graph.KeyGraph.out_edges_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec (alloc.vec.Vec Usize) × Usize) => g.nodes.val - s.2.val)
    (inv := fun s => s.1.val = List.replicate s.2.val (alloc.vec.Vec.new Usize) ∧
      s.2.val ≤ g.nodes.val)
  · rintro ⟨o, i⟩ ⟨ho, hi⟩
    simp only at ho hi ⊢
    unfold eval.query.graph.KeyGraph.out_edges_loop0.body
    by_cases hc : i < g.nodes
    · simp only [hc, ↓reduceIte]
      have hlt : i.val < g.nodes.val := hc
      have hlen : o.val.length < Usize.max := by
        rw [ho, List.length_replicate]; scalar_tac
      obtain ⟨o1, ho1, ho1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec o (alloc.vec.Vec.new Usize) hlen)
      rw [ho1, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      rw [hi2, bind_ok, spec_ok]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [ho1v, ho, hi2v]
        simp [List.replicate_succ']
      · simp only [hi2v]; scalar_tac
      · simp only [hi2v]; scalar_tac
    · simp only [hc, ↓reduceIte, spec_ok]
      have : i.val = g.nodes.val := by
        have : ¬ i.val < g.nodes.val := hc
        omega
      rw [← this]
      exact ⟨by simp, ho⟩
  · exact ⟨h, hn⟩

theorem out_edges_loop1_spec (g : eval.query.graph.KeyGraph) (hw : GraphWf g)
    (outs : alloc.vec.Vec (alloc.vec.Vec Usize)) (e : Usize) (he : e.val ≤ g.edges.val.length)
    (h : outs.val.length = g.nodes.val ∧ ∀ n es, outs.val[n]? = some es →
      es.val.length ≤ e.val ∧ ∀ x : Usize,
        x ∈ es.val ↔ x.val < e.val ∧ ∃ ed, g.edges.val[x.val]? = some ed ∧ ed.1.val = n) :
    eval.query.graph.KeyGraph.out_edges_loop1 g.edges outs e ⦃ r => OutsRep g r.val ⦄ := by
  unfold eval.query.graph.KeyGraph.out_edges_loop1
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec (alloc.vec.Vec Usize) × Usize) =>
      g.edges.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ g.edges.val.length ∧ s.1.val.length = g.nodes.val ∧
      ∀ n es, s.1.val[n]? = some es → es.val.length ≤ s.2.val ∧ ∀ x : Usize,
        x ∈ es.val ↔ x.val < s.2.val ∧ ∃ ed, g.edges.val[x.val]? = some ed ∧ ed.1.val = n)
  · rintro ⟨o, i⟩ ⟨hi, hol, ho⟩
    simp only at hi hol ho ⊢
    unfold eval.query.graph.KeyGraph.out_edges_loop1.body
    by_cases hc : i < alloc.vec.Vec.len g.edges
    · have hil : i.val < g.edges.val.length := by simpa using hc
      simp only [hc, ↓reduceIte]
      obtain ⟨ed, hed⟩ : ∃ ed, g.edges.val[i.val]? = some ed :=
        ⟨_, List.getElem?_eq_getElem hil⟩
      rw [vec_index_ok hed, bind_ok]
      obtain ⟨x, pat, y⟩ := ed
      simp only [uncurry]
      have hx : x.val < g.nodes.val := (hw.1 _ (List.mem_of_getElem? hed)).1
      obtain ⟨es, hes⟩ : ∃ es, o.val[x.val]? = some es :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [vec_index_mut_ok hes, bind_ok]
      simp only [uncurry]
      have hesl : es.val.length < Usize.max := by
        have := (ho _ _ hes).1
        scalar_tac
      obtain ⟨es1, hes1, hes1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec es i hesl)
      rw [hes1, bind_ok]
      obtain ⟨i2, hi2, hi2v'⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hi2v : i2.val = i.val + 1 := by rw [hi2v']; simp
      rw [hi2, bind_ok, spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · simp [alloc.vec.Vec.set_val_eq, hol]
      · intro n es' hn
        simp only [alloc.vec.Vec.set_val_eq] at hn
        rw [List.getElem?_set] at hn
        by_cases hnx : x.val = n
        · subst hnx
          simp only [↓reduceIte] at hn
          have hxl : x.val < o.val.length := (List.getElem?_eq_some_iff.mp hes).1
          simp only [hxl, ↓reduceIte] at hn
          cases hn
          refine ⟨by rw [hes1v, hi2v]; simp; exact (ho _ _ hes).1, fun z => ?_⟩
          rw [hes1v, List.mem_append, (ho _ _ hes).2 z, List.mem_singleton, hi2v]
          constructor
          · rintro (⟨hz, ed', hed', hed'1⟩ | rfl)
            · exact ⟨by omega, ed', hed', hed'1⟩
            · exact ⟨by omega, _, hed, rfl⟩
          · rintro ⟨hz, ed', hed', hed'1⟩
            by_cases hzi : z.val = i.val
            · exact Or.inr (UScalar.eq_of_val_eq hzi)
            · exact Or.inl ⟨by omega, ed', hed', hed'1⟩
        · simp only [hnx, ↓reduceIte] at hn
          refine ⟨by rw [hi2v]; have := (ho _ _ hn).1; omega, fun z => ?_⟩
          rw [(ho _ _ hn).2 z, hi2v]
          constructor
          · rintro ⟨hz, ed', hed', hed'1⟩
            exact ⟨by omega, ed', hed', hed'1⟩
          · rintro ⟨hz, ed', hed', hed'1⟩
            refine ⟨?_, ed', hed', hed'1⟩
            by_cases hzi : z.val = i.val
            · rw [hzi, hed] at hed'
              cases hed'
              exact absurd hed'1 hnx
            · omega
    · simp only [hc, ↓reduceIte, spec_ok]
      have : i.val = g.edges.val.length := by
        have : ¬ i.val < g.edges.val.length := by simpa using hc
        omega
      refine ⟨hol, fun n es hn z => ?_⟩
      rw [(ho _ _ hn).2 z]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro ⟨ed, hed, h1⟩
        exact ⟨by rw [this]; exact (List.getElem?_eq_some_iff.mp hed).1, ed, hed, h1⟩
  · exact ⟨he, h⟩

theorem out_edges_spec (g : eval.query.graph.KeyGraph) (hw : GraphWf g) :
    eval.query.graph.KeyGraph.out_edges g ⦃ outs => OutsRep g outs.val ⦄ := by
  unfold eval.query.graph.KeyGraph.out_edges
  refine spec_bind (out_edges_loop0_spec g (alloc.vec.Vec.new _) 0#usize (by simp) (by simp)) ?_
  rintro ⟨v, outs⟩ ⟨hv, ho⟩
  simp only at hv ho
  subst hv
  refine out_edges_loop1_spec g hw outs 0#usize (by simp) ⟨by simp [ho], fun n es hn => ?_⟩
  rw [ho, List.getElem?_replicate] at hn
  split at hn
  · cases hn
    refine ⟨by simp, fun x => ?_⟩
    simp
  · cases hn

/-! ## Sets of nodes -/

theorem mem_decode_edges {g : eval.query.graph.KeyGraph} {x y : Nat} {p : SegPat} :
    (x, p, y) ∈ (decodeGraph g).edges ↔
      ∃ e ∈ g.edges.val, e.1.val = x ∧ decodeSegPat e.2.1 = p ∧ e.2.2.val = y := by
  simp only [decodeGraph, List.mem_map, Prod.mk.injEq]

/-- A set of nodes of a graph: its ids, each a node, exactly those of `P`. -/
def NodeSet (g : eval.query.graph.KeyGraph) (s : eval.query.table.IdSet) (P : Nat → Prop) :
    Prop :=
  ∃ ys, IdSetRep s ys ∧ (∀ y ∈ ys, y < g.nodes.val) ∧ ∀ y, y ∈ ys ↔ P y

theorem nodes_length_le {g : eval.query.graph.KeyGraph} {ys : List Nat} (hnd : ys.Nodup)
    (h : ∀ y ∈ ys, y < g.nodes.val) : ys.length ≤ g.nodes.val := by
  have := (hnd.subperm (fun y hy => List.mem_range.mpr (h y hy))).length_le
  simpa using this

/-- **`IdSet::insert`** of a node into a set of nodes. -/
theorem nodeSet_insert {g : eval.query.graph.KeyGraph} {s : eval.query.table.IdSet}
    {P : Nat → Prop} (h : NodeSet g s P) (y : Usize) (hy : y.val < g.nodes.val)
    (hroom : g.nodes.val + 2 ≤ Usize.max) :
    eval.query.table.IdSet.insert s y ⦃ r => NodeSet g r.2 (fun z => P z ∨ z = y.val) ⦄ := by
  obtain ⟨ys, hrep, hlt, hiff⟩ := h
  have hlen := nodes_length_le hrep.2.1 hlt
  refine spec_mono (idSet_insert_spec hrep y (by omega)) ?_
  rintro ⟨added, s'⟩ ⟨-, hrep'⟩
  refine ⟨_, hrep', ?_, ?_⟩
  · intro z hz
    split at hz
    · exact hlt z hz
    · rcases List.mem_append.mp hz with hz | hz
      · exact hlt z hz
      · rw [List.mem_singleton.mp hz]; exact hy
  · intro z
    split
    · rename_i hm
      rw [hiff z]
      constructor
      · exact Or.inl
      · rintro (h | rfl)
        · exact h
        · exact (hiff _).mp hm
    · rw [List.mem_append, hiff z, List.mem_singleton]

/-! ## `follow` -/

section Follow

variable {kg : eval.query.graph.KeyGraph}

/-- The inner loop of `follow`: the ends of the edges of `es` from `j` that spell the part. -/
theorem follow_inner_spec (hw : GraphWf kg) (hroom : kg.nodes.val + 2 ≤ Usize.max)
    {s : eval.heap.Seg} {sx : Segment} (hs : SegRep s sx) (es : alloc.vec.Vec Usize)
    (hes : ∀ e ∈ es.val, e.val < kg.edges.val.length) {next : eval.query.table.IdSet}
    {P : Nat → Prop} (hn : NodeSet kg next P) (j : Usize) (hj : j.val ≤ es.val.length) :
    eval.query.graph.KeyGraph.follow_loop0_loop0 kg s next es j ⦃ r => r.1 = kg ∧
      NodeSet kg r.2 (fun y => P y ∨ ∃ i e ed, j.val ≤ i ∧ es.val[i]? = some e ∧
        kg.edges.val[e.val]? = some ed ∧ (decodeSegPat ed.2.1).Spells sx ∧ ed.2.2.val = y) ⦄ := by
  unfold eval.query.graph.KeyGraph.follow_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.table.IdSet × Usize) => es.val.length - q.2.val)
    (inv := fun q => j.val ≤ q.2.val ∧ q.2.val ≤ es.val.length ∧
      NodeSet kg q.1 (fun y => P y ∨ ∃ i e ed, j.val ≤ i ∧ i < q.2.val ∧ es.val[i]? = some e ∧
        kg.edges.val[e.val]? = some ed ∧ (decodeSegPat ed.2.1).Spells sx ∧ ed.2.2.val = y))
  · rintro ⟨nx, i⟩ ⟨hji, hil, hset⟩
    simp only at hji hil hset ⊢
    unfold eval.query.graph.KeyGraph.follow_loop0_loop0.body
    by_cases hc : i < alloc.vec.Vec.len es
    · have hil' : i.val < es.val.length := by simpa using hc
      simp only [hc, ↓reduceIte]
      obtain ⟨e, he⟩ : ∃ e, es.val[i.val]? = some e := ⟨_, List.getElem?_eq_getElem hil'⟩
      rw [vec_index_ok he, bind_ok]
      have hel := hes e (List.mem_of_getElem? he)
      obtain ⟨ed, hed⟩ : ∃ ed, kg.edges.val[e.val]? = some ed := ⟨_, List.getElem?_eq_getElem hel⟩
      rw [vec_index_ok hed, bind_ok]
      obtain ⟨x, pat, y⟩ := ed
      simp only [uncurry]
      have hy : y.val < kg.nodes.val := (hw.1 _ (List.mem_of_getElem? hed)).2
      obtain ⟨i2, hi2, hi2v'⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hi2v : i2.val = i.val + 1 := by rw [hi2v']; simp
      refine spec_bind (seg_spells_spec pat hs) ?_
      intro bb hbb
      have hstep : ∀ (Q : Nat → Prop), (∀ z, Q z ↔ (P z ∨ ∃ i' e' ed', j.val ≤ i' ∧ i' < i.val + 1 ∧
          es.val[i']? = some e' ∧ kg.edges.val[e'.val]? = some ed' ∧
          (decodeSegPat ed'.2.1).Spells sx ∧ ed'.2.2.val = z)) →
          ∀ nx', NodeSet kg nx' Q → NodeSet kg nx' (fun y => P y ∨ ∃ i e ed, j.val ≤ i ∧
            i < i2.val ∧ es.val[i]? = some e ∧ kg.edges.val[e.val]? = some ed ∧
            (decodeSegPat ed.2.1).Spells sx ∧ ed.2.2.val = y) := by
        intro Q hQ nx' hnx'
        obtain ⟨ys, h1, h2, h3⟩ := hnx'
        refine ⟨ys, h1, h2, fun z => (h3 z).trans ?_⟩
        rw [hQ z, hi2v]
      have hins : (do
          let (_, next2) ← eval.query.table.IdSet.insert nx y
          ok next2) ⦃ n => NodeSet kg n (fun z => (P z ∨ ∃ i' e' ed', j.val ≤ i' ∧ i' < i.val ∧
            es.val[i']? = some e' ∧ kg.edges.val[e'.val]? = some ed' ∧
            (decodeSegPat ed'.2.1).Spells sx ∧ ed'.2.2.val = z) ∨ z = y.val) ⦄ := by
        refine spec_bind (nodeSet_insert hset y hy hroom) ?_
        rintro ⟨a2, n2⟩ hn2
        simp only [uncurry, spec_ok]
        exact hn2
      by_cases hb : bb = true
      · subst hb
        simp only [↓reduceIte]
        refine spec_bind hins ?_
        intro nx' hnx'
        rw [hi2, bind_ok, spec_ok]
        dsimp only
        refine ⟨⟨by omega, by omega, hstep _ ?_ nx' hnx'⟩, by omega⟩
        intro z
        constructor
        · rintro ((hp | ⟨i', e', ed', h1, h2, h3, h4, h5, h6⟩) | rfl)
          · exact Or.inl hp
          · exact Or.inr ⟨i', e', ed', h1, by omega, h3, h4, h5, h6⟩
          · exact Or.inr ⟨i.val, e, (x, pat, y), hji, by omega, he, hed, hbb.mp rfl, rfl⟩
        · rintro (hp | ⟨i', e', ed', h1, h2, h3, h4, h5, h6⟩)
          · exact Or.inl (Or.inl hp)
          · by_cases hii : i' = i.val
            · subst hii
              rw [he] at h3; cases h3
              rw [hed] at h4; cases h4
              exact Or.inr h6.symm
            · exact Or.inl (Or.inr ⟨i', e', ed', h1, by omega, h3, h4, h5, h6⟩)
      · have hb' : bb = false := by simpa using hb
        subst hb'
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        rw [hi2, bind_ok, spec_ok]
        dsimp only
        refine ⟨⟨by omega, by omega, hstep _ ?_ nx hset⟩, by omega⟩
        intro z
        constructor
        · rintro (hp | ⟨i', e', ed', h1, h2, h3, h4, h5, h6⟩)
          · exact Or.inl hp
          · exact Or.inr ⟨i', e', ed', h1, by omega, h3, h4, h5, h6⟩
        · rintro (hp | ⟨i', e', ed', h1, h2, h3, h4, h5, h6⟩)
          · exact Or.inl hp
          · by_cases hii : i' = i.val
            · subst hii
              rw [he] at h3; cases h3
              rw [hed] at h4; cases h4
              exact absurd (hbb.mpr h5) (by simp)
            · exact Or.inr ⟨i', e', ed', h1, by omega, h3, h4, h5, h6⟩
    · simp only [hc, ↓reduceIte, spec_ok]
      have hie : i.val = es.val.length := by
        have : ¬ i.val < es.val.length := by simpa using hc
        omega
      refine ⟨by simp, ?_⟩
      obtain ⟨ys, h1, h2, h3⟩ := hset
      refine ⟨ys, h1, h2, fun z => (h3 z).trans ?_⟩
      apply or_congr_right
      constructor
      · rintro ⟨i', e', ed', h1, -, h3, h4, h5, h6⟩
        exact ⟨i', e', ed', h1, h3, h4, h5, h6⟩
      · rintro ⟨i', e', ed', h1, h3, h4, h5, h6⟩
        exact ⟨i', e', ed', h1, by rw [hie]; exact (List.getElem?_eq_some_iff.mp h3).1, h3, h4, h5,
          h6⟩
  · refine ⟨le_refl _, hj, ?_⟩
    obtain ⟨ys, h1, h2, h3⟩ := hn
    refine ⟨ys, h1, h2, fun z => (h3 z).trans ?_⟩
    constructor
    · exact Or.inl
    · rintro (hp | ⟨i', e', ed', h1, h2, -⟩)
      · exact hp
      · simp only at h2
        omega

/-- The out-edges of a node, as the edges that leave it. -/
theorem outs_iff {outs : List (alloc.vec.Vec Usize)} (ho : OutsRep kg outs) {x : Nat}
    {es : alloc.vec.Vec Usize} (hes : outs[x]? = some es) {sx : Segment} (y : Nat) :
    (∃ i e ed, 0 ≤ i ∧ es.val[i]? = some e ∧ kg.edges.val[e.val]? = some ed ∧
      (decodeSegPat ed.2.1).Spells sx ∧ ed.2.2.val = y) ↔
      ∃ p, (x, p, y) ∈ (decodeGraph kg).edges ∧ p.Spells sx := by
  rw [show (∃ p, (x, p, y) ∈ (decodeGraph kg).edges ∧ p.Spells sx) ↔
      ∃ p, (∃ e ∈ kg.edges.val, e.1.val = x ∧ decodeSegPat e.2.1 = p ∧ e.2.2.val = y) ∧
        p.Spells sx from exists_congr fun p => and_congr_left fun _ => mem_decode_edges]
  constructor
  · rintro ⟨i, e, ed, -, hi, hed, hsp, hy⟩
    have hx := ((ho.2 x es hes e).mp (List.mem_of_getElem? hi))
    obtain ⟨ed', hed', hx'⟩ := hx
    rw [hed] at hed'
    cases hed'
    exact ⟨_, ⟨ed, List.mem_of_getElem? hed, hx', rfl, hy⟩, hsp⟩
  · rintro ⟨p, ⟨ed, hed, hx, rfl, hy⟩, hsp⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hed
    have hku : k < 2 ^ UScalarTy.Usize.numBits := by
      have := kg.edges.property
      have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
      scalar_tac
    let e : Usize := Usize.ofNatCore k hku
    have hev : e.val = k := Usize.ofNatCore_val_eq hku
    have hme : e ∈ es.val := (ho.2 x es hes e).mpr ⟨_, by rw [hev]; exact List.getElem?_eq_getElem hk, hx⟩
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hme
    exact ⟨i, e, kg.edges.val[k], Nat.zero_le _, by rw [← hie]; exact List.getElem?_eq_getElem hi,
      by rw [hev]; exact List.getElem?_eq_getElem hk, hsp, hy⟩

/-- The outer loop of `follow`: the nodes that an edge spelling the part leads to from the nodes of
`from` from the index `i`. -/
theorem follow_outer_spec (hw : GraphWf kg) (hroom : kg.nodes.val + 2 ≤ Usize.max)
    {s : eval.heap.Seg} {sx : Segment} (hs : SegRep s sx) (outs : Slice (alloc.vec.Vec Usize))
    (ho : OutsRep kg outs.val) (fr : eval.query.table.IdSet) {F : Nat → Prop}
    (hfr : NodeSet kg fr F) {next : eval.query.table.IdSet} {Q : Nat → Prop}
    (hn : NodeSet kg next Q) (i : Usize) (hi : i.val ≤ fr.items.val.length) :
    eval.query.graph.KeyGraph.follow_loop0 kg outs fr s next i ⦃ r => NodeSet kg r (fun y =>
      Q y ∨ ∃ k x, i.val ≤ k ∧ fr.items.val[k]? = some x ∧
        ∃ p, (x.val, p, y) ∈ (decodeGraph kg).edges ∧ p.Spells sx) ⦄ := by
  unfold eval.query.graph.KeyGraph.follow_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.graph.KeyGraph × eval.query.table.IdSet × Usize) =>
      fr.items.val.length - q.2.2.val)
    (inv := fun q => q.1 = kg ∧ i.val ≤ q.2.2.val ∧ q.2.2.val ≤ fr.items.val.length ∧
      NodeSet kg q.2.1 (fun y => Q y ∨ ∃ k x, i.val ≤ k ∧ k < q.2.2.val ∧
        fr.items.val[k]? = some x ∧ ∃ p, (x.val, p, y) ∈ (decodeGraph kg).edges ∧ p.Spells sx))
  · rintro ⟨g1, nx, j⟩ ⟨hg1, hij, hjl, hset⟩
    simp only at hg1 hij hjl hset ⊢
    subst g1
    unfold eval.query.graph.KeyGraph.follow_loop0.body
    by_cases hc : j < alloc.vec.Vec.len fr.items
    · have hjl' : j.val < fr.items.val.length := by simpa using hc
      simp only [hc, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, fr.items.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hjl'⟩
      rw [vec_index_ok hx, bind_ok]
      have hxn : x.val < kg.nodes.val := by
        obtain ⟨ys, h1, h2, -⟩ := hfr
        apply h2
        rw [← h1.1]
        exact List.mem_map.mpr ⟨x, List.mem_of_getElem? hx, rfl⟩
      obtain ⟨es, hes⟩ : ∃ es, outs.val[x.val]? = some es :=
        ⟨_, List.getElem?_eq_getElem (by rw [ho.1]; exact hxn)⟩
      rw [slice_index_ok hes, bind_ok]
      have hesl : ∀ e ∈ es.val, e.val < kg.edges.val.length := by
        intro e he
        obtain ⟨ed, hed, -⟩ := (ho.2 x.val es hes e).mp he
        exact (List.getElem?_eq_some_iff.mp hed).1
      refine spec_bind (follow_inner_spec hw hroom hs es hesl hset 0#usize (by simp)) ?_
      rintro ⟨g2, nx2⟩ ⟨hg2, hset2⟩
      simp only at hg2 hset2
      subst g2
      simp only [uncurry]
      obtain ⟨j2, hj2, hj2v'⟩ := usize_add_ok (x := j) (y := 1#usize) (by scalar_tac)
      have hj2v : j2.val = j.val + 1 := by rw [hj2v']; simp
      rw [hj2, bind_ok, spec_ok]
      dsimp only
      refine ⟨⟨rfl, by omega, by omega, ?_⟩, by omega⟩
      obtain ⟨ys, h1, h2, h3⟩ := hset2
      refine ⟨ys, h1, h2, fun z => (h3 z).trans ?_⟩
      rw [hj2v]
      have hfx := outs_iff ho hes (sx := sx) z
      simp only [Nat.zero_le, true_and] at hfx
      simp only [show ((0#usize : Usize).val) = 0 from rfl, Nat.zero_le, true_and]
      rw [hfx]
      constructor
      · rintro ((hq | ⟨k, x', h1, h2, h3, h4⟩) | h)
        · exact Or.inl hq
        · exact Or.inr ⟨k, x', h1, by omega, h3, h4⟩
        · exact Or.inr ⟨j.val, x, hij, by omega, hx, h⟩
      · rintro (hq | ⟨k, x', h1, h2, h3, h4⟩)
        · exact Or.inl (Or.inl hq)
        · by_cases hkj : k = j.val
          · subst hkj
            rw [hx] at h3
            cases h3
            exact Or.inr h4
          · exact Or.inl (Or.inr ⟨k, x', h1, by omega, h3, h4⟩)
    · simp only [hc, ↓reduceIte, spec_ok]
      have hje : j.val = fr.items.val.length := by
        have : ¬ j.val < fr.items.val.length := by simpa using hc
        omega
      obtain ⟨ys, h1, h2, h3⟩ := hset
      refine ⟨ys, h1, h2, fun z => (h3 z).trans ?_⟩
      apply or_congr_right
      constructor
      · rintro ⟨k, x', h1, -, h3, h4⟩
        exact ⟨k, x', h1, h3, h4⟩
      · rintro ⟨k, x', h1, h3, h4⟩
        exact ⟨k, x', h1, by rw [hje]; exact (List.getElem?_eq_some_iff.mp h3).1, h3, h4⟩
  · refine ⟨rfl, le_refl _, hi, ?_⟩
    obtain ⟨ys, h1, h2, h3⟩ := hn
    refine ⟨ys, h1, h2, fun z => (h3 z).trans ?_⟩
    constructor
    · exact Or.inl
    · rintro (hq | ⟨k, x', h1, h2, -⟩)
      · exact hq
      · simp only at h2
        omega

/-- **`KeyGraph::follow`**: the nodes that an edge spelling the part leads to from a node of the
set. -/
theorem follow_spec (hw : GraphWf kg) (hroom : kg.nodes.val + 2 ≤ Usize.max)
    {s : eval.heap.Seg} {sx : Segment} (hs : SegRep s sx) (outs : Slice (alloc.vec.Vec Usize))
    (ho : OutsRep kg outs.val) (fr : eval.query.table.IdSet) {F : Nat → Prop}
    (hfr : NodeSet kg fr F) :
    eval.query.graph.KeyGraph.follow kg outs fr s ⦃ r => NodeSet kg r (fun y =>
      ∃ x, F x ∧ ∃ p, (x, p, y) ∈ (decodeGraph kg).edges ∧ p.Spells sx) ⦄ := by
  unfold eval.query.graph.KeyGraph.follow
  refine spec_bind idSet_new_spec ?_
  intro nx hnx
  have hn0 : NodeSet kg nx (fun _ => False) :=
    ⟨[], hnx, fun y hy => absurd hy List.not_mem_nil,
      fun y => ⟨fun h => absurd h List.not_mem_nil, fun h => h.elim⟩⟩
  refine spec_mono (follow_outer_spec hw hroom hs outs ho fr hfr hn0 0#usize (by simp)) ?_
  intro r hr
  obtain ⟨ys, h1, h2, h3⟩ := hr
  refine ⟨ys, h1, h2, fun z => (h3 z).trans ?_⟩
  obtain ⟨fs, hf1, -, hf3⟩ := hfr
  constructor
  · rintro (h | ⟨k, x, -, hk, p, he, hsp⟩)
    · exact h.elim
    · refine ⟨x.val, (hf3 _).mp ?_, p, he, hsp⟩
      rw [← hf1.1]
      exact List.mem_map.mpr ⟨x, List.mem_of_getElem? hk, rfl⟩
  · rintro ⟨x, hx, p, he, hsp⟩
    have hxm : x ∈ fs := (hf3 x).mpr hx
    rw [← hf1.1] at hxm
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hxm
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx'
    exact Or.inr ⟨k, x', Nat.zero_le _, by rw [← hkx]; exact List.getElem?_eq_getElem hk, p, he,
      hsp⟩

end Follow

/-! ## Start and ends -/

/-- The nodes of the graph reached from the start along a key. -/
def Reached (kg : eval.query.graph.KeyGraph) (κ : Key) (y : Nat) : Prop :=
  Walk (decodeGraph kg) 0 κ y ∧ y < kg.nodes.val

theorem reached_nil {kg : eval.query.graph.KeyGraph} (y : Nat) :
    Reached kg [] y ↔ y = 0 ∧ 0 < kg.nodes.val := by
  constructor
  · rintro ⟨hw, hy⟩
    generalize hk : ([] : Key) = k at hw
    cases hw with
    | nil => exact ⟨rfl, hy⟩
    | snoc _ _ _ => simp at hk
  · rintro ⟨rfl, h⟩
    exact ⟨.nil 0, h⟩

theorem reached_snoc {kg : eval.query.graph.KeyGraph} (hw : GraphWf kg) (κ : Key) (sx : Segment)
    (y : Nat) : Reached kg (κ ++ [sx]) y ↔
      ∃ x, Reached kg κ x ∧ ∃ p, (x, p, y) ∈ (decodeGraph kg).edges ∧ p.Spells sx := by
  unfold Reached
  rw [walk_snoc_iff]
  constructor
  · rintro ⟨⟨x, p, hwx, he, hsp⟩, -⟩
    obtain ⟨e, hem, hx, -, -⟩ := mem_decode_edges.mp he
    exact ⟨x, ⟨hwx, by rw [← hx]; exact (hw.1 e hem).1⟩, p, he, hsp⟩
  · rintro ⟨x, ⟨hwx, -⟩, p, he, hsp⟩
    obtain ⟨e, hem, -, -, hy⟩ := mem_decode_edges.mp he
    exact ⟨⟨x, p, hwx, he, hsp⟩, by rw [← hy]; exact (hw.1 e hem).2⟩

/-- **`KeyGraph::start`**: the nodes reached along the empty key. -/
theorem start_spec (kg : eval.query.graph.KeyGraph) (hroom : kg.nodes.val + 2 ≤ Usize.max) :
    eval.query.graph.KeyGraph.start kg ⦃ s => NodeSet kg s (Reached kg []) ⦄ := by
  unfold eval.query.graph.KeyGraph.start
  refine spec_bind idSet_new_spec ?_
  intro s0 hs0
  have hn0 : NodeSet kg s0 (fun _ => False) :=
    ⟨[], hs0, fun y hy => absurd hy List.not_mem_nil,
      fun y => ⟨fun h => absurd h List.not_mem_nil, fun h => h.elim⟩⟩
  by_cases hc : kg.nodes > 0#usize
  · have hpos : 0 < kg.nodes.val := by simpa using hc
    simp only [hc, ↓reduceIte]
    refine spec_bind (nodeSet_insert hn0 0#usize hpos hroom) ?_
    rintro ⟨a, s1⟩ hs1
    simp only [uncurry, spec_ok]
    obtain ⟨ys, h1, h2, h3⟩ := hs1
    refine ⟨ys, h1, h2, fun z => (h3 z).trans ?_⟩
    rw [reached_nil]
    simp [hpos]
  · have h0 : kg.nodes.val = 0 := by
      have : ¬ 0 < kg.nodes.val := by simpa using hc
      omega
    simp only [hc, ↓reduceIte, spec_ok]
    obtain ⟨ys, h1, h2, h3⟩ := hn0
    refine ⟨ys, h1, h2, fun z => (h3 z).trans ?_⟩
    rw [reached_nil, h0]
    simp

/-- **`KeyGraph::ends_in`**: a node of the set is an end. -/
theorem ends_in_spec (kg : eval.query.graph.KeyGraph) {at_ : eval.query.table.IdSet}
    {P : Nat → Prop} (h : NodeSet kg at_ P) :
    eval.query.graph.KeyGraph.ends_in kg at_ ⦃ b =>
      (b = true ↔ ∃ n ∈ kg.ends.val, P n.val) ⦄ := by
  obtain ⟨ys, hrep, -, hiff⟩ := h
  unfold eval.query.graph.KeyGraph.ends_in eval.query.graph.KeyGraph.ends_in_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => (if q.1 then 0 else 1) + (kg.ends.val.length - q.2.val))
    (inv := fun q => q.2.val ≤ kg.ends.val.length ∧
      (q.1 = true ↔ ∃ k n, k < q.2.val ∧ kg.ends.val[k]? = some n ∧ P n.val))
  · rintro ⟨found, k⟩ ⟨hk, hf⟩
    simp only at hk hf ⊢
    unfold eval.query.graph.KeyGraph.ends_in_loop.body
    by_cases hfd : found = true
    · simp only [hfd, ↓reduceIte, spec_ok]
      obtain ⟨k', n, -, hn, hp⟩ := hf.mp hfd
      simp only [true_iff]
      exact ⟨n, List.mem_of_getElem? hn, hp⟩
    · have hfd' : found = false := by simpa using hfd
      subst hfd'
      have hnone : ¬ ∃ k' n, k' < k.val ∧ kg.ends.val[k']? = some n ∧ P n.val :=
        fun h => absurd (hf.mpr h) (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hc : k < alloc.vec.Vec.len kg.ends
      · have hkl : k.val < kg.ends.val.length := by simpa using hc
        simp only [hc, ↓reduceIte]
        obtain ⟨n, hn⟩ : ∃ n, kg.ends.val[k.val]? = some n := ⟨_, List.getElem?_eq_getElem hkl⟩
        rw [vec_index_ok hn, bind_ok]
        refine spec_bind (idSet_contains_spec hrep n) ?_
        intro b hb
        obtain ⟨k2, hk2, hk2v'⟩ := usize_add_ok (x := k) (y := 1#usize) (by scalar_tac)
        have hk2v : k2.val = k.val + 1 := by rw [hk2v']; simp
        rw [hk2, bind_ok, spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · rw [hb, decide_eq_true_iff, hiff, hk2v]
          constructor
          · intro hp; exact ⟨k.val, n, by omega, hn, hp⟩
          · rintro ⟨k', n', hk', hn', hp⟩
            by_cases hkk : k' = k.val
            · subst hkk; rw [hn] at hn'; cases hn'; exact hp
            · exact absurd ⟨k', n', by omega, hn', hp⟩ hnone
        · split <;> omega
      · simp only [hc, ↓reduceIte, spec_ok]
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro n hn hp
        obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hn
        have hkl : k.val = kg.ends.val.length := by
          have : ¬ k.val < kg.ends.val.length := by simpa using hc
          omega
        exact hnone ⟨k', _, by omega, List.getElem?_eq_getElem hk', hp⟩
  · exact ⟨by simp, by simp⟩

/-! ## `Spelling` -/

/-- A spelling of the graph `kg`: its out-edges, and for each path held (`m`, each with the position
of its set) the nodes reached along its key. -/
structure SpellRep (heap : eval.heap.Heap) (kg : eval.query.graph.KeyGraph)
    (sp : eval.query.graph.Spelling) (m : List (Usize × Usize)) : Prop where
  graph : sp.graph = kg
  outs : OutsRep kg sp.outs.val
  ix : IxMap sp.index m
  root : (0#usize, 0#usize) ∈ m
  held : ∀ q ∈ m, ∃ κ st, PathRep heap q.1.val κ ∧ sp.sets.val[q.2.val]? = some st ∧
    NodeSet kg st (Reached kg κ)
  len : sp.sets.val.length = m.length

section Spelling

variable {heap : eval.heap.Heap} {kg : eval.query.graph.KeyGraph}
  {sp : eval.query.graph.Spelling} {m : List (Usize × Usize)}

/-- The paths held are paths of the heap, each once. -/
theorem SpellRep.length_le (h : SpellRep heap kg sp m) : m.length ≤ heap.cells.val.length := by
  have hn : (m.map fun q => q.1.val).Nodup := by
    have := h.ix.nodup
    rw [show (m.map fun q => q.1.val) = (m.map (·.1)).map (·.val) by simp [List.map_map,
      Function.comp_def]]
    exact this.map (fun a b e => UScalar.eq_of_val_eq e)
  have hsub : (m.map fun q => q.1.val) ⊆ List.range heap.cells.val.length := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    obtain ⟨κ, -, hκ, -⟩ := h.held q hq
    exact List.mem_range.mpr hκ.lt
  have := (hn.subperm hsub).length_le
  simpa using this

/-- **`Spelling::new`**: the empty path, with the start. -/
theorem spelling_new_spec {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    (hwg : GraphWf kg) (hroom : kg.nodes.val + 2 ≤ Usize.max) :
    eval.query.graph.Spelling.new kg ⦃ sp => SpellRep heap kg sp [(0#usize, 0#usize)] ⦄ := by
  unfold eval.query.graph.Spelling.new
  refine spec_bind ix_new_map ?_
  intro ix hix
  refine spec_bind (ix_insert_map hix 0#usize 0#usize (by simp) (by simp; scalar_tac)) ?_
  rintro ⟨a, ix1⟩ ⟨-, hix1⟩
  simp only [List.nil_append] at hix1
  simp only [uncurry]
  refine spec_bind (start_spec kg hroom) ?_
  intro st hst
  refine spec_bind (out_edges_spec kg hwg) ?_
  intro outs houts
  obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec
    (alloc.vec.Vec.new eval.query.table.IdSet) st (by simp; scalar_tac))
  rw [hv, bind_ok, spec_ok]
  refine ⟨rfl, houts, hix1, List.mem_singleton_self _, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    refine ⟨[], st, PathRep.nil hw.1, ?_, hst⟩
    show v.val[0]? = some st
    rw [hvv]
    rfl
  · show v.val.length = 1
    rw [hvv]
    rfl

/-- **The loop of `Spelling::at`**: from the nearest path above that the spelling holds, down the
way to the path, the set of each path on the way, from the set of the path above it. -/
theorem at_loop_spec (hwg : GraphWf kg) (hroom : kg.nodes.val + 2 ≤ Usize.max ∧
      heap.cells.val.length + 2 ≤ Usize.max)
    (steps : alloc.vec.Vec (Usize × Usize × eval.heap.Seg)) {κ : Key}
    (hway : WayRep heap κ steps.val) (h1 : SpellRep heap kg sp m)
    (hnot : ∀ st ∈ steps.val, st.1 ∉ m.map (·.1)) {k0 p0 : Usize} (hat : (p0, k0) ∈ m)
    (hp0 : PathRep heap p0.val (κ.take (κ.length - steps.val.length))) :
    eval.query.graph.Spelling.at_loop sp.graph sp.outs sp.index sp.sets k0 steps
      (alloc.vec.Vec.len steps) ⦃ r =>
        ∃ m', m <+: m' ∧ SpellRep heap kg { sp with index := r.1, sets := r.2.1 } m' ∧
          ∃ p, (p, r.2.2) ∈ m' ∧ PathRep heap p.val κ ⦄ := by
  have hg := h1.graph
  subst hg
  unfold eval.query.graph.Spelling.at_loop
  have hsl : steps.val.length ≤ κ.length := hway.1
  apply loop.spec_decr_nat
    (measure := fun (s : eval.paths.PathIndex × alloc.vec.Vec eval.query.table.IdSet × Usize ×
      Usize) => s.2.2.2.val)
    (inv := fun s => s.2.2.2.val ≤ steps.val.length ∧
      ∃ m', m <+: m' ∧ SpellRep heap sp.graph { sp with index := s.1, sets := s.2.1 } m' ∧
        (∃ p, (p, s.2.2.1) ∈ m' ∧ PathRep heap p.val (κ.take (κ.length - s.2.2.2.val))) ∧
        ∀ (j : Nat) st, j < s.2.2.2.val → steps.val[j]? = some st → st.1 ∉ m'.map (·.1))
  · rintro ⟨pi, sets, k, i⟩ ⟨hi, m', hpre, hrep, ⟨pa, hpa, hpak⟩, hfree⟩
    simp only at hi hpa hpak hfree ⊢
    unfold eval.query.graph.Spelling.at_loop.body
    by_cases hc : i > 0#usize
    · have hi0 : 0 < i.val := by simpa using hc
      simp only [hc, ↓reduceIte]
      obtain ⟨i2, hi2, hi2v⟩ := usize_sub_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi2, bind_ok]
      have hi2l : i2.val < steps.val.length := by rw [hi2v]; simp; omega
      obtain ⟨⟨p, before, sg⟩, hst⟩ : ∃ st, steps.val[i2.val]? = some st :=
        ⟨_, List.getElem?_eq_getElem hi2l⟩
      rw [vec_index_ok hst, bind_ok]
      simp only [uncurry]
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
      have hml := hrep.length_le
      -- the set of the path above
      obtain ⟨κa, sta, hκa, hsta, hNa⟩ := hrep.held _ hpa
      obtain rfl := given_pathRep_functional hpak hκa
      rw [vec_index_ok hsta, bind_ok]
      have houts : OutsRep sp.graph (alloc.vec.Vec.deref sp.outs).val := by
        simpa [alloc.vec.Vec.deref] using hrep.outs
      refine spec_bind (follow_spec hwg hroom.1 hsg _ houts sta hNa) ?_
      intro next hnext
      have hlen : sets.val.length = m'.length := hrep.len
      have hroomix : m'.length + 1 ≤ Usize.max := by omega
      obtain ⟨⟨added2, pi1⟩, hins, -, hix⟩ :=
        spec_imp_exists (ix_insert_map hrep.ix p (alloc.vec.Vec.len sets) hpnot hroomix)
      rw [hins, bind_ok]
      simp only [uncurry]
      obtain ⟨v2, hv2, hv2v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec sets next
        (by rw [hlen]; omega))
      rw [hv2, bind_ok, spec_ok]
      dsimp only
      refine ⟨⟨by rw [hi2v]; simp; omega, m' ++ [(p, alloc.vec.Vec.len sets)],
        hpre.trans (List.prefix_append _ _), ?_, ⟨p, ?_, ?_⟩, ?_⟩, by rw [hi2v]; simp; omega⟩
      · refine ⟨hrep.graph, hrep.outs, hix, List.mem_append_left _ hrep.root, ?_, ?_⟩
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · obtain ⟨κq, stq, hκq, hstq, hNq⟩ := hrep.held q hq
            refine ⟨κq, stq, hκq, ?_, hNq⟩
            show v2.val[q.2.val]? = some stq
            rw [hv2v, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hstq).1]
            exact hstq
          · simp only [List.mem_singleton] at hq
            subst hq
            refine ⟨_, next, hpk, ?_, ?_⟩
            · show v2.val[(alloc.vec.Vec.len sets).val]? = some next
              rw [hv2v]
              simp
            · obtain ⟨ys, h1, h2, h3⟩ := hnext
              refine ⟨ys, h1, h2, fun z => (h3 z).trans ?_⟩
              rw [reached_snoc hwg]
        · show v2.val.length = (m' ++ [(p, alloc.vec.Vec.len sets)]).length
          rw [hv2v]
          simp [hlen]
      · simp
      · show PathRep heap p.val (κ.take (κ.length - i2.val))
        rw [hkey]; exact hpk
      · intro j st hj hjs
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
      exact ⟨m', hpre, hrep, pa, hpa, hpak⟩
  · refine ⟨by simp, m, List.prefix_refl _, h1, ⟨p0, hat, ?_⟩, ?_⟩
    · simpa using hp0
    · intro j st _ hjs
      exact hnot st (List.mem_of_getElem? hjs)

/-- **`Spelling::at`**: the position of the set of the nodes reached along the key of the path. -/
theorem at_spec {nodes : List ir.program.Node} (hw : WfHeap nodes heap) (hwg : GraphWf kg)
    (hroom : kg.nodes.val + 2 ≤ Usize.max ∧ heap.cells.val.length + 2 ≤ Usize.max)
    (h : SpellRep heap kg sp m) (path : Usize) {κ : Key} (hp : PathRep heap path.val κ) :
    eval.query.graph.Spelling.at sp heap path ⦃ r =>
      ∃ m', m <+: m' ∧ SpellRep heap kg r.2 m' ∧ ∃ st, r.2.sets.val[r.1.val]? = some st ∧
        NodeSet kg st (Reached kg κ) ⦄ := by
  unfold eval.query.graph.Spelling.at
  refine spec_bind (known_above_spec_of hw (fun p => p ∈ m.map (·.1)) (fun p v => (p, v) ∈ m)
    (ix_get_map h.ix) (List.mem_map.mpr ⟨_, h.root, rfl⟩) path κ hp) ?_
  rintro ⟨k, steps⟩ ⟨hway, hnot, p0, hp0, hpr0, -⟩
  simp only [uncurry]
  refine spec_bind (at_loop_spec hwg hroom steps hway h hnot hp0 hpr0) ?_
  rintro ⟨pi, sets, k1⟩ ⟨m', hpre, hrep, p, hpm, hpk⟩
  simp only [uncurry, spec_ok]
  refine ⟨m', hpre, hrep, ?_⟩
  obtain ⟨κ', st, hκ', hst, hN⟩ := hrep.held _ hpm
  obtain rfl := given_pathRep_functional hpk hκ'
  exact ⟨st, hst, hN⟩

/-- **`Spelling::spells`**: the graph spells the key of the path. -/
theorem spelling_spells_spec {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    (hwg : GraphWf kg)
    (hroom : kg.nodes.val + 2 ≤ Usize.max ∧ heap.cells.val.length + 2 ≤ Usize.max)
    (h : SpellRep heap kg sp m) (path : Usize) {κ : Key} (hp : PathRep heap path.val κ) :
    eval.query.graph.Spelling.spells sp heap path ⦃ r =>
      (∃ m', m <+: m' ∧ SpellRep heap kg r.2 m') ∧
        (r.1 = true ↔ (decodeGraph kg).Spells κ) ⦄ := by
  unfold eval.query.graph.Spelling.spells
  refine spec_bind (at_spec hw hwg hroom h path hp) ?_
  rintro ⟨k, sp1⟩ ⟨m', hpre, hrep, st, hst, hN⟩
  simp only [uncurry]
  rw [vec_index_ok hst, bind_ok]
  rw [hrep.graph]
  refine spec_bind (ends_in_spec kg hN) ?_
  intro b hb
  rw [spec_ok]
  refine ⟨⟨m', hpre, hrep⟩, ?_⟩
  rw [hb, spells_iff_walk]
  constructor
  · rintro ⟨n, hn, hw', -⟩
    exact ⟨n.val, hw', by simp only [decodeGraph, List.mem_map]; exact ⟨n, hn, rfl⟩⟩
  · rintro ⟨z, hwz, hz⟩
    simp only [decodeGraph, List.mem_map] at hz
    obtain ⟨n, hn, rfl⟩ := hz
    exact ⟨n, hn, hwz, hwg.2 n hn⟩

end Spelling

section Chain

variable {heap : eval.heap.Heap} {b : eval.query.graph.GraphBuilder}
  {m : List (Usize × Usize)} {c : Nat}

/-- A key ends with a part exactly when it is a key the part's pattern follows. -/
theorem matches_segment_iff {κ k : Key} {x : Segment} :
    Key.Matches (κ ++ [x]) k ↔
      ∃ w s, k = w ++ [s] ∧ Key.Matches κ w ∧ (SegPat.ofSegment x).Spells s := by
  constructor
  · intro hm
    obtain ⟨w, s, rfl, hw, hs⟩ := Lemma.Ir.QueryDepthW.Rank.RKP.matches_snoc hm
    exact ⟨w, s, rfl, hw, (SegPat.ofSegment_spells _ _).mpr hs⟩
  · rintro ⟨w, s, rfl, hw, hs⟩
    exact matches_snoc hw ((SegPat.ofSegment_spells x s).mp hs)

/-- **`chain`**: the chain of a key that is not empty to the end node; the builder spells the keys
it spelled and those that the key matches. -/
theorem chain_spec {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    (h : TrieRep heap b m c) (path : Usize) {κ : Key} (hp : PathRep heap path.val κ)
    (hne : κ ≠ []) (hroom : heap.cells.val.length + c + 4 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.chain b heap path ⦃ r =>
      ∃ m', m <+: m' ∧ TrieRep heap r m' (c + 1) ∧
        ∀ k, EndLang heap r m' k ↔ EndLang heap b m k ∨ Key.Matches κ k ⦄ := by
  generalize hi : path.val = i at hp
  cases hp with
  | nil _ => exact absurd rfl hne
  | @push _ p s κ0 g hc hp0 hs =>
    subst hi
    unfold eval.query.graph.GraphBuilder.chain
    rw [HeapSpec.vec_index_ok hc]
    simp only [bind_ok]
    refine spec_bind (after_spec hw h p hp0 hroom) ?_
    rintro ⟨nd, b1⟩ ⟨m', hpre, h1, hl1, hlang1, hmem⟩
    have hm' : m' ≠ [] := List.ne_nil_of_mem hmem
    refine spec_bind (end_node_spec h1 hm' (by omega)) ?_
    rintro ⟨e, b2⟩ ⟨h2, hl2, hlang2⟩
    refine spec_bind (of_segment_spec hs) ?_
    intro sp hsp
    refine spec_bind (end_edge_spec h2 hl2 ⟨_, hmem, rfl⟩ sp (by omega)) ?_
    rintro ⟨added, b3⟩ ⟨h3, -, hlang3⟩
    show (ok b3 : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨m', hpre, h3, fun k => ?_⟩
    rw [hlang3 k, hlang2 k, hlang1 k, matches_segment_iff, hsp]
    apply or_congr_right
    constructor
    · rintro ⟨q, hq, hqn, κ', w, s', hk, hkw, hw', hs'⟩
      have : q = (p, nd) := h1.apart q hq _ hmem (UScalar.eq_of_val_eq hqn)
      subst this
      obtain rfl := given_pathRep_functional hp0 hk
      exact ⟨w, s', hkw, hw', hs'⟩
    · rintro ⟨w, s', hkw, hw', hs'⟩
      exact ⟨_, hmem, rfl, κ0, w, s', hp0, hkw, hw', hs'⟩

end Chain

section Entries

variable {heap : eval.heap.Heap} {kg : eval.query.graph.KeyGraph}

/-- The keys of the first `i` entries of the request that the graph spells. -/
def EntryKeys (heap : eval.heap.Heap) (rq : eval.request.Request) (kg : eval.query.graph.KeyGraph)
    (i : Nat) (k : Key) : Prop :=
  ∃ j < i, ∃ e, rq.entries.val[j]? = some e ∧ PathRep heap e.1.val k ∧ (decodeGraph kg).Spells k

theorem entryKeys_zero {rq : eval.request.Request} (k : Key) : ¬ EntryKeys heap rq kg 0 k := by
  rintro ⟨j, hj, -⟩
  omega

theorem entryKeys_succ {rq : eval.request.Request} {i : Nat} {e : Usize × Usize} {κ : Key}
    (he : rq.entries.val[i]? = some e) (hp : PathRep heap e.1.val κ) (k : Key) :
    EntryKeys heap rq kg (i + 1) k ↔
      EntryKeys heap rq kg i k ∨ (k = κ ∧ (decodeGraph kg).Spells κ) := by
  constructor
  · rintro ⟨j, hj, e', he', hp', hs⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact Or.inl ⟨j, hj, e', he', hp', hs⟩
    · rw [he] at he'
      cases he'
      obtain rfl := given_pathRep_functional hp' hp
      exact Or.inr ⟨rfl, hs⟩
  · rintro (⟨j, hj, e', he', hp', hs⟩ | ⟨rfl, hs⟩)
    · exact ⟨j, by omega, e', he', hp', hs⟩
    · exact ⟨i, by omega, e, he, hp, hs⟩

/-- A key of an entry of the request is a key the request supplies. -/
theorem req_of_entry {rq : eval.request.Request} {f : Key → Option ReqVal}
    (hr : RequestRep heap rq f) {j : Nat} {e : Usize × Usize} {κ : Key}
    (he : rq.entries.val[j]? = some e) (hp : PathRep heap e.1.val κ) : f κ ≠ none := by
  classical
  have hex : ∃ j, ∃ e : Usize × Usize, rq.entries.val[j]? = some e ∧ PathRep heap e.1.val κ :=
    ⟨j, e, he, hp⟩
  obtain ⟨e0, he0, hp0⟩ := Nat.find_spec hex
  obtain ⟨κ0, x, hκ0, hx⟩ := hr.1 e0 (List.mem_of_getElem? he0)
  obtain rfl := given_pathRep_functional hκ0 hp0
  have hf : f κ0 = some x := (hr.2.1 κ0 x).mpr ⟨Nat.find hex, e0, he0, hp0,
    fun j' e' hj' he' hp' => Nat.find_min hex hj' ⟨e', he', hp'⟩, hx⟩
  rw [hf]
  simp

/-- All the entries: the keys that the request supplies and the graph spells. -/
theorem entryKeys_all {rq : eval.request.Request} {f : Key → Option ReqVal}
    (hr : RequestRep heap rq f) (k : Key) :
    EntryKeys heap rq kg rq.entries.val.length k ↔ f k ≠ none ∧ (decodeGraph kg).Spells k := by
  constructor
  · rintro ⟨j, -, e, he, hp, hs⟩
    exact ⟨req_of_entry hr he hp, hs⟩
  · rintro ⟨hf, hs⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hf
    obtain ⟨i, e, he, hp, -, -⟩ := (hr.2.1 k x).mp hx
    exact ⟨i, (List.getElem?_eq_some_iff.mp he).1, e, he, hp, hs⟩

/-- **`first_entry_is`**: the entry `i` of the request is the first with its key `k`. The panic (no
first entry) is excluded by an entry `i` of the key `k`. -/
theorem first_entry_is_spec {ctx : eval.context.Ctx} {f : Key → Option ReqVal}
    (hr : RequestRep heap ctx.request f) (k i : Usize)
    (hi : ∃ e, ctx.request.entries.val[i.val]? = some e ∧ e.1 = k) :
    eval.query.graph.first_entry_is ctx k i ⦃ b =>
      (b = true ↔ ∀ j < i.val, ∀ e, ctx.request.entries.val[j]? = some e → e.1 ≠ k) ⦄ := by
  unfold eval.query.graph.first_entry_is
  refine spec_bind (given_first_entry ctx.request k) ?_
  intro o ho
  rw [hr.2.2 k.val] at ho
  obtain ⟨e, he, hek⟩ := hi
  have hsome : (ctx.request.entries.val.findIdx? fun e => e.1.val == k.val).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨e, List.mem_of_getElem? he, by simp [hek]⟩
  cases o with
  | none => simp at ho; rw [← ho] at hsome; simp at hsome
  | some j =>
    simp only [Option.map_some] at ho
    rw [eq_comm, List.findIdx?_eq_some_iff_getElem] at ho
    obtain ⟨hjl, hjk, hbefore⟩ := ho
    rw [spec_ok]
    simp only [decide_eq_true_eq]
    constructor
    · rintro rfl j' hj' e' he' heq
      have := hbefore j' hj'
      rw [List.getElem?_eq_some_iff] at he'
      obtain ⟨hj'l, rfl⟩ := he'
      simp [heq] at this
    · intro h
      apply UScalar.eq_of_val_eq
      rcases Nat.lt_trichotomy j.val i.val with hlt | heq | hgt
      · exfalso
        refine h j.val hlt _ (List.getElem?_eq_getElem hjl) (UScalar.eq_of_val_eq ?_)
        simpa using hjk
      · exact heq
      · have := hbefore i.val hgt
        rw [List.getElem?_eq_some_iff] at he
        obtain ⟨hil, rfl⟩ := he
        simp [hek] at this

/-- The keys of the first `i` entries of a request: the ids of their paths. -/
noncomputable def entryIds (rq : eval.request.Request) (i : Nat) : Finset Nat :=
  ((rq.entries.val.take i).map (·.1.val)).toFinset

theorem entryIds_le {heap : eval.heap.Heap} {rq : eval.request.Request} {f : Key → Option ReqVal}
    (hr : RequestRep heap rq f) (i : Nat) : (entryIds rq i).card ≤ heap.cells.val.length := by
  rw [← Finset.card_range heap.cells.val.length]
  refine Finset.card_le_card fun x hx => ?_
  simp only [entryIds, List.mem_toFinset, List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  obtain ⟨k, -, h, -⟩ := hr.1 e (List.mem_of_mem_take he)
  exact Finset.mem_range.mpr h.lt

theorem entryIds_succ {rq : eval.request.Request} {i : Nat} {e : Usize × Usize}
    (he : rq.entries.val[i]? = some e) : entryIds rq (i + 1) = insert e.1.val (entryIds rq i) := by
  ext x
  simp [entryIds, List.take_add_one, he]

/-- **`known_entry`**: the key of the entry `i` joins the builder when it is the first entry of that
key and the graph spells it. -/
theorem known_entry_spec {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    {ctx : eval.context.Ctx} {f : Key → Option ReqVal} (hr : RequestRep heap ctx.request f)
    (hz : ∀ κ, f κ ≠ none → Segment.position 0 ∉ κ ∧ κ ≠ []) (hwg : GraphWf kg)
    {b : eval.query.graph.GraphBuilder} {mb : List (Usize × Usize)} {cb : Nat}
    (hb : TrieRep heap b mb cb) {sp : eval.query.graph.Spelling} {ms : List (Usize × Usize)}
    (hs : SpellRep heap kg sp ms) (i : Usize) (hi : i.val < ctx.request.entries.val.length)
    (hroom : kg.nodes.val + 2 ≤ Usize.max ∧ heap.cells.val.length + cb + 4 ≤ Usize.max)
    {E : Key → Prop} (hinv : ∀ k, EndLang heap b mb k ↔ E k ∨ EntryKeys heap ctx.request kg i.val k) :
    eval.query.graph.known_entry ctx heap b sp i ⦃ r =>
      ∃ mb' cb', TrieRep heap r.1 mb' cb' ∧
        cb' + (entryIds ctx.request i.val).card ≤ cb + (entryIds ctx.request (i.val + 1)).card ∧
        (∃ ms', ms <+: ms' ∧ SpellRep heap kg r.2 ms') ∧
        ∀ k, EndLang heap r.1 mb' k ↔ E k ∨ EntryKeys heap ctx.request kg (i.val + 1) k ⦄ := by
  unfold eval.query.graph.known_entry
  obtain ⟨⟨kid, vid⟩, he⟩ : ∃ e, ctx.request.entries.val[i.val]? = some e :=
    ⟨_, List.getElem?_eq_getElem hi⟩
  rw [vec_index_ok he, bind_ok]
  simp only [uncurry]
  obtain ⟨κ, x, hp, -⟩ := hr.1 _ (List.mem_of_getElem? he)
  simp only at hp
  have hsucc := entryKeys_succ (kg := kg) he hp
  have hids := entryIds_succ he
  have hmono : (entryIds ctx.request i.val).card ≤ (entryIds ctx.request (i.val + 1)).card := by
    rw [hids]; exact Finset.card_le_card (Finset.subset_insert _ _)
  refine spec_bind (first_entry_is_spec hr kid i ⟨_, he, rfl⟩) ?_
  intro bf hbf
  cases bf with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    have hdup : ∃ j < i.val, ∃ e, ctx.request.entries.val[j]? = some e ∧ e.1 = kid := by
      by_contra hn
      push Not at hn
      exact absurd (hbf.mpr fun j hj e he' => hn j hj e he') (by simp)
    obtain ⟨j, hj, e', he', hek⟩ := hdup
    refine ⟨mb, cb, hb, by omega, ⟨ms, List.prefix_refl _, hs⟩, fun k => ?_⟩
    rw [hinv k, hsucc k]
    apply or_congr_right
    constructor
    · exact Or.inl
    · rintro (h | ⟨rfl, hsp⟩)
      · exact h
      · exact ⟨j, hj, e', he', by rw [hek]; exact hp, hsp⟩
  | true =>
    simp only [↓reduceIte]
    have hml := hs.length_le
    refine spec_bind (spelling_spells_spec hw hwg ⟨hroom.1, by omega⟩ hs kid hp) ?_
    rintro ⟨sb, sp1⟩ ⟨⟨ms', hpre, hs'⟩, hsb⟩
    simp only [uncurry]
    cases sb with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨mb, cb, hb, by omega, ⟨ms', hpre, hs'⟩, fun k => ?_⟩
      rw [hinv k, hsucc k]
      apply or_congr_right
      constructor
      · exact Or.inl
      · rintro (h | ⟨-, hsp⟩)
        · exact h
        · exact absurd (hsb.mpr hsp) (by simp)
    | true =>
      simp only [↓reduceIte]
      have hsp : (decodeGraph kg).Spells κ := hsb.mp rfl
      obtain ⟨hz0, hne⟩ := hz κ (req_of_entry hr he hp)
      refine spec_bind (chain_spec hw hb kid hp hne (by omega)) ?_
      rintro b1 ⟨mb', -, hb1, hl1⟩
      rw [spec_ok]
      have hnew : kid.val ∉ entryIds ctx.request i.val := by
        intro hx
        simp only [entryIds, List.mem_toFinset, List.mem_map] at hx
        obtain ⟨e, hm, hek⟩ := hx
        obtain ⟨j, hj, hje⟩ := List.mem_take_iff_getElem.mp hm
        exact hbf.mp rfl j (by omega) e (by rw [← hje]; exact List.getElem?_eq_getElem _)
          (UScalar.eq_of_val_eq hek)
      refine ⟨mb', cb + 1, hb1, by rw [hids, Finset.card_insert_of_notMem hnew]; omega, ⟨ms', hpre, hs'⟩, fun k => ?_⟩
      rw [hl1 k, hinv k, hsucc k]
      have hm : Key.Matches κ k ↔ k = κ :=
        ⟨Key.eq_of_matches hz0, by rintro rfl; exact Lemma.Ir.QueryFinitePattern.finP_matches_self hz0⟩
      rw [hm]
      constructor
      · rintro ((h | h) | rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨rfl, hsp⟩)
      · rintro (h | h | ⟨rfl, -⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr rfl

/-- **`known_entries`**: the keys that the request supplies and the graph spells join the builder,
one per key at most. -/
theorem known_entries_lang {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    {ctx : eval.context.Ctx} {f : Key → Option ReqVal} (hr : RequestRep heap ctx.request f)
    (hz : ∀ κ, f κ ≠ none → Segment.position 0 ∉ κ ∧ κ ≠ []) (hwg : GraphWf kg)
    {b : eval.query.graph.GraphBuilder} {m : List (Usize × Usize)} {cnt : Nat}
    (hb : TrieRep heap b m cnt)
    (hroom : kg.nodes.val + 2 ≤ Usize.max ∧
      2 * heap.cells.val.length + cnt + 4 ≤ Usize.max) :
    eval.query.graph.known_entries ctx heap b kg ⦃ b' =>
      ∃ m' cnt', TrieRep heap b' m' cnt' ∧ cnt' ≤ cnt + heap.cells.val.length ∧
        ∀ k, EndLang heap b' m' k ↔ EndLang heap b m k ∨ (f k ≠ none ∧ (decodeGraph kg).Spells k) ⦄ := by
  unfold eval.query.graph.known_entries
  refine spec_bind (spelling_new_spec (heap := heap) hw hwg hroom.1) ?_
  intro sp0 hsp0
  obtain ⟨p, a, t, rq⟩ := ctx
  simp only at hr hroom ⊢
  unfold eval.query.graph.known_entries_loop
  apply loop.spec_decr_nat
    (measure := fun (s : eval.query.graph.GraphBuilder × eval.query.graph.Spelling × Usize) =>
      rq.entries.val.length - s.2.2.val)
    (inv := fun s => s.2.2.val ≤ rq.entries.val.length ∧ ∃ mi ci, TrieRep heap s.1 mi ci ∧
      ci ≤ cnt + (entryIds rq s.2.2.val).card ∧ (∃ ms, SpellRep heap kg s.2.1 ms) ∧
      ∀ k, EndLang heap s.1 mi k ↔ EndLang heap b m k ∨ EntryKeys heap rq kg s.2.2.val k)
  · rintro ⟨bi, spi, i⟩ ⟨hi, mi, ci, hbi, hci, ⟨ms, hspi⟩, hlang⟩
    simp only at hi hbi hci hspi hlang ⊢
    have hids := entryIds_le hr i.val
    unfold eval.query.graph.known_entries_loop.body
    by_cases hc : i < alloc.vec.Vec.len rq.entries
    · have hil : i.val < rq.entries.val.length := by simpa using hc
      simp only [hc, ↓reduceIte]
      refine spec_bind (known_entry_spec
        (ctx := { program := p, annotations := a, tables := t, request := rq })
        hw hr hz hwg hbi hspi i hil ⟨hroom.1, by omega⟩ hlang) ?_
      rintro ⟨b1, sp1⟩ ⟨mb', cb', hb1, hcb, ⟨ms', -, hs1⟩, hl1⟩
      simp only [uncurry]
      obtain ⟨i2, hi2, hi2v'⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hi2v : i2.val = i.val + 1 := by rw [hi2v']; simp
      rw [hi2, bind_ok, spec_ok]
      dsimp only at hcb ⊢
      refine ⟨⟨by omega, mb', cb', hb1, by rw [hi2v]; omega, ⟨ms', hs1⟩, by rw [hi2v]; exact hl1⟩, by omega⟩
    · simp only [hc, ↓reduceIte, spec_ok]
      have hie : i.val = rq.entries.val.length := by
        have : ¬ i.val < rq.entries.val.length := by simpa using hc
        omega
      refine ⟨mi, ci, hbi, by omega, fun k => ?_⟩
      rw [hlang k, hie, entryKeys_all hr]
  · refine ⟨by simp, m, cnt, hb, by simp [entryIds], ⟨_, hsp0⟩, fun k => ?_⟩
    simp only
    have := entryKeys_zero (heap := heap) (rq := rq) (kg := kg) k
    tauto

end Entries

end Lemma.Link.QueryGraph
