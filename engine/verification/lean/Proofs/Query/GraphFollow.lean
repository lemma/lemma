module
public import Proofs.Query.GraphTrie
public import Proofs.Heap.Slots
public import Proofs.Query.RustIdSet
public import Proofs.QueryStepFacts
public import Proofs.QueryBasic


/-! Edges and node sets used when spelling a key of the request. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.PathsSpec
  Lemma.Link.QueryTable
open plan.occurrences.Direct.Insts
/-! ## The out-edges -/

/-- The out-edges of each node of a graph: the indices of the edges that leave it. -/
def OutsRep (g : eval.query.graph.KeyGraph) (outs : List (alloc.vec.Vec Usize)) : Prop :=
  outs.length = g.nodes.val ∧ ∀ n es, outs[n]? = some es → ∀ e : Usize,
    e ∈ es.val ↔ ∃ ed, g.edges.val[e.val]? = some ed ∧ ed.1.val = n

theorem out_edges_loop0_spec (g : eval.query.graph.KeyGraph) (outs : alloc.vec.Vec (alloc.vec.Vec Usize))
    (n : Usize) (h : outs.val = List.replicate n.val (alloc.vec.Vec.new Usize))
    (hn : n.val ≤ g.nodes.val) :
    eval.query.graph.KeyGraph.try_out_edges_loop0 g.nodes outs n ⦃ r =>
      r.val = List.replicate g.nodes.val (alloc.vec.Vec.new Usize) ⦄ := by
  unfold eval.query.graph.KeyGraph.try_out_edges_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec (alloc.vec.Vec Usize) × Usize) => g.nodes.val - s.2.val)
    (inv := fun s => s.1.val = List.replicate s.2.val (alloc.vec.Vec.new Usize) ∧
      s.2.val ≤ g.nodes.val)
  · rintro ⟨o, i⟩ ⟨ho, hi⟩
    simp only at ho hi ⊢
    unfold eval.query.graph.KeyGraph.try_out_edges_loop0.body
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
      exact ho
  · exact ⟨h, hn⟩

theorem out_edges_loop1_spec (g : eval.query.graph.KeyGraph) (hw : GraphWf g)
    (outs : alloc.vec.Vec (alloc.vec.Vec Usize)) (e : Usize) (he : e.val ≤ g.edges.val.length)
    (h : outs.val.length = g.nodes.val ∧ ∀ n es, outs.val[n]? = some es →
      es.val.length ≤ e.val ∧ ∀ x : Usize,
        x ∈ es.val ↔ x.val < e.val ∧ ∃ ed, g.edges.val[x.val]? = some ed ∧ ed.1.val = n) :
    eval.query.graph.KeyGraph.try_out_edges_loop1 (Lemma_irPlanTypingSlot Usize)
      g.edges () outs e ⦃ r => ∃ dst, r = (.Ok dst,()) ∧ OutsRep g dst.val ⦄ := by
  unfold eval.query.graph.KeyGraph.try_out_edges_loop1
  apply loop.spec_decr_nat
    (measure := fun (s : Unit × alloc.vec.Vec (alloc.vec.Vec Usize) × Usize) =>
      g.edges.val.length - s.2.2.val)
    (inv := fun s => s.2.2.val ≤ g.edges.val.length ∧ s.2.1.val.length = g.nodes.val ∧
      ∀ n es, s.2.1.val[n]? = some es → es.val.length ≤ s.2.2.val ∧ ∀ x : Usize,
        x ∈ es.val ↔ x.val < s.2.2.val ∧ ∃ ed, g.edges.val[x.val]? = some ed ∧ ed.1.val = n)
  · rintro ⟨⟨⟩, o, i⟩ ⟨hi, hol, ho⟩
    simp only at hi hol ho ⊢
    unfold eval.query.graph.KeyGraph.try_out_edges_loop1.body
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
      simp only [Lemma_irPlanTypingSlot.store,hes1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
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
      refine ⟨o,rfl,hol, fun n es hn z => ?_⟩
      rw [(ho _ _ hn).2 z]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro ⟨ed, hed, h1⟩
        exact ⟨by rw [this]; exact (List.getElem?_eq_some_iff.mp hed).1, ed, hed, h1⟩
  · exact ⟨he, h⟩

theorem out_edges_spec (g : eval.query.graph.KeyGraph) (hw : GraphWf g) :
    eval.query.graph.KeyGraph.out_edges g ⦃ outs => OutsRep g outs.val ⦄ := by
  unfold eval.query.graph.KeyGraph.out_edges eval.query.graph.KeyGraph.try_out_edges
  simp only [Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨outs,init,ho⟩ := spec_imp_exists (out_edges_loop0_spec g (alloc.vec.Vec.new _) 0#usize
    (by simp) (by simp))
  rw [init,bind_ok]
  refine spec_bind (out_edges_loop1_spec g hw outs 0#usize (by simp) ⟨by simp [ho], ?_⟩) ?_
  · intro n es hn

    rw [ho, List.getElem?_replicate] at hn
    split at hn
    · cases hn
      refine ⟨by simp, fun x => ?_⟩
      simp
    · cases hn
  · rintro _ ⟨dst,rfl,ok⟩
    simpa only [uncurry,plan.types.copied,spec_ok] using ok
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
    eval.query.graph.KeyGraph.try_follow_row_loop QueryTable.directIds kg es.deref s next () j
        ⦃ r => ∃ dst, r = (.Ok (),dst,()) ∧
      NodeSet kg dst (fun y => P y ∨ ∃ i e ed, j.val ≤ i ∧ es.val[i]? = some e ∧

        kg.edges.val[e.val]? = some ed ∧ (decodeSegPat ed.2.1).Spells sx ∧ ed.2.2.val = y) ⦄ := by
  unfold eval.query.graph.KeyGraph.try_follow_row_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.table.IdSet × Unit × Usize) => es.val.length - q.2.2.val)
    (inv := fun q => j.val ≤ q.2.2.val ∧ q.2.2.val ≤ es.val.length ∧
      NodeSet kg q.1 (fun y => P y ∨ ∃ i e ed, j.val ≤ i ∧ i < q.2.2.val ∧ es.val[i]? = some e ∧
        kg.edges.val[e.val]? = some ed ∧ (decodeSegPat ed.2.1).Spells sx ∧ ed.2.2.val = y))
  · rintro ⟨nx, ⟨⟩, i⟩ ⟨hji, hil, hset⟩
    simp only at hji hil hset ⊢
    unfold eval.query.graph.KeyGraph.try_follow_row_loop.body
    by_cases hc : i < Slice.len es.deref
    · have hil' : i.val < es.val.length := by simpa [deref_val] using hc
      simp only [hc, ↓reduceIte]
      obtain ⟨e, he⟩ : ∃ e, es.val[i.val]? = some e := ⟨_, List.getElem?_eq_getElem hil'⟩
      rw [slice_index_ok (show es.deref.val[i.val]? = some e by simpa [deref_val]), bind_ok]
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

      by_cases hb : bb = true
      · subst hb
        simp only [↓reduceIte]
        obtain ⟨⟨added,nx'⟩,put,hnx'⟩ := spec_imp_exists (nodeSet_insert hset y hy hroom)
        simp only [direct_insert_id,put,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]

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
        simp only [Bool.false_eq_true, ↓reduceIte]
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
        have : ¬ i.val < es.val.length := by simpa [deref_val] using hc
        omega
      refine ⟨nx,rfl,?_⟩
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
    eval.query.graph.KeyGraph.try_follow_loop QueryTable.directIds kg outs fr s () next i ⦃ r =>
      ∃ dst, r = (.Ok dst,()) ∧ NodeSet kg dst (fun y =>
      Q y ∨ ∃ k x, i.val ≤ k ∧ fr.items.val[k]? = some x ∧
        ∃ p, (x.val, p, y) ∈ (decodeGraph kg).edges ∧ p.Spells sx) ⦄ := by
  unfold eval.query.graph.KeyGraph.try_follow_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Unit × eval.query.table.IdSet × Usize) =>
      fr.items.val.length - q.2.2.val)
    (inv := fun q => i.val ≤ q.2.2.val ∧ q.2.2.val ≤ fr.items.val.length ∧
      NodeSet kg q.2.1 (fun y => Q y ∨ ∃ k x, i.val ≤ k ∧ k < q.2.2.val ∧
        fr.items.val[k]? = some x ∧ ∃ p, (x.val, p, y) ∈ (decodeGraph kg).edges ∧ p.Spells sx))
  · rintro ⟨⟨⟩, nx, j⟩ ⟨ hij, hjl, hset⟩
    simp only at hij hjl hset ⊢

    unfold eval.query.graph.KeyGraph.try_follow_loop.body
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
      obtain ⟨_,row,nx2,rfl,hset2⟩ :=
        spec_imp_exists (follow_inner_spec hw hroom hs es hesl hset 0#usize (by simp))
      simp only [eval.query.graph.KeyGraph.try_follow_row,row,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]

      obtain ⟨j2, hj2, hj2v'⟩ := usize_add_ok (x := j) (y := 1#usize) (by scalar_tac)
      have hj2v : j2.val = j.val + 1 := by rw [hj2v']; simp
      rw [hj2, bind_ok, spec_ok]
      dsimp only
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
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
      refine ⟨nx,rfl,ys, h1, h2, fun z => (h3 z).trans ?_⟩
      apply or_congr_right
      constructor
      · rintro ⟨k, x', h1, -, h3, h4⟩
        exact ⟨k, x', h1, h3, h4⟩
      · rintro ⟨k, x', h1, h3, h4⟩
        exact ⟨k, x', h1, by rw [hje]; exact (List.getElem?_eq_some_iff.mp h3).1, h3, h4⟩
  · refine ⟨le_refl _, hi, ?_⟩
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
  unfold eval.query.graph.KeyGraph.follow eval.query.graph.KeyGraph.try_follow
  obtain ⟨nx,init,hnx⟩ := spec_imp_exists idSet_new_spec
  simp only [direct_new_ids,init,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

  have hn0 : NodeSet kg nx (fun _ => False) :=
    ⟨[], hnx, fun y hy => absurd hy List.not_mem_nil,
      fun y => ⟨fun h => absurd h List.not_mem_nil, fun h => h.elim⟩⟩
  obtain ⟨_,run,r,rfl,hr⟩ := spec_imp_exists (follow_outer_spec hw hroom hs outs ho fr hfr hn0 0#usize (by simp))
  simp only [QueryTable.directIds] at run
  simp only [run,uncurry,bind_ok,plan.types.copied,spec_ok]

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
  unfold eval.query.graph.KeyGraph.start eval.query.graph.KeyGraph.try_start
  obtain ⟨s0,init,hs0⟩ := spec_imp_exists idSet_new_spec
  simp only [direct_new_ids,init,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]

  have hn0 : NodeSet kg s0 (fun _ => False) :=
    ⟨[], hs0, fun y hy => absurd hy List.not_mem_nil,
      fun y => ⟨fun h => absurd h List.not_mem_nil, fun h => h.elim⟩⟩
  by_cases hc : kg.nodes > 0#usize
  · have hpos : 0 < kg.nodes.val := by simpa using hc
    simp only [hc, ↓reduceIte]
    obtain ⟨⟨a,s1⟩,put,hs1⟩ := spec_imp_exists (nodeSet_insert hn0 0#usize hpos hroom)
    simp only [direct_insert_id,put,uncurry,bind_ok,plan.types.copied,spec_ok]

    obtain ⟨ys, h1, h2, h3⟩ := hs1
    refine ⟨ys, h1, h2, fun z => (h3 z).trans ?_⟩
    rw [reached_nil]
    simp [hpos]
  · have h0 : kg.nodes.val = 0 := by
      have : ¬ 0 < kg.nodes.val := by simpa using hc
      omega
    simp only [hc, ↓reduceIte, uncurry,bind_ok,plan.types.copied,spec_ok]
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

end Lemma.Link.QueryGraph
