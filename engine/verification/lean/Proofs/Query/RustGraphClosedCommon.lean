module
public import Proofs.Query.RustClose
public import Proofs.Query.RustGraphFinish

/-! Parts C6a and C6b of goal 5, what `needed_graph`, `reach_graph` and `known_graph` of
`engine/src/core/eval/query/graph.rs` share (proof plan 2.8): the runs that a closure gives a builder (a
run for each edge of the closure between the nodes of its contexts, `edgeRuns`, and a run for each
selected `given` from the node of its context to one end node, `givenRuns`), the keys they spell
(`built_spells`: those that `closedGraph` of B4 spells), `own_parts` (the parts of the key of a
`given` below the root of its node) and `contexts` (a node per context, node `k` for the context
`k`, and the chain of each edge, `contexts_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable
  Lemma.Link.QueryClose

/-! ## The runs of a closure -/

/-- The run of a chain `(from, κ, to)`: the parts of `κ` from `from` to `to`. -/
def chainRun (ch : Nat × Key × Nat) : Nat × List SegPat × Nat :=
  (ch.1, ch.2.1.map SegPat.ofSegment, ch.2.2)

/-- The parts of the key of a `given` below the root of its node: the path of its instance, then
its label. -/
def ownKey (g : AGiven) : Key := g.inst ++ [.label g.label]

/-- The runs of the edges of a closure. -/
def edgeRuns (a : AClosed) : List (Nat × List SegPat × Nat) := a.edges.map chainRun

/-- The runs of `given`s to the end node `E`. -/
def givenRuns (E : Nat) (gs : List AGiven) : List (Nat × List SegPat × Nat) :=
  gs.map fun g => chainRun (g.node, ownKey g, E)

/-- The number of parts of a list of edges. -/
def partsOf (es : List (Nat × Key × Nat)) : Nat := (es.map fun e => e.2.1.length).sum

/-- The number of parts of the edges of a closure. -/
def edgeParts (a : AClosed) : Nat := partsOf a.edges

open Classical in
theorem runSlots_append (rs ss : List (Nat × List SegPat × Nat)) :
    runSlots (rs ++ ss) = runSlots rs ∪ runSlots ss := by
  induction rs with
  | nil => simp [runSlots]
  | cons r rs ih => simp [runSlots, ih, Finset.union_assoc]

/-- Every context or member chain can have a separate first edge from its source. -/
noncomputable def runCharge (rs : List (Nat × List SegPat × Nat)) : Nat :=
  (runSlots rs).card + rs.length

theorem suffixGrowth_append (A : Built) (x : Nat) (k : Key) (z : Nat) :
    (runSlots A.runs).card + suffixGrowth A k z 0 =
      (runSlots (A.runs ++ [(x, k.map SegPat.ofSegment, z)])).card := by
  classical
  rw [runSlots_append]
  simp only [runSlots, Finset.union_empty]
  rw [Finset.union_comm, ← Finset.card_sdiff_add_card, Nat.add_comm]
  simp [suffixGrowth, newSuffixCount, List.drop_one]

theorem suffixSlots_card (ps : List SegPat) (z : Nat) : (suffixSlots z ps).card = ps.length := by
  classical
  have lengths (xs : List SegPat) {q : List SegPat × Nat} (h : q ∈ suffixSlots z xs) :
      q.1.length ≤ xs.length := by
    induction xs with
    | nil => simp [suffixSlots] at h
    | cons x xs ih =>
      rcases Finset.mem_insert.mp h with rfl | m
      · rfl
      · exact (ih m).trans (Nat.le_succ _)
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [suffixSlots, Finset.card_insert_of_notMem, ih, List.length_cons]
    intro mem
    have := lengths ps mem
    simp at this

theorem runSlots_last_length (rs : List (Nat × List SegPat × Nat)) (fr : Nat) (k : Key) (z : Nat) :
    k.length - 1 ≤ (runSlots (rs ++ [(fr, k.map SegPat.ofSegment, z)])).card := by
  classical
  rw [runSlots_append]
  simp only [runSlots, Finset.union_empty]
  have bound := Finset.card_le_card (Finset.subset_union_right (s₁ := runSlots rs)
    (s₂ := suffixSlots z (k.map SegPat.ofSegment).tail))
  simpa [suffixSlots_card] using bound

theorem runCharge_prefix {rs ss : List (Nat × List SegPat × Nat)} (pre : rs <+: ss) :
    runCharge rs ≤ runCharge ss := by
  classical
  obtain ⟨suffix, rfl⟩ := pre
  unfold runCharge
  rw [runSlots_append, List.length_append]
  exact Nat.add_le_add (Finset.card_le_card Finset.subset_union_left) (by omega)

theorem runCharge_le_parts {es : List (Nat × Key × Nat)} (valid : ∀ e ∈ es, e.2.1 ≠ []) :
    runCharge (es.map chainRun) ≤ partsOf es := by
  classical
  induction es with
  | nil => simp [runCharge, runSlots, partsOf]
  | cons e es ih =>
    have rest := ih (fun z hz => valid z (List.mem_cons_of_mem _ hz))
    have pos := List.length_pos_iff.mpr (valid e (List.mem_cons_self ..))
    have card := Finset.card_union_le (suffixSlots e.2.2 (e.2.1.map SegPat.ofSegment).tail)
      (runSlots (es.map chainRun))
    have parts := suffixSlots_card_le (e.2.1.map SegPat.ofSegment).tail e.2.2
    simp only [List.length_tail, List.length_map] at parts
    simp only [runCharge, List.map_cons, runSlots, chainRun, List.length_cons, List.length_map,
      partsOf, List.sum_cons] at rest ⊢
    omega

theorem edgeRuns_charge {a : AClosed} (hok : a.GraphOK) :
    runCharge (edgeRuns a) ≤ edgeParts a :=
  runCharge_le_parts fun e he => (hok.2.1 e he).2.2

theorem partsOf_take_succ {es : List (Nat × Key × Nat)} {i : Nat} {e : Nat × Key × Nat}
    (h : es[i]? = some e) : partsOf (es.take (i + 1)) = partsOf (es.take i) + e.2.1.length := by
  rw [List.take_add_one, h]
  simp [partsOf]

theorem partsOf_take_le (es : List (Nat × Key × Nat)) (i : Nat) :
    partsOf (es.take i) ≤ partsOf es := by
  have h := congrArg partsOf (List.take_append_drop i es)
  simp only [partsOf, List.map_append, List.sum_append] at h
  unfold partsOf
  omega

theorem matches_nil_iff {p : Key} : Key.Matches [] p ↔ p = [] := by
  unfold Key.Matches
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

theorem matches_split {a b p : Key} (h : Key.Matches (a ++ b) p) :
    ∃ a' b', p = a' ++ b' ∧ Key.Matches a a' ∧ Key.Matches b b' := by
  induction a generalizing p with
  | nil => exact ⟨[], p, rfl, List.Forall₂.nil, h⟩
  | cons s a ih =>
    unfold Key.Matches at h
    rw [List.cons_append] at h
    cases h with
    | cons hs hr =>
      obtain ⟨a', b', rfl, ha, hb⟩ := ih hr
      exact ⟨_ :: a', b', rfl, List.Forall₂.cons hs ha, hb⟩

theorem matches_join {a b a' b' : Key} (ha : Key.Matches a a') (hb : Key.Matches b b') :
    Key.Matches (a ++ b) (a' ++ b') := by
  unfold Key.Matches at *
  induction ha with
  | nil => simpa using hb
  | cons hs _ ih => exact List.Forall₂.cons hs ih

/-- The parts of the chain of a key spell exactly what the key matches. -/
theorem spells_ofSegment {κ s : Key} :
    List.Forall₂ SegPat.Spells (κ.map SegPat.ofSegment) s ↔ Key.Matches κ s := by
  unfold Key.Matches
  induction κ generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; exact .nil
  | cons x κ ih =>
    constructor
    · intro h
      cases h with
      | cons hs hr => exact .cons ((SegPat.ofSegment_spells _ _).mp hs) (ih.mp hr)
    · intro h
      cases h with
      | cons hs hr => exact .cons ((SegPat.ofSegment_spells _ _).mpr hs) (ih.mpr hr)

/-- **The keys of the runs of a closure**: a `Built` whose runs are those of the edges of the
closure and of its selected `given`s to one end node `E` after the nodes of the contexts, ending only
at `E` and at `E` when a `given` is selected, spells exactly what `closedGraph` spells. -/
theorem built_spells {a : AClosed} (hok : a.GraphOK) {sel : AGiven → Bool} {E : Nat}
    (hE : a.nodes ≤ E) {A : Built}
    (hruns : A.runs = edgeRuns a ++ givenRuns E (a.givens.filter sel))
    (hends : ∀ n ∈ A.ends, n = E) (hend : (∃ g ∈ a.givens, sel g = true) → E ∈ A.ends)
    (k : Key) : A.Spells k ↔ (closedGraph a sel).Spells k := by
  rw [closedGraph_spells hok sel k]
  have memRun : ∀ {x ps z}, (x, ps, z) ∈ A.runs →
      (∃ e ∈ a.edges, x = e.1 ∧ ps = e.2.1.map SegPat.ofSegment ∧ z = e.2.2) ∨
      (∃ g ∈ a.givens, sel g = true ∧ x = g.node ∧ ps = (ownKey g).map SegPat.ofSegment ∧
        z = E) := by
    intro x ps z h
    rw [hruns, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨e, he, heq⟩ := List.mem_map.mp h
      simp only [chainRun, Prod.mk.injEq] at heq
      exact Or.inl ⟨e, he, heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩
    · obtain ⟨g, hg, heq⟩ := List.mem_map.mp h
      simp only [chainRun, Prod.mk.injEq] at heq
      obtain ⟨hg1, hg2⟩ := List.mem_filter.mp hg
      exact Or.inr ⟨g, hg1, hg2, heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩
  constructor
  · intro h
    have key : ∀ n k, A.From n k → (n < a.nodes → ∃ es m P g, CWalk a n es m P ∧
        g ∈ a.givens ∧ sel g = true ∧ g.node = m ∧
        Key.Matches (P ++ (g.inst ++ [.label g.label])) k) ∧ (n = E → k = []) := by
      intro n k h
      induction h with
      | stop hn => exact ⟨fun hlt => absurd (hends _ hn) (by omega), fun _ => rfl⟩
      | @run n m ps x k hr hx hk ih =>
        rcases memRun hr with ⟨e, he, rfl, rfl, rfl⟩ | ⟨g, hg, hs, rfl, rfl, rfl⟩
        · have he' := hok.2.1 e he
          refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
          obtain ⟨es, m', P, g, hw, hg, hs, hn, hm⟩ := ih.1 he'.2.1
          refine ⟨(e.1, e.2.1, e.2.2) :: es, m', e.2.1 ++ P, g, CWalk.cons he hw, hg, hs, hn, ?_⟩
          rw [List.append_assoc]
          exact matches_join (spells_ofSegment.mp hx) hm
        · have hgn := hok.2.2 g hg
          refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
          have := ih.2 rfl
          subst this
          refine ⟨[], g.node, [], g, CWalk.nil _, hg, hs, rfl, ?_⟩
          simpa [ownKey] using spells_ofSegment.mp hx
    exact (key 0 k h).1 hok.1
  · rintro ⟨es, n, P, g, hw, hg, hs, rfl, hm⟩
    have hwalk : ∀ x es n P, CWalk a x es n P → ∀ b p, A.From n b → Key.Matches P p →
        A.From x (p ++ b) := by
      intro x es n P hw
      induction hw with
      | nil =>
        intro b p hb hp
        rw [matches_nil_iff.mp hp]
        simpa using hb
      | @snoc m n es P path hw he ih =>
        intro b p hb hp
        obtain ⟨p1, p2, rfl, h1, h2⟩ := matches_split hp
        have hrun : (m, path.map SegPat.ofSegment, n) ∈ A.runs := by
          rw [hruns]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩)
        have := ih (p2 ++ b) p1 (.run hrun (spells_ofSegment.mpr h2) hb) h1
        simpa [List.append_assoc] using this
    obtain ⟨p1, p2, rfl, h1, h2⟩ := matches_split hm
    have hrun : (g.node, (ownKey g).map SegPat.ofSegment, E) ∈ A.runs := by
      rw [hruns]
      refine List.mem_append_right _ (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, hs⟩, rfl⟩)
    have hgE : A.From g.node (p2 ++ []) :=
      .run hrun (spells_ofSegment.mpr h2) (.stop (hend ⟨g, hg, hs⟩))
    have := hwalk 0 es g.node P hw (p2 ++ []) p1 hgE h1
    show A.From 0 _
    simpa using this

/-! ## `contexts` -/

/-- The keys of the builder after `k` contexts: the node `c` of the context `c < k`, nothing else. -/
def ctxKeys (b : eval.query.graph.GraphBuilder) (k : Nat) : Prop :=
  ∀ x c d, keyGet b.keys x c d = if x = 2 ∧ c < k ∧ d = 0 then some c else none

theorem ctxKeys_not_suffix {b : eval.query.graph.GraphBuilder} {k : Nat} (h : ctxKeys b k)
    (y : Nat) : ¬ IsSuffix b y := by
  rintro ⟨a, c, hac⟩
  rw [h] at hac
  simp at hac

/-- The first loop of `contexts`: a node per context, node `k` for the context `k` (the start for
the context `0`), and nothing given. -/
theorem contexts_loop0_spec {cl : eval.query.machine.Closed} {n : Nat}
    (hn : cl.contexts.val.length = n) (h0 : 0 < n) (hroom : n + 2 ≤ Usize.max)
    {b : eval.query.graph.GraphBuilder} (hb : BuilderRep b ⟨[], []⟩) (hbn : b.nodes.val = 1)
    (hk : ∀ x c d, keyGet b.keys x c d = none) (hke : b.keys.entries.val.length = 0)
    (hp : b.pats.val.length = 0) (he : b.edges.val.length = 0) :
    eval.query.graph.contexts_loop0 b cl (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      BuilderRep r.1 ⟨[], []⟩ ∧ r.2.1 = cl.edges ∧ r.2.2.val.map (·.val) = List.range n ∧
      r.1.nodes.val = n ∧ ctxKeys r.1 n ∧ r.1.keys.entries.val.length ≤ n ∧
      r.1.pats.val.length = 0 ∧ r.1.edges.val.length = 0 ⦄ := by
  unfold eval.query.graph.contexts_loop0
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.graph.GraphBuilder × alloc.vec.Vec Usize × Usize =>
      n - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ n ∧ BuilderRep q.1 ⟨[], []⟩ ∧
      q.2.1.val.map (·.val) = List.range q.2.2.val ∧ q.1.nodes.val = max 1 q.2.2.val ∧
      ctxKeys q.1 q.2.2.val ∧ q.1.keys.entries.val.length ≤ q.2.2.val ∧
      q.1.pats.val.length = 0 ∧ q.1.edges.val.length = 0)
  · rintro ⟨b, av, k⟩ ⟨hkn, hb, hat, hbn, hkeys, hke, hp, he⟩
    dsimp only at hkn hb hat hbn hkeys hke hp he ⊢
    unfold eval.query.graph.contexts_loop0.body
    have hlen : (alloc.vec.Vec.len cl.contexts).val = n := by
      simp [alloc.vec.Vec.len, hn]
    have hatl : av.val.length = k.val := by
      have := congrArg List.length hat; simpa using this
    by_cases hc : k < alloc.vec.Vec.len cl.contexts
    · simp only [hc, ↓reduceIte]
      have hc' : k.val < n := by rw [← hlen]; exact hc
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
      by_cases hk0 : k.val = 0
      · have hkz : k = 0#usize := usize_ext (by simp [hk0])
        simp only [show (k = 0#usize) = True from eq_true hkz, ↓reduceIte]
        have hN : eval.query.graph.NODE_CONTEXT = 2#usize := by
          unfold eval.query.graph.NODE_CONTEXT; rfl
        rw [hN]
        obtain ⟨⟨added, b2⟩, hbr, hrep, -, hget, -, hnodes, hl2, hp2, he2, -⟩ :=
          spec_imp_exists (bind_spec hb (2#usize, 0#usize, 0#usize) (by simp) (node := 0#usize)
            (by simp; omega) (ctxKeys_not_suffix hkeys 0) (by omega))
        obtain ⟨at2, hat2, hat2v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec av 0#usize
          (by rw [hatl]; omega))
        show (do
          let r ← (do
            let r2 ← eval.query.graph.GraphBuilder.bind b (2#usize, 0#usize, 0#usize) 0#usize
            let at2 ← alloc.vec.Vec.push av 0#usize
            ok (r2.2, at2))
          let k1 ← k + 1#usize
          ok (cont (r.1, r.2, k1))) ⦃ _ ⦄
        rw [hbr, bind_ok, hat2, bind_ok, bind_ok, hk1, bind_ok, spec_ok]
        dsimp only
        simp only at hrep hget hnodes hl2 hp2 he2
        have hk1' : k1.val = 1 := by simp at hk1v; omega
        refine ⟨⟨by omega, hrep, ?_, ?_, ?_, ?_, by rw [hp2]; exact hp, by rw [he2]; exact he⟩,
          by omega⟩
        · rw [hat2v, hk1', List.map_append, hat, hk0]; simp
        · rw [hnodes, hk1', hbn, hk0]; simp
        · intro x c d
          rw [hget, hkeys, hk1', hk0]
          have e2 : (2#usize : Usize).val = 2 := rfl
          have e0 : (0#usize : Usize).val = 0 := rfl
          simp only [e2, e0]
          split_ifs <;> first
            | (exfalso; omega)
            | (simp only [Option.none_or, Option.or_none]; done)
            | (simp only [Option.none_or]; congr 1; omega)
        · rw [hk1']; omega
      · have hkz : ¬ k = 0#usize := fun h' => hk0 (by rw [h']; rfl)
        simp only [show (k = 0#usize) = False from eq_false hkz, ↓reduceIte]
        have hN : eval.query.graph.NODE_CONTEXT = 2#usize := by
          unfold eval.query.graph.NODE_CONTEXT; rfl
        rw [hN]
        obtain ⟨⟨r1, rb⟩, hr, hrep, -, -, -, -, -, -, -, -, -, -⟩ :=
          spec_imp_exists (node_spec hb (2#usize, k, 0#usize) (by simp) (by omega) (by omega))
        have hraw := node_raw_spec b (2#usize, k, 0#usize) hb.keys (by omega) (by omega)
        rw [hr, spec_ok] at hraw
        have habs : keyGet b.keys 2 k.val 0 = none := by rw [hkeys]; simp
        obtain ⟨hn1, hn2, hp2, -, he2, -, -, -, hl2, hget⟩ := hraw.2 (by simpa using habs)
        obtain ⟨at2, hat2, hat2v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec av r1
          (by rw [hatl]; omega))
        show (do
          let r ← (do
            let r2 ← eval.query.graph.GraphBuilder.node b (2#usize, k, 0#usize)
            let at2 ← alloc.vec.Vec.push av r2.1
            ok (r2.2, at2))
          let k1 ← k + 1#usize
          ok (cont (r.1, r.2, k1))) ⦃ _ ⦄
        rw [hr, bind_ok]
        dsimp only
        rw [hat2, bind_ok, bind_ok, hk1, bind_ok, spec_ok]
        dsimp only
        simp only at hrep hn1 hn2 hp2 he2 hl2 hget
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        refine ⟨⟨by omega, hrep, ?_, ?_, ?_, ?_, by rw [hp2]; exact hp, by rw [he2]; exact he⟩,
          by omega⟩
        · rw [hat2v, hk1', List.map_append, hat, List.range_succ]
          simp only [List.map_cons, List.map_nil, hn1, hbn, Nat.max_eq_right (show 1 ≤ k.val by omega)]
        · rw [hn2, hbn, hk1']; omega
        · intro x c d
          rw [hget, hkeys, hk1', hbn, Nat.max_eq_right (by omega)]
          have e2 : (2#usize : Usize).val = 2 := rfl
          have e0 : (0#usize : Usize).val = 0 := rfl
          simp only [e2, e0]
          split_ifs <;> first
            | (exfalso; omega)
            | (simp only [Option.none_or, Option.or_none]; done)
            | (simp only [Option.none_or]; congr 1; omega)
        · rw [hl2, hk1']; omega
    · simp only [hc, ↓reduceIte, spec_ok]
      have hkv : k.val = n := by
        have : ¬ k.val < n := by rw [← hlen]; exact hc
        omega
      rw [hkv] at hat hbn hkeys hke
      exact ⟨hb, trivial, hat, by rw [hbn]; omega, hkeys, hke, hp, he⟩
  · refine ⟨by simp, hb, by simp, by simp [hbn], fun x c d => by simp [hk], by simp [hke], hp, he⟩

/-- What a builder stands for after the chains of the edges `es` of a closure: their runs and no
end; the nodes of the contexts are below its nodes and no suffix; no key of the kind `NODE_END`;
its sizes bounded by the nodes of the contexts and the parts of `es`. -/
structure CtxBuilt (a : AClosed) (es : List (Nat × Key × Nat))
    (b : eval.query.graph.GraphBuilder) : Prop where
  rep : BuilderRep b ⟨es.map chainRun, []⟩
  ctx : ∀ k < a.nodes, k < b.nodes.val ∧ ¬ IsSuffix b k
  noEnd : ∀ c d, keyGet b.keys 1 c d = none
  nodes : b.nodes.val ≤ a.nodes + (runSlots (es.map chainRun)).card
  keys : b.keys.entries.val.length ≤ a.nodes + (runSlots (es.map chainRun)).card
  pats : b.pats.val.length ≤ runCharge (es.map chainRun)
  edges : b.edges.val.length ≤ runCharge (es.map chainRun)

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {i : Nat} {x : α} (hx : l₁[i]? = some x) :
    ∃ y, l₂[i]? = some y ∧ R x y := by
  induction h generalizing i with
  | nil => simp at hx
  | cons hr _ ih =>
    cases i with
    | zero => simp at hx; subst hx; exact ⟨_, rfl, hr⟩
    | succ i => simpa using ih (by simpa using hx)

/-- The node of the context `j` in the vector of `contexts`. -/
theorem at_getElem? {av : alloc.vec.Vec Usize} {n : Nat} (hat : av.val.map (·.val) = List.range n)
    {j : Nat} (hj : j < n) : ∃ u : Usize, av.val[j]? = some u ∧ u.val = j := by
  have hl : av.val.length = n := by simpa using congrArg List.length hat
  refine ⟨av.val[j]'(by omega), List.getElem?_eq_getElem _, ?_⟩
  have := congrArg (fun l => l[j]?) hat
  simp only [List.getElem?_map, List.getElem?_range hj, List.getElem?_eq_getElem (show j < av.val.length by omega),
    Option.map_some, Option.some.injEq] at this
  exact this

/-- The second loop of `contexts`: the chain of each edge between the nodes of its contexts. -/
theorem contexts_loop1_spec {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {heap : eval.heap.Heap} {ps : List Place} {cl : eval.query.machine.Closed} {a : AClosed}
    (hw : WfHeap nodes heap) (hrep : ClosedRep vals heap ps cl a) (hok : a.GraphOK)
    (hroom : a.nodes + runCharge (edgeRuns a) + 2 ≤ Usize.max) {av : alloc.vec.Vec Usize}
    (hat : av.val.map (·.val) = List.range a.nodes) {b : eval.query.graph.GraphBuilder}
    (hb : CtxBuilt a [] b) :
    eval.query.graph.contexts_loop1 heap b cl.edges av 0#usize ⦃ r => CtxBuilt a a.edges r ⦄ := by
  have hEl : cl.edges.val.length = a.edges.length := hrep.edges.length_eq
  unfold eval.query.graph.contexts_loop1
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.graph.GraphBuilder × Usize => a.edges.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.edges.length ∧ CtxBuilt a (a.edges.take q.2.val) q.1)
  · rintro ⟨b, i⟩ ⟨hi, hb⟩
    dsimp only at hi hb ⊢
    unfold eval.query.graph.contexts_loop1.body
    by_cases hc : i < alloc.vec.Vec.len cl.edges
    · simp only [hc, ↓reduceIte]
      have hc' : i.val < a.edges.length := by
        rw [← hEl]; simpa [alloc.vec.Vec.len] using hc
      obtain ⟨x, hx⟩ : ∃ x, cl.edges.val[i.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨e, he, ⟨hfr, hpath, hto⟩⟩ := forall₂_getElem? hrep.edges hx
      have hem : e ∈ a.edges := List.mem_of_getElem? he
      obtain ⟨hef, het, hne⟩ := hok.2.1 e hem
      rw [vec_index_ok hx, bind_ok]
      obtain ⟨segs, hsegs, hsr, -⟩ := spec_imp_exists (Encode.path_segments_spec heap hw x.path _ hpath)
      rw [hsegs, bind_ok]
      obtain ⟨uf, huf, hufv⟩ := at_getElem? hat (j := x.from.val) (by rw [hfr]; exact hef)
      obtain ⟨ut, hut, hutv⟩ := at_getElem? hat (j := x.to.val) (by rw [hto]; exact het)
      rw [vec_index_ok huf, bind_ok, vec_index_ok hut, bind_ok]
      let rs := (a.edges.take i.val).map chainRun
      let rs' := (a.edges.take (i.val+1)).map chainRun
      have appended : rs' = rs ++ [(uf.val, e.2.1.map SegPat.ofSegment, ut.val)] := by
        simp [rs, rs', List.take_add_one, he, chainRun, hufv, hutv, hfr, hto]
      have global := runCharge_prefix ((List.take_prefix (i.val+1) a.edges).map chainRun)
      change runCharge rs' ≤ runCharge (edgeRuns a) at global
      have paid := suffixGrowth_append (⟨rs, []⟩ : Built) uf.val e.2.1 ut.val
      rw [← appended] at paid
      dsimp only at paid
      have stepLen : rs'.length = rs.length + 1 := by rw [appended]; simp
      simp only [runCharge] at global
      obtain ⟨hf1, hf2⟩ := hb.ctx _ (show uf.val < a.nodes by rw [hufv, hfr]; exact hef)
      obtain ⟨ht1, ht2⟩ := hb.ctx _ (show ut.val < a.nodes by rw [hutv, hto]; exact het)
      have hκ : List.Forall₂ SegRep (alloc.vec.Vec.deref segs).val e.2.1 := by
        simpa [alloc.vec.Vec.deref] using hsr
      have hb' := hb.rep
      have hbn := hb.nodes
      have hbk := hb.keys
      have hbp := hb.pats
      have hbe := hb.edges
      change b.nodes.val ≤ a.nodes + (runSlots rs).card at hbn
      change b.keys.entries.val.length ≤ a.nodes + (runSlots rs).card at hbk
      change b.pats.val.length ≤ (runSlots rs).card + rs.length at hbp
      change b.edges.val.length ≤ (runSlots rs).card + rs.length at hbe
      simp only [runCharge] at hroom
      obtain ⟨b1, hb1, hrep1, hS1, hk1, hn1, hn2, hke1, hp1, he1⟩ := spec_imp_exists
        (chain_to_charged_spec hb' (alloc.vec.Vec.deref segs) hκ hne hf1 hf2 ht1 ht2
          (by dsimp only [rs] at paid hbk hbp hbe hbn stepLen; exact ⟨by omega, by omega, by omega, by omega⟩))
      rw [hb1, bind_ok]
      obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok (x := i) (y := 1#usize)
        (by have := cl.edges.property; simp; omega)
      rw [hi4, bind_ok, spec_ok]
      dsimp only
      have hi4' : i4.val = i.val + 1 := by simpa using hi4v
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hi4']
      change BuilderRep b1 ⟨rs ++ [(uf.val, e.2.1.map SegPat.ofSegment, ut.val)], []⟩ at hrep1
      change b1.nodes.val ≤ b.nodes.val + suffixGrowth ⟨rs, []⟩ e.2.1 ut.val 0 at hn2
      change b1.keys.entries.val.length ≤ b.keys.entries.val.length + suffixGrowth ⟨rs, []⟩ e.2.1 ut.val 0 at hke1
      change b1.pats.val.length ≤ b.pats.val.length + suffixGrowth ⟨rs, []⟩ e.2.1 ut.val 0 + 1 at hp1
      change b1.edges.val.length ≤ b.edges.val.length + suffixGrowth ⟨rs, []⟩ e.2.1 ut.val 0 + 1 at he1
      refine ⟨by change BuilderRep b1 ⟨rs', []⟩; rwa [appended], fun k hk => ?_, fun c d => ?_,
        by change _ ≤ a.nodes + (runSlots rs').card; omega,
        by change _ ≤ a.nodes + (runSlots rs').card; omega,
        by change _ ≤ (runSlots rs').card + rs'.length; omega,
        by change _ ≤ (runSlots rs').card + rs'.length; omega⟩
      · obtain ⟨h1, h2⟩ := hb.ctx k hk
        exact ⟨by omega, (hS1 k h1).not.mpr h2⟩
      · rw [hk1 1 c d (by omega)]; exact hb.noEnd c d
    · simp only [hc, ↓reduceIte, spec_ok]
      have : i.val = a.edges.length := by
        have : ¬ i.val < cl.edges.val.length := by simpa [alloc.vec.Vec.len] using hc
        omega
      rw [this, List.take_length] at hb
      exact hb
  · exact ⟨by simp, by simpa using hb⟩

/-- **`contexts`**: from a new builder, a node per context (node `k` for the context `k`, the start
for the context `0`) and the chain of each edge of the closure between the nodes of its contexts. -/
theorem contexts_spec {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {heap : eval.heap.Heap} {ps : List Place} {cl : eval.query.machine.Closed} {a : AClosed}
    (hw : WfHeap nodes heap) (hrep : ClosedRep vals heap ps cl a) (hok : a.GraphOK)
    (hroom : a.nodes + runCharge (edgeRuns a) + 2 ≤ Usize.max)
    {b : eval.query.graph.GraphBuilder} (hb : BuilderRep b ⟨[], []⟩) (hbn : b.nodes.val = 1)
    (hk : ∀ x c d, keyGet b.keys x c d = none) (hke : b.keys.entries.val.length = 0)
    (hp : b.pats.val.length = 0) (he : b.edges.val.length = 0) :
    eval.query.graph.contexts heap b cl ⦃ r =>
      r.1.val.map (·.val) = List.range a.nodes ∧ CtxBuilt a a.edges r.2 ⦄ := by
  unfold eval.query.graph.contexts
  obtain ⟨⟨b1, v, av⟩, h0, hrep0, hv, hat, hn1, hkeys, hke1, hp1, he1⟩ := spec_imp_exists
    (contexts_loop0_spec hrep.nodes hok.1 (by omega) hb hbn hk hke hp he)
  simp only at hrep0 hv hat hn1 hkeys hke1 hp1 he1
  subst hv
  show (do
    let r ← eval.query.graph.contexts_loop0 b cl (alloc.vec.Vec.new Usize) 0#usize
    let b2 ← eval.query.graph.contexts_loop1 heap r.1 r.2.1 r.2.2 0#usize
    ok (r.2.2, b2)) ⦃ _ ⦄
  rw [h0, bind_ok]
  dsimp only
  have hc : CtxBuilt a [] b1 := by
    refine ⟨by simpa using hrep0, fun k hk => ⟨by omega, ctxKeys_not_suffix hkeys k⟩,
      fun c d => by rw [hkeys]; simp, by simp [runSlots]; omega, by simp [runSlots]; omega,
      by simp [runCharge, runSlots, hp1], by simp [runCharge, runSlots, he1]⟩
  refine spec_bind (contexts_loop1_spec hw hrep hok hroom hat hc) ?_
  intro b2 hb2
  rw [spec_ok]
  exact ⟨hat, hb2⟩

/-! ## The end node and `own_parts` -/

/-- `GraphBuilder::end_node` returns the node of the key `(NODE_END, 0, 0)` when it has one, and a
new node otherwise. -/
theorem end_node_which {b : eval.query.graph.GraphBuilder} {A : Built} (h : BuilderRep b A)
    (hroom1 : b.nodes.val + 1 ≤ Usize.max) (hroom2 : b.keys.entries.val.length + 2 ≤ Usize.max)
    (hroom3 : A.ends.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.end_node b ⦃ r =>
      (∀ m, keyGet b.keys 1 0 0 = some m → r.1.val = m) ∧
      (keyGet b.keys 1 0 0 = none → r.1.val = b.nodes.val) ⦄ := by
  unfold eval.query.graph.GraphBuilder.end_node
  have hE : eval.query.graph.NODE_END = 1#usize := by unfold eval.query.graph.NODE_END; rfl
  rw [hE]
  obtain ⟨⟨n, b1⟩, hpr, hrep, hlt, hns, -⟩ :=
    spec_imp_exists (node_spec h (1#usize, 0#usize, 0#usize) (by simp) hroom1 hroom2)
  have hraw := node_raw_spec b (1#usize, 0#usize, 0#usize) h.keys hroom1 hroom2
  rw [hpr, spec_ok] at hraw
  simp only at hrep hlt hns hraw
  obtain ⟨⟨added, b2⟩, hqr, -⟩ := spec_imp_exists (end_spec hrep hlt hns hroom3)
  show (do
    let r1 ← eval.query.graph.GraphBuilder.node b (1#usize, 0#usize, 0#usize)
    let r2 ← eval.query.graph.GraphBuilder.end r1.2 r1.1
    ok (r1.1, r2.2)) ⦃ _ ⦄
  rw [hpr, bind_ok]
  dsimp only
  rw [hqr, bind_ok, spec_ok]
  exact ⟨fun m hm => (hraw.1 m (by simpa using hm)).1,
    fun hm => (hraw.2 (by simpa using hm)).1⟩

/-- **`own_parts`**: the parts of the key of a `given` below the root of its node. -/
theorem own_parts_spec {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {heap : eval.heap.Heap} {ps : List Place} (hw : WfHeap nodes heap)
    {x : eval.query.machine.GivenAt} {g : AGiven} (hg : GivenRep vals heap ps x g)
    (hl : g.label < nameLimit) (hroom : g.inst.length + 2 ≤ Usize.max) :
    eval.query.graph.own_parts heap x ⦃ r => List.Forall₂ SegRep r.val (ownKey g) ⦄ := by
  obtain ⟨-, -, hinst, -, hlab, -⟩ := hg
  unfold eval.query.graph.own_parts
  refine spec_bind (Encode.path_segments_spec heap hw x.instance _ hinst) ?_
  rintro segs ⟨hsr, -⟩
  have hlen : segs.val.length = g.inst.length := hsr.length_eq
  refine spec_mono (alloc.vec.Vec.push_spec segs _ (by omega)) ?_
  intro r hr
  rw [hr, ownKey]
  exact List.rel_append hsr (List.Forall₂.cons ⟨hlab, hl⟩ .nil)

end Lemma.Link.QueryGraph

namespace Lemma.Link.QueryGraphKnown

open Lemma.Link Lemma.Ir Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryGraph

/-- One when the builder has no end node. -/
def ne (b : eval.query.graph.GraphBuilder) : Nat := if keyGet b.keys 1 0 0 = none then 1 else 0

/-- `end_node` is `node` of the key `(NODE_END, 0, 0)` and then `end`, which keeps the nodes and
the keys. -/
theorem end_node_parts {A : Built} (h : BuilderRep b A) (hroom1 : b.nodes.val + 1 ≤ Usize.max)
    (hroom2 : b.keys.entries.val.length + 2 ≤ Usize.max) (hroom3 : A.ends.length + 2 ≤ Usize.max) :
    ∃ n b1 b3, eval.query.graph.GraphBuilder.node b (1#usize, 0#usize, 0#usize) = ok (n, b1) ∧
      eval.query.graph.GraphBuilder.end_node b = ok (n, b3) ∧ b3.nodes = b1.nodes ∧
      b3.keys = b1.keys := by
  obtain ⟨⟨n, b1⟩, hpr, hrep1, hlt1, hns1, -⟩ :=
    spec_imp_exists (node_spec h (1#usize, 0#usize, 0#usize) (by simp) hroom1 hroom2)
  obtain ⟨⟨added, b3⟩, hqr, -, -, hn3, hk3, -, -⟩ := spec_imp_exists (end_spec hrep1 hlt1 hns1 hroom3)
  refine ⟨n, b1, b3, hpr, ?_, hn3, hk3⟩
  unfold eval.query.graph.GraphBuilder.end_node
  have hE : eval.query.graph.NODE_END = 1#usize := by unfold eval.query.graph.NODE_END; rfl
  rw [hE, hpr, bind_ok]
  simp only at hqr
  show (do let (_, self2) ← b1.end n; ok (n, self2)) = ok (n, b3)
  rw [hqr, bind_ok]
  rfl

/-- The nodes and the keys after `end_node`: kept when there was an end node, one more each
otherwise. -/
theorem end_node_count (h : BuilderRep b A) (hroom1 : b.nodes.val + 1 ≤ Usize.max)
    (hroom2 : b.keys.entries.val.length + 2 ≤ Usize.max) (hroom3 : A.ends.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.end_node b ⦃ r =>
      r.2.nodes.val + ne r.2 = b.nodes.val + ne b ∧
      r.2.keys.entries.val.length + ne r.2 = b.keys.entries.val.length + ne b ⦄ := by
  obtain ⟨r, hr, -, -, -, hkn, -⟩ := spec_imp_exists (end_node_spec h hroom1 hroom2 hroom3)
  rw [hr, spec_ok]
  have hr2 : ne r.2 = 0 := by unfold ne; rw [hkn]; simp
  rw [hr2]
  obtain ⟨n, b1, b3, hpr, hend, hn3, hk3⟩ := end_node_parts h hroom1 hroom2 hroom3
  rw [hend] at hr
  have hrr : r = (n, b3) := by simpa using hr.symm
  subst hrr
  have hraw := node_raw_spec b (1#usize, 0#usize, 0#usize) h.keys hroom1 hroom2
  rw [hpr, spec_ok] at hraw
  dsimp only
  rw [hn3, hk3]
  cases hb : keyGet b.keys 1 0 0 with
  | some m =>
    have hne : ne b = 0 := by unfold ne; rw [hb]; simp
    obtain ⟨-, hb1⟩ := hraw.1 m (by simpa using hb)
    simp only at hb1
    rw [hne, hb1]
    exact ⟨by omega, by omega⟩
  | none =>
    have hne : ne b = 1 := by unfold ne; rw [hb]; simp
    obtain ⟨-, hn1', -, -, -, -, -, -, hkl1, -⟩ := hraw.2 (by simpa using hb)
    simp only at hn1' hkl1
    rw [hne]
    exact ⟨by omega, by omega⟩

end Lemma.Link.QueryGraphKnown
