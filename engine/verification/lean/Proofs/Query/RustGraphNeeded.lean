module
public import Proofs.Query.RustGraphClosedCommon

/-! Part C6a of goal 5 (proof plan 2.8): `needed_graph` of `engine/src/core/eval/query/graph.rs` refines
`closedGraph a neededSel` of B4. From the closure `Pending` (`ClosedRep`), `contexts` gives a node per
context and the chain of each edge (`contexts_spec`); the loop over the `given`s adds, for each with
no fallback and no supplied value, the end node and the chain of the parts of its key below the root
of its node (`own_parts`) from the node of its context to the end (`needed_loop_spec`). The builder
then stands for the runs of `built_spells`, and `finish` keeps what it spells
(`needed_graph_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable
  Lemma.Link.QueryClose

/-- The member chains actually selected by Pending, with room for an end node on each selected visit. -/
def givenParts (gs : List AGiven) : Nat := (gs.map fun g => if neededSel g then g.inst.length + 2 else 0).sum

theorem givenParts_selected (gs : List AGiven) :
    givenParts gs = ((gs.filter neededSel).map fun g => g.inst.length + 2).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases h : neededSel g <;> simpa [givenParts, h] using ih

/-- The size of a closure that bounds the builder of `needed_graph`: the contexts, the parts of the
edges, and the parts of the `given`s. -/
def closedParts (a : AClosed) : Nat := a.nodes + edgeParts a + givenParts a.givens

/-- Actual contexts, one end, and one node and edge per distinct suffix,
plus a first edge for each source. -/
noncomputable def neededSize (a : AClosed) (E : Nat) : Nat :=
  let runs := edgeRuns a ++ givenRuns E (a.givens.filter neededSel)
  a.nodes + (runSlots runs).card + 1 + runCharge runs

/-- The contexts, every distinct destination-specific suffix, each source edge,
and a single end when at least one member is selected. -/
def NeededCapacity (a : AClosed) : Prop :=
  ∀ E, a.nodes + runCharge (edgeRuns a ++ givenRuns E (a.givens.filter neededSel)) +
    min 1 (a.givens.filter neededSel).length + 2 ≤ Usize.max

theorem neededCapacity_of_parts {a : AClosed} (hok : a.GraphOK)
    (room : closedParts a + 2 ≤ Usize.max) : NeededCapacity a := by
  intro E
  let gs := a.givens.filter neededSel
  let members := gs.map fun g => (g.node, ownKey g, E)
  have valid : ∀ z ∈ a.edges ++ members, z.2.1 ≠ [] := by
    intro z hz
    rcases List.mem_append.mp hz with he | hm
    · exact (hok.2.1 z he).2.2
    · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hm
      simp [ownKey]
  have bounds := runCharge_le_parts valid
  have runs : (a.edges ++ members).map chainRun = edgeRuns a ++ givenRuns E gs := by
    simp [edgeRuns, givenRuns, members, List.map_map, Function.comp_def]
  rw [runs] at bounds
  have sizes : partsOf (a.edges ++ members) + gs.length = edgeParts a + givenParts a.givens := by
    rw [givenParts_selected]
    change _ = _ + (gs.map fun g => g.inst.length + 2).sum
    simp [members, partsOf, edgeParts, ownKey, List.map_map, Function.comp_def, List.sum_map_add,
      Nat.add_assoc]
    omega
  have := Nat.min_le_right 1 gs.length
  change a.nodes + runCharge (edgeRuns a ++ givenRuns E gs) + min 1 gs.length + 2 ≤ _
  unfold closedParts at room
  omega

theorem needed_prefix_capacity {a : AClosed} (cap : NeededCapacity a) (E i : Nat) :
    a.nodes + runCharge (edgeRuns a ++ givenRuns E ((a.givens.take i).filter neededSel)) +
      min 1 (a.givens.filter neededSel).length + 2 ≤ Usize.max := by
  have pre : edgeRuns a ++ givenRuns E ((a.givens.take i).filter neededSel) <+:
      edgeRuns a ++ givenRuns E (a.givens.filter neededSel) := by
    refine ⟨givenRuns E ((a.givens.drop i).filter neededSel), ?_⟩
    simp only [givenRuns, List.append_assoc, ← List.map_append, ← List.filter_append, List.take_append_drop]
  have le := runCharge_prefix pre
  have := cap E
  omega

theorem givenParts_take_succ {gs : List AGiven} {i : Nat} {g : AGiven} (h : gs[i]? = some g) :
    givenParts (gs.take (i + 1)) = givenParts (gs.take i) + (if neededSel g then g.inst.length + 2 else 0) := by
  rw [List.take_add_one, h]
  simp [givenParts]

theorem givenParts_take_le (gs : List AGiven) (i : Nat) :
    givenParts (gs.take i) ≤ givenParts gs := by
  have h := congrArg givenParts (List.take_append_drop i gs)
  simp only [givenParts, List.map_append, List.sum_append] at h
  unfold givenParts
  omega

theorem filter_take_succ {gs : List AGiven} {i : Nat} {g : AGiven} (h : gs[i]? = some g)
    (p : AGiven → Bool) :
    (gs.take (i + 1)).filter p = (gs.take i).filter p ++ (if p g then [g] else []) := by
  rw [List.take_add_one, h]
  simp only [Option.toList_some, List.filter_append, List.filter_cons, List.filter_nil]

/-- The state of the loop of `needed_graph` after the `given`s before `i`: the builder stands for
the runs of the edges and of the selected `given`s before `i` to the end node `E`, after the nodes of
the contexts; the key of the kind `NODE_END` is that of `E` and then `E` is the one end, or it has
no node, no `given` is selected yet, and there is no end; the nodes of the contexts stay below the
nodes and are no suffix; the sizes are bounded by the parts so far. -/
structure NeedInv (a : AClosed) (i : Nat) (b : eval.query.graph.GraphBuilder) (A : Built)
    (E : Nat) : Prop where
  rep : BuilderRep b A
  hE : a.nodes ≤ E
  runs : A.runs = edgeRuns a ++ givenRuns E ((a.givens.take i).filter neededSel)
  none : keyGet b.keys 1 0 0 = none → (a.givens.take i).filter neededSel = [] ∧ A.ends = []
  some : ∀ m, keyGet b.keys 1 0 0 = some m → m = E ∧ A.ends = [E]
  ctx : ∀ k < a.nodes, k < b.nodes.val ∧ ¬ IsSuffix b k
  nodes : b.nodes.val + QueryGraphKnown.ne b ≤ a.nodes + (runSlots A.runs).card + 1
  keys : b.keys.entries.val.length + QueryGraphKnown.ne b ≤ a.nodes + (runSlots A.runs).card + 1
  pats : b.pats.val.length ≤ runCharge A.runs
  edges : b.edges.val.length ≤ runCharge A.runs

theorem NeedInv.ends_length {a : AClosed} {i : Nat} {b : eval.query.graph.GraphBuilder} {A : Built}
    {E : Nat} (I : NeedInv a i b A E) : A.ends.length ≤ 1 := by
  cases h : keyGet b.keys 1 0 0 with
  | none => rw [(I.none h).2]; simp
  | some m => rw [(I.some m h).2]; simp

/-- A `given` with no fallback and no supplied value is selected, as its Rust fields say. -/
theorem givenRep_sel {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    {x : eval.query.machine.GivenAt} {g : AGiven} (hg : GivenRep vals heap ps x g) :
    neededSel g = (!x.fallback && core.option.Option.is_none x.supplied) := by
  obtain ⟨-, -, -, -, -, hf, hs, -⟩ := hg
  unfold neededSel core.option.Option.is_none
  rw [hf]
  congr 1
  cases hx : x.supplied <;> cases hy : g.supplied <;> rw [hx, hy] at hs <;> simp_all [SuppliedRep]

/-- One `given` of the loop of `needed_graph` that is selected: the end node, then the chain of the
parts of its key from the node of its context to the end. -/
theorem needed_step_sel {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {heap : eval.heap.Heap} {ps : List Place} {a : AClosed} (hw : WfHeap nodes heap)
    (hok : a.GraphOK) (hroom : NeededCapacity a) {av : alloc.vec.Vec Usize}
    (hat : av.val.map (·.val) = List.range a.nodes) {i : Nat} {x : eval.query.machine.GivenAt}
    {g : AGiven} (hgi : a.givens[i]? = some g) (hg : GivenRep vals heap ps x g)
    (hl : g.label < nameLimit) (hsel : neededSel g = true)
    {b : eval.query.graph.GraphBuilder} {A : Built} {E : Nat} (I : NeedInv a i b A E) :
    (do
      let r ← eval.query.graph.GraphBuilder.end_node b
      let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) av x.node
      let v1 ← eval.query.graph.own_parts heap x
      eval.query.graph.GraphBuilder.chain_to r.2 i2 (alloc.vec.Vec.deref v1) r.1) ⦃ b4 =>
      ∃ A' E', NeedInv a (i + 1) b4 A' E' ⦄ := by
  have hgm : g ∈ a.givens := List.mem_of_getElem? hgi
  have hgn : g.node < a.nodes := hok.2.2 g hgm
  have hxn : x.node.val = g.node := hg.1
  have selected : g ∈ a.givens.filter neededSel := List.mem_filter.mpr ⟨hgm, hsel⟩
  have one : min 1 (a.givens.filter neededSel).length = 1 :=
    Nat.min_eq_left (List.length_pos_of_mem selected)
  have hfil := filter_take_succ hgi neededSel
  rw [hsel] at hfil
  simp only [↓reduceIte] at hfil
  have before := needed_prefix_capacity hroom E i
  rw [← I.runs, one] at before
  unfold runCharge at before
  have hn := I.nodes
  have hk := I.keys
  have hp := I.pats
  have he := I.edges
  have hel := I.ends_length
  have hab : a.nodes ≤ b.nodes.val := by have := (I.ctx 0 hok.1).1; have := (I.ctx (a.nodes - 1) (by omega)).1; omega
  obtain ⟨⟨E', b3⟩, hen, hrep3, hlt3, hns3, hk3, hko3, hS3, hn31, hn32, hkl3, hp3, he3⟩ :=
    spec_imp_exists (end_node_spec I.rep (by omega) (by omega) (by omega))
  have hwh := end_node_which I.rep (by omega) (by omega) (by omega)
  rw [hen, spec_ok] at hwh
  simp only at hrep3 hlt3 hns3 hk3 hko3 hS3 hn31 hn32 hkl3 hp3 he3 hwh
  obtain ⟨hE'a, hruns', hends'⟩ : a.nodes ≤ E'.val ∧
      A.runs = edgeRuns a ++ givenRuns E'.val ((a.givens.take i).filter neededSel) ∧
      (if E'.val ∈ A.ends then A.ends else A.ends ++ [E'.val]) = [E'.val] := by
    cases hkb : keyGet b.keys 1 0 0 with
    | none =>
      obtain ⟨hf0, he0⟩ := I.none hkb
      have hE' := hwh.2 hkb
      refine ⟨by omega, ?_, by simp [he0]⟩
      rw [I.runs, hf0]
      rfl
    | some m =>
      obtain ⟨rfl, he0⟩ := I.some m hkb
      have hE' := hwh.1 m hkb
      have hEE : E'.val = m := hE'
      rw [hEE]
      exact ⟨I.hE, I.runs, by simp [he0]⟩
  let next := A.runs ++ [(g.node, (ownKey g).map SegPat.ofSegment, E'.val)]
  have stepRuns : edgeRuns a ++ givenRuns E'.val ((a.givens.take (i+1)).filter neededSel) = next := by
    rw [hfil]
    simp [next, hruns', givenRuns, chainRun, List.append_assoc]
  have after := needed_prefix_capacity hroom E'.val (i+1)
  rw [stepRuns, one] at after
  have nextCard := suffixGrowth_append A g.node (ownKey g) E'.val
  change _ = (runSlots next).card at nextCard
  have nextLen : next.length = A.runs.length + 1 := by simp [next]
  unfold runCharge at hp he after
  have counted := QueryGraphKnown.end_node_count I.rep (by omega) (by omega) (by omega)
  rw [hen, spec_ok] at counted
  have ne3 : QueryGraphKnown.ne b3 = 0 := by simp [QueryGraphKnown.ne, hk3]
  simp only [ne3, Nat.add_zero] at counted
  have memberRoom : g.inst.length + 2 ≤ Usize.max := by
    have card := runSlots_last_length A.runs g.node (ownKey g) E'.val
    change _ ≤ (runSlots next).card at card
    simp [ownKey] at card
    omega
  rw [hen, bind_ok]
  dsimp only
  obtain ⟨u, hu, huv⟩ := at_getElem? hat (j := x.node.val) (by omega)
  rw [vec_index_ok hu, bind_ok]
  refine spec_bind (own_parts_spec hw hg hl memberRoom) ?_
  intro v1 hv1
  have hκ : List.Forall₂ SegRep (alloc.vec.Vec.deref v1).val (ownKey g) := by
    simpa [alloc.vec.Vec.deref] using hv1
  obtain ⟨hc1, hc2⟩ := I.ctx g.node hgn
  let B : Built := ⟨A.runs, if E'.val ∈ A.ends then A.ends else A.ends ++ [E'.val]⟩
  have sameCredit : suffixGrowth B (ownKey g) E'.val 0 = suffixGrowth A (ownKey g) E'.val 0 := rfl
  change BuilderRep b3 B at hrep3
  refine spec_mono (chain_to_charged_spec hrep3 (alloc.vec.Vec.deref v1) hκ (by simp [ownKey])
    (fr := u) (dst := E') (by omega) (by rw [huv, hxn, hS3 _ hc1]; exact hc2) hlt3 hns3
    ⟨by omega, by omega, by rw [hp3]; omega, by rw [he3]; omega⟩) ?_
  rintro b4 ⟨hrep4, hS4, hk4, hn41, hn42, hke4, hp4, he4⟩
  have hE'k : keyGet b4.keys 1 0 0 = some E'.val := by rw [hk4 1 0 0 (by omega)]; exact hk3
  have ne4 : QueryGraphKnown.ne b4 = 0 := by simp [QueryGraphKnown.ne, hE'k]
  have boundRuns : B.runs ++ [(u.val, (ownKey g).map SegPat.ofSegment, E'.val)] = next := by
    simp [B, next, huv, hxn]
  refine ⟨_, E'.val, ⟨hrep4, hE'a, ?_, fun h => (by rw [hE'k] at h; cases h), fun m hm => ?_,
    fun k hk => ?_, ?_, ?_, ?_, ?_⟩⟩
  · change B.runs ++ _ = _
    rw [boundRuns, stepRuns]
  · rw [hE'k] at hm
    cases hm
    exact ⟨rfl, hends'⟩
  · obtain ⟨h1, h2⟩ := I.ctx k hk
    exact ⟨by omega, (hS4 k (by omega)).not.mpr ((hS3 k h1).not.mpr h2)⟩

  · dsimp only
    rw [boundRuns, ne4]
    omega
  · dsimp only
    rw [boundRuns, ne4]
    omega
  · change _ ≤ (runSlots (B.runs ++ _)).card + (B.runs ++ _).length
    rw [boundRuns]
    rw [hp3] at hp4
    omega
  · change _ ≤ (runSlots (B.runs ++ _)).card + (B.runs ++ _).length
    rw [boundRuns]
    rw [he3] at he4
    omega

/-- **The loop of `needed_graph`**: after every `given`, the builder stands for the runs of the
edges and of the selected `given`s to one end node. -/
theorem needed_loop_spec {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {heap : eval.heap.Heap} {ps : List Place} {cl : eval.query.machine.Closed} {a : AClosed}
    (hw : WfHeap nodes heap) (hrep : ClosedRep vals heap ps cl a) (hok : a.GraphOK)
    (hlab : ∀ g ∈ a.givens, g.label < nameLimit) (hroom : NeededCapacity a)
    {av : alloc.vec.Vec Usize} (hat : av.val.map (·.val) = List.range a.nodes)
    {b : eval.query.graph.GraphBuilder} (hb : CtxBuilt a a.edges b) :
    eval.query.graph.needed_graph_loop heap cl.givens b av 0#usize ⦃ r =>
      ∃ A E, NeedInv a a.givens.length r A E ⦄ := by
  have hGl : cl.givens.val.length = a.givens.length := hrep.givens.length_eq
  unfold eval.query.graph.needed_graph_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.graph.GraphBuilder × Usize => a.givens.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.givens.length ∧ ∃ A E, NeedInv a q.2.val q.1 A E)
  · rintro ⟨b, i⟩ ⟨hi, A, E, I⟩
    dsimp only at hi I ⊢
    unfold eval.query.graph.needed_graph_loop.body
    by_cases hc : i < alloc.vec.Vec.len cl.givens
    · simp only [hc, ↓reduceIte]
      have hc' : i.val < a.givens.length := by
        rw [← hGl]; simpa [alloc.vec.Vec.len] using hc
      obtain ⟨x, hx⟩ : ∃ x, cl.givens.val[i.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨g, hgi, hg⟩ := forall₂_getElem? hrep.givens hx
      rw [vec_index_ok hx, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize)
        (by have := cl.givens.property; simp; omega)
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      have hsel := givenRep_sel hg
      have hfil := filter_take_succ hgi neededSel
      -- the builder after this `given`
      have hstep : (if x.fallback then ok b else
          if core.option.Option.is_none x.supplied then (do
            let r ← eval.query.graph.GraphBuilder.end_node b
            let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) av x.node
            let v1 ← eval.query.graph.own_parts heap x
            eval.query.graph.GraphBuilder.chain_to r.2 i2 (alloc.vec.Vec.deref v1) r.1)
          else ok b) ⦃ b1 => ∃ A' E', NeedInv a (i.val + 1) b1 A' E' ⦄ := by
        cases hsg : neededSel g
        · -- not selected: the builder is kept
          have hkeep : (if x.fallback then ok b else
              if core.option.Option.is_none x.supplied then (do
                let r ← eval.query.graph.GraphBuilder.end_node b
                let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) av
                  x.node
                let v1 ← eval.query.graph.own_parts heap x
                eval.query.graph.GraphBuilder.chain_to r.2 i2 (alloc.vec.Vec.deref v1) r.1)
              else ok b) = ok b := by
            rw [hsg] at hsel
            cases hf : x.fallback
            · rw [hf] at hsel
              have hs : core.option.Option.is_none x.supplied = false := by simpa using hsel.symm
              rw [hs]
              simp only [Bool.false_eq_true, ↓reduceIte]
            · simp only [↓reduceIte]
          rw [hkeep, spec_ok]
          rw [hsg] at hfil
          simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at hfil
          exact ⟨A, E, I.rep, I.hE, by rw [hfil]; exact I.runs, by rw [hfil]; exact I.none,
            I.some, I.ctx, I.nodes, I.keys, I.pats, I.edges⟩
        · rw [hsg] at hsel
          have hf : x.fallback = false := by
            cases h : x.fallback <;> simp_all
          have hs : core.option.Option.is_none x.supplied = true := by
            rw [hf] at hsel; simpa using hsel.symm
          rw [hf, hs]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact needed_step_sel hw hok hroom hat hgi hg (hlab g (List.mem_of_getElem? hgi)) hsg I
      show (do
        let b1 ← (if x.fallback then ok b else
          if core.option.Option.is_none x.supplied then (do
            let r ← eval.query.graph.GraphBuilder.end_node b
            let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) av x.node
            let v1 ← eval.query.graph.own_parts heap x
            eval.query.graph.GraphBuilder.chain_to r.2 i2 (alloc.vec.Vec.deref v1) r.1)
          else ok b)
        let i2 ← i + 1#usize
        ok (cont (b1, i2))) ⦃ _ ⦄
      refine spec_bind hstep ?_
      rintro b1 ⟨A', E', I'⟩
      rw [hi2, bind_ok, spec_ok]
      dsimp only
      rw [hi2']
      exact ⟨⟨by omega, A', E', I'⟩, by omega⟩
    · simp only [hc, ↓reduceIte, spec_ok]
      have : i.val = a.givens.length := by
        have : ¬ i.val < cl.givens.val.length := by simpa [alloc.vec.Vec.len] using hc
        omega
      rw [this] at I
      exact ⟨A, E, I⟩
  · refine ⟨by simp, ⟨edgeRuns a, []⟩, a.nodes, hb.rep, le_refl _, by simp [givenRuns],
      (fun _ => by simp), (fun m hm => by rw [hb.noEnd] at hm; cases hm), hb.ctx, ?_, ?_, ?_, ?_⟩
    · simpa [edgeRuns, QueryGraphKnown.ne, hb.noEnd] using Nat.add_le_add_right hb.nodes 1
    · simpa [edgeRuns, QueryGraphKnown.ne, hb.noEnd] using Nat.add_le_add_right hb.keys 1
    · exact hb.pats
    · exact hb.edges

/-- Actual pre-pruning state of the Pending producer. -/
def NeededBuild (heap : eval.heap.Heap) (cl : eval.query.machine.Closed) (a : AClosed)
    (g : eval.query.graph.KeyGraph)
    (start : eval.query.graph.GraphBuilder) (av : alloc.vec.Vec Usize)
    (ctx raw : eval.query.graph.GraphBuilder) : Prop :=
  ∃ A E, eval.query.graph.GraphBuilder.new = ok start ∧
    eval.query.graph.contexts heap start cl = ok (av,ctx) ∧
    eval.query.graph.needed_graph_loop heap cl.givens ctx av 0#usize = ok raw ∧
    NeedInv a a.givens.length raw A E ∧ eval.query.graph.GraphBuilder.finish raw = ok g

/-- **`needed_graph` refines `closedGraph a neededSel`** (C6a): from the closure `Pending` that
`ClosedRep` relates to `a`, with the chains of `a` well formed (`GraphOK`, a field of `ClosedSem`),
the labels of its `given`s names, and room for its size, the graph returned is well formed and spells
exactly the keys that `closedGraph a neededSel` spells, the graph of `closed_needed`. -/
theorem needed_graph_spec_build {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {heap : eval.heap.Heap} {ps : List Place} {cl : eval.query.machine.Closed} {a : AClosed}
    (hw : WfHeap nodes heap) (hrep : ClosedRep vals heap ps cl a) (hok : a.GraphOK)
    (hkind : a.kind = .pending) (hlab : ∀ g ∈ a.givens, g.label < nameLimit)
    (hroom : NeededCapacity a) :
    eval.query.graph.needed_graph heap cl ⦃ g =>
      (∃ start av ctx raw,
        NeededBuild heap cl a g start av ctx raw) ∧
      (∃ E, (decodeGraph g).size ≤ neededSize a E) ∧
      GraphWf g ∧ ∀ k, (decodeGraph g).Spells k ↔ (closedGraph a neededSel).Spells k ⦄ := by
  have contextRoom := needed_prefix_capacity hroom 0 0
  simp only [List.take_zero, List.filter_nil, givenRuns, List.map_nil, List.append_nil] at contextRoom
  have hcl : cl.closure = .Pending := by
    have := hrep.kind
    rw [hkind] at this
    cases h : cl.closure with
    | Reaches => rw [h] at this; exact absurd this (by simp [KindRep])
    | Pending => rfl
  unfold eval.query.graph.needed_graph
  rw [hcl]
  refine spec_bind (core.cmp.PartialEq.ne.trait_default.spec _ _ _ ?_) ?_
  · show eval.query.machine.Closure.Insts.CoreCmpPartialEqClosure.eq .Pending .Pending ⦃ _ ⦄
    simp [eval.query.machine.Closure.Insts.CoreCmpPartialEqClosure.eq]
  intro bb hbb
  have hbb' : bb = false := by simpa using hbb
  subst hbb'
  simp only [massert, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, bind_ok]
  obtain ⟨b, hb, hrepb, hbn, hk, hke, hp, he⟩ := spec_imp_exists graphBuilder_new_spec
  rw [hb, bind_ok]
  obtain ⟨⟨av, b2⟩, hc, hat, hc2⟩ := spec_imp_exists
    (contexts_spec hw hrep hok (by omega) hrepb hbn hk hke
      hp he)
  simp only at hat hc2
  show (do
    let r ← eval.query.graph.contexts heap b cl
    let b3 ← eval.query.graph.needed_graph_loop heap cl.givens r.2 r.1 0#usize
    eval.query.graph.GraphBuilder.finish b3) ⦃ _ ⦄
  rw [hc, bind_ok]
  dsimp only
  refine spec_bind (graphCall (needed_loop_spec hw hrep hok hlab hroom hat hc2)) ?_
  rintro b3 ⟨loopEq, A, E, I⟩
  refine spec_mono (graphCall (finish_spells_size I.rep)) ?_
  rintro g ⟨finishEq, size, hwf, hsp⟩
  refine ⟨⟨b,av,b2,b3,A,E,hb,hc,loopEq,I,finishEq⟩,?_⟩
  have hruns := I.runs
  have hnone := I.none
  rw [List.take_length] at hruns hnone
  have count := size.trans (Nat.add_le_add (le_trans (Nat.le_add_right ..) I.nodes) I.edges)
  rw [hruns] at count
  refine ⟨⟨E, count⟩, hwf, fun k => (hsp k).trans (built_spells hok I.hE hruns ?_ ?_ k)⟩
  · intro n hn
    cases hkb : keyGet b3.keys 1 0 0 with
    | none => rw [(I.none hkb).2] at hn; cases hn
    | some m =>
      rw [(I.some m hkb).2] at hn
      simpa using hn
  · rintro ⟨g, hg, hs⟩
    cases hkb : keyGet b3.keys 1 0 0 with
    | none =>
      have := (hnone hkb).1
      rw [List.filter_eq_nil_iff] at this
      exact absurd hs (by simpa using this g hg)
    | some m => rw [(I.some m hkb).2]; simp

theorem needed_graph_spec {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {heap : eval.heap.Heap} {ps : List Place} {cl : eval.query.machine.Closed} {a : AClosed}
    (hw : WfHeap nodes heap) (hrep : ClosedRep vals heap ps cl a) (hok : a.GraphOK)
    (hkind : a.kind = .pending) (hlab : ∀ g ∈ a.givens, g.label < nameLimit)
    (hroom : NeededCapacity a) :
    eval.query.graph.needed_graph heap cl ⦃ g =>
      (∃ E, (decodeGraph g).size ≤ neededSize a E) ∧
      GraphWf g ∧ ∀ k, (decodeGraph g).Spells k ↔ (closedGraph a neededSel).Spells k ⦄ :=
  spec_mono (needed_graph_spec_build hw hrep hok hkind hlab hroom) fun _ h => h.2

/-- `needed_graph_spec` from what `close` establishes for the closure `Pending` (`ClosedSem`): its
kind and the well-formed chains are fields of `ClosedCore`. -/
theorem needed_graph_closed_build {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {heap : eval.heap.Heap} {ps : List Place} {cl : eval.query.machine.Closed} {a : AClosed}
    {w : World} {π₀ : Place} (hw : WfHeap nodes heap) (hrep : ClosedRep vals heap ps cl a)
    (hcl : ClosedSem w a π₀ .pending) (hlab : ∀ g ∈ a.givens, g.label < nameLimit)
    (hroom : NeededCapacity a) :
    eval.query.graph.needed_graph heap cl ⦃ g =>
      (∃ start av ctx raw, NeededBuild heap cl a g start av ctx raw) ∧
      (∃ E, (decodeGraph g).size ≤ neededSize a E) ∧
      GraphWf g ∧ ∀ k, (decodeGraph g).Spells k ↔ (closedGraph a neededSel).Spells k ⦄ := by
  obtain ⟨_, _, hc⟩ := hcl
  exact needed_graph_spec_build hw hrep hc.graph hc.kindEq hlab hroom

theorem needed_graph_closed {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {heap : eval.heap.Heap} {ps : List Place} {cl : eval.query.machine.Closed} {a : AClosed}
    {w : World} {π₀ : Place} (hw : WfHeap nodes heap) (hrep : ClosedRep vals heap ps cl a)
    (hcl : ClosedSem w a π₀ .pending) (hlab : ∀ g ∈ a.givens, g.label < nameLimit)
    (hroom : NeededCapacity a) :
    eval.query.graph.needed_graph heap cl ⦃ g =>
      (∃ E, (decodeGraph g).size ≤ neededSize a E) ∧
      GraphWf g ∧ ∀ k, (decodeGraph g).Spells k ↔ (closedGraph a neededSel).Spells k ⦄ :=
  spec_mono (needed_graph_closed_build hw hrep hcl hlab hroom) fun _ h => h.2

end Lemma.Link.QueryGraph
