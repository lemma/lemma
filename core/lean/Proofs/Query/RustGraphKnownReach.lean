module
public import Proofs.Query.RustGraphKnownStep

/-! Part C6b of goal 5: `reach_graph` (`reach_graph_spec`). For every `given` of the closure, the
chain of its own key to the end node (`own_step_k`), then what `consults_rows` adds with every end
(`Ends::All`). The graph spells exactly `ReachSpells`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable
  Lemma.Link.QueryGraph Lemma.Link.RoomUnit Lemma.Link.QueryClose

section Own

variable {nodes : List ir.program.Node} {vals : List eval.request.ReqVal} {heap : eval.heap.Heap}
  {ps : List Place} {a : AClosed} {g : AGiven} {direct : List BRun} {walks : List WPart}
  {root Lr : Nat} {b : eval.query.graph.GraphBuilder} {A : Built} {E : Nat}

/-- Member insertion after the end and source node have been looked up. Other
graph parts can only reduce the suffixes missing from the member catalogue. -/
theorem member_chain {sel : AGiven → Bool} {gs : List AGiven} (yes : sel g = true)
    (I : PState a (gs.filter sel) direct walks root Lr b A E) (endKey : EN b E)
    {dst fr : Usize} (dest : dst.val = E) (src : fr.val = g.node) (mem : g ∈ a.givens)
    (segs : Slice eval.heap.Seg) (parts : List.Forall₂ SegRep segs.val (ownKey g))
    (endMem : E ∈ A.ends) {N : Nat} (sz : Sz b N)
    (room : N + memberDebit sel gs g + 3 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.chain_to b fr segs dst ⦃ b' =>
      PState a (gs.filter sel ++ [g]) direct walks root Lr b'
        ⟨A.runs ++ [(g.node, (ownKey g).map SegPat.ofSegment, E)], A.ends⟩ E ∧
        Sz b' (N + memberDebit sel gs g) ⦄ := by
  have credit := member_growth I.parts (ownKey g)
  have pay : suffixGrowth A (ownKey g) E 0 + 1 ≤ memberDebit sel gs g := by
    simpa [memberDebit, yes] using Nat.add_le_add_right credit 1
  have tr := parts_add_given I.parts mem endMem
  rw [← src] at tr
  have := sz.nodes
  have := sz.keys
  have := sz.pats
  have := sz.edges
  refine spec_mono (chain_step_budget I endKey dest segs parts (by simp [ownKey])
    (src ▸ I.parts.ok.2.2 g mem) tr _ pay ⟨by omega, by omega, by omega, by omega⟩) ?_
  rintro b' ⟨next, en, -, ns, ks, ps, es, -⟩
  rw [src] at next
  exact ⟨next, sz.chain en ns ks ps es⟩

/-- **The own key of a `given`**: the end node, then the chain of its key from the node of its
context to it, followed by `k`. -/
theorem own_step_k (hw : WfHeap nodes heap) {x : eval.query.machine.GivenAt} {g : AGiven}
    (hg : GivenRep vals heap ps x g) (hgm : g ∈ a.givens) (hl : g.label < nameLimit)
    {av : alloc.vec.Vec Usize} (hat : av.val.map (·.val) = List.range a.nodes)
    {gs : List AGiven} (I : PState a (gs.filter allSel) direct walks root Lr b A E) {N : Nat} (hSz : Sz b N)
    (ownRoom : g.inst.length + 2 ≤ Usize.max) (hroom : N + memberDebit allSel gs g + 3 ≤ Usize.max)
    {β : Type} {k : eval.query.graph.GraphBuilder → Result β} {Q : β → Prop}
    (hk : ∀ b', PState a (gs.filter allSel ++ [g]) direct walks root Lr b'
        ⟨A.runs ++ [(g.node, (ownKey g).map SegPat.ofSegment, E)], [E]⟩ E ∧
        Sz b' (N + memberDebit allSel gs g) → k b' ⦃ Q ⦄) :
    (do
      let r ← eval.query.graph.GraphBuilder.end_node b
      let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) av x.node
      let v ← eval.query.graph.own_parts heap x
      let s := alloc.vec.Vec.deref v
      let b' ← eval.query.graph.GraphBuilder.chain_to r.2 i s r.1
      k b') ⦃ Q ⦄ := by
  have hn := hSz.nodes
  have hkk := hSz.keys
  have hp := hSz.pats
  have he := hSz.edges
  have hgn : g.node < a.nodes := I.parts.ok.2.2 g hgm
  have hxn : x.node.val = g.node := hg.1
  refine spec_bind (end_step I ⟨by omega, by omega⟩) ?_
  rintro ⟨e, b1⟩ ⟨hE, I1, hEN, h1, h2, h3, h4, -⟩
  dsimp only at hE I1 hEN h1 h2 h3 h4 ⊢
  have hS1 : Sz b1 N := hSz.end h1 h2 h3 h4
  obtain ⟨u, hu, huv⟩ := at_getElem? hat (j := x.node.val) (by omega)
  rw [vec_index_ok hu, bind_ok]
  refine spec_bind (own_parts_spec hw hg hl ownRoom) ?_
  intro v1 hv1
  have hκ : List.Forall₂ SegRep (alloc.vec.Vec.deref v1).val (ownKey g) := by
    simpa [alloc.vec.Vec.deref] using hv1
  have hu' : u.val = g.node := by rw [huv, hxn]
  refine spec_bind (member_chain (sel := allSel) rfl I1 hEN hE hu' hgm (alloc.vec.Vec.deref v1)
    hκ (by simp) hS1 hroom) ?_
  exact hk

end Own

/-! ## The loop -/

/-- The fields of a world, a heap, a builder, the members walked and the index: the state of the
loops of `reach_graph` and `known_graph`. -/
def RS (W : eval.query.world.World) (heap : eval.heap.Heap) (b : eval.query.graph.GraphBuilder)
    (walked : eval.table.KeyTable) (i : Usize) :=
  (W.ctx.program, W.ctx.annotations, W.ctx.tables, W.ctx.request, W.kind, W.rows_limit, W.depth_limit, W.table, W.canon, W.swaps, W.finished, W.waiting, W.asked, W.wanted, W.runs, W.gives, W.classes, W.reached, W.renamer, W.depths, W.globals, W.global_sets, heap, b, walked, i)

/-- The fields of a world, a heap and a builder: the result of those loops. -/
def RD (W : eval.query.world.World) (heap : eval.heap.Heap) (b : eval.query.graph.GraphBuilder) :=
  (W.ctx.program, W.ctx.annotations, W.ctx.tables, W.ctx.request, W.kind, W.rows_limit, W.depth_limit, W.table, W.canon, W.swaps, W.finished, W.waiting, W.asked, W.wanted, W.runs, W.gives, W.classes, W.reached, W.renamer, W.depths, W.globals, W.global_sets, heap, b)

theorem sum_take_succ {gs : List AGiven} {i : Nat} {g : AGiven} (h : gs[i]? = some g)
    (f : AGiven → Nat) : ((gs.take (i + 1)).map f).sum = ((gs.take i).map f).sum + f g := by
  rw [List.take_add_one, h]
  simp

theorem sum_take_le (gs : List AGiven) (i : Nat) (f : AGiven → Nat) :
    ((gs.take i).map f).sum ≤ (gs.map f).sum := by
  have h := congrArg (fun l => (l.map f).sum) (List.take_append_drop i gs)
  simp only [List.map_append, List.sum_append] at h
  omega

theorem take_succ_of {gs : List AGiven} {i : Nat} {g : AGiven} (h : gs[i]? = some g) :
    gs.take (i + 1) = gs.take i ++ [g] := by
  rw [List.take_add_one, h]
  rfl

theorem filter_take_succ' {gs : List AGiven} {i : Nat} {g : AGiven} (h : gs[i]? = some g)
    (p : AGiven → Bool) :
    (gs.take (i + 1)).filter p = (gs.take i).filter p ++ (if p g then [g] else []) := by
  rw [take_succ_of h, List.filter_append]
  congr 1
  cases hp : p g <;> simp [hp]

theorem length_le_sum (gs : List AGiven) (f : AGiven → Nat) (h : ∀ g ∈ gs, 1 ≤ f g) :
    gs.length ≤ (gs.map f).sum := by
  induction gs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := h x (by simp)
    have := ih (fun g hg => h g (by simp [hg]))
    omega

/-- The state after the first `i` givens. Direct keys and walked members are charged once. -/
structure LP (nodes : List ir.program.Node) (w : World) (L : Limits) (heap0 : eval.heap.Heap)
    (a : AClosed) (sel : AGiven → Bool) (ends : eval.query.graph.Ends) (steps : Nat)
    (N0 i : Nat) (heap : eval.heap.Heap) (b : eval.query.graph.GraphBuilder)
    (walked : eval.table.KeyTable) : Prop where
  le : i ≤ a.givens.length
  hx : HeapExtends heap0 heap
  hw : WfHeap nodes heap
  cells : heap.cells.val.length ≤ heap0.cells.val.length
  st : ∃ direct walks A E, PState a ((a.givens.take i).filter sel) direct walks w.ctx.prog.root
    L.rows b A E ∧ Sz b (N0 + givenBudget sel w.ctx steps (a.givens.take i) + rowParts (emittedPool w.ctx L a) direct) ∧
    DirSem w L (a.givens.take i) ends direct ∧ WalkSem w L (a.givens.take i) ends walks
  wk : WalkedSem w (a.givens.take i) walked

/-- The state at a call to consults_rows, after the optional own chain. -/
structure Consultation where
  index : Nat
  x : eval.query.machine.GivenAt
  givenAt : AGiven
  heap : eval.heap.Heap
  before : eval.query.graph.GraphBuilder
  walked : eval.table.KeyTable
  last : eval.heap.Heap
  out : eval.query.graph.GraphBuilder
  updated : eval.table.KeyTable

structure Consulted (nodes : List ir.program.Node) (W : eval.query.world.World) (w : World)
    (L : Limits) (base : eval.heap.Heap) (cl : eval.query.machine.Closed) (a : AClosed)
    (ends : eval.query.graph.Ends) (v : Consultation) : Prop where
  concrete : cl.givens.val[v.index]? = some v.x
  abstractGiven : a.givens[v.index]? = some v.givenAt
  ext : HeapExtends base v.heap
  cells : v.heap.cells.val.length ≤ base.cells.val.length
  wf : WfHeap nodes v.heap
  supplied : SuppliedRep W.ctx.request.values.val v.heap v.x.supplied v.givenAt.supplied
  source : ∀ rv, v.givenAt.supplied = some rv → ∃ k, w.ctx.req k = some rv
  prior : WalkedSem w (a.givens.take v.index) v.walked
  call : eval.query.graph.consults_rows W v.heap v.before v.x v.walked ends =
    ok (W,v.last,v.out,v.updated)
  site : ConsultSite W w.ctx L v.givenAt ends v.walked v.out

/-- Every consultation, in order, threading the actual heap and walked index.
The first builder argument of each call already includes its own member step. -/
inductive Consultations (nodes : List ir.program.Node) (W : eval.query.world.World) (w : World)
    (L : Limits) (base : eval.heap.Heap) (cl : eval.query.machine.Closed) (a : AClosed)
    (ends : eval.query.graph.Ends) (first : eval.table.KeyTable) (P : Consultation → Prop) :
    Nat → eval.heap.Heap → eval.table.KeyTable → Prop
  | start : Consultations nodes W w L base cl a ends first P 0 base first
  | step (v : Consultation) :
      Consultations nodes W w L base cl a ends first P v.index v.heap v.walked →
      Consulted nodes W w L base cl a ends v → P v →
      Consultations nodes W w L base cl a ends first P (v.index + 1) v.last v.updated

section Loop

variable {nodes : List ir.program.Node} {W : eval.query.world.World} {w : World} {L : Limits}
  {heap : eval.heap.Heap} {ps : List Place} {cl : eval.query.machine.Closed} {a : AClosed}

/-- **The loop of `reach_graph`.** -/
theorem reach_loop_spec (hC : CEnv nodes W w L heap ps)
    (hrep : ClosedRep W.ctx.request.values.val heap ps cl a)
    (hlab : ∀ g ∈ a.givens, g.label < nameLimit)
    (hgd : ∀ g ∈ a.givens, g.place.frame.instance.definition = g.definition)
    (hgc : ∀ g ∈ a.givens, ∀ rv, g.supplied = some rv → ∃ k, w.ctx.req k = some rv)
    {av : alloc.vec.Vec Usize} (hat : av.val.map (·.val) = List.range a.nodes) {N0 : Nat}
    (hroom : N0 + givenBudget allSel w.ctx (TW W w.ctx L.rows) a.givens + rowBudget w.ctx L a + 6 ≤ Usize.max)
    (hheap : heap.cells.val.length < Usize.max)
    {b0 : eval.query.graph.GraphBuilder} {walked0 : eval.table.KeyTable}
    (I0 : LP nodes w L heap a allSel .All (TW W w.ctx L.rows) N0 0 heap b0 walked0) :
    eval.query.graph.reach_graph_loop W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished W.waiting W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths W.globals W.global_sets heap cl.givens b0 av walked0 0#usize ⦃ y =>
      ∃ heap' b' walked', y = RD W heap' b' ∧
        LP nodes w L heap a allSel .All (TW W w.ctx L.rows) N0 a.givens.length heap' b' walked' ∧
        Consultations nodes W w L heap cl a .All walked0 (fun _ => True) a.givens.length
          heap' walked' ⦄ := by
  have hGl : cl.givens.val.length = a.givens.length := hrep.givens.length_eq
  have hnl : a.givens.length ≤ givenBudget allSel w.ctx (TW W w.ctx L.rows) a.givens :=
    by unfold givenBudget; omega
  unfold eval.query.graph.reach_graph_loop
  apply loop.spec_decr_nat
    (measure := fun s => a.givens.length - s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val)
    (inv := fun s => ∃ (heap' : eval.heap.Heap) (b' : eval.query.graph.GraphBuilder)
      (walked' : eval.table.KeyTable) (i : Usize), s = RS W heap' b' walked' i ∧
      LP nodes w L heap a allSel .All (TW W w.ctx L.rows) N0 i.val heap' b' walked' ∧
      Consultations nodes W w L heap cl a .All walked0 (fun _ => True) i.val heap' walked')
  · rintro s ⟨heap', b', walked', i, rfl, hI, visits⟩
    simp only [RS]
    unfold eval.query.graph.reach_graph_loop.body
    have hmax : 4294967295 ≤ Usize.max := by scalar_tac
    obtain ⟨hle, hx, hw, hcl, ⟨direct, walks, A, E, I, hS, hD, hW⟩, hwk⟩ := hI
    by_cases hc : i < alloc.vec.Vec.len cl.givens
    · simp only [hc, ↓reduceIte]
      have hc' : i.val < a.givens.length := by
        rw [← hGl]; simpa [alloc.vec.Vec.len] using hc
      obtain ⟨x, hxg⟩ : ∃ x, cl.givens.val[i.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hrep' := closedRep_mono hx hrep
      obtain ⟨g, hgi, hg⟩ := forall₂_getElem? hrep'.givens hxg
      have hgm : g ∈ a.givens := List.mem_of_getElem? hgi
      rw [vec_index_ok hxg, bind_ok]
      have htk := take_succ_of hgi
      have hsG := givenBudget_snoc allSel w.ctx (TW W w.ctx L.rows) (a.givens.take i.val) g rfl hwk
      rw [← htk] at hsG
      have hlG := givenBudget_take allSel w.ctx (TW W w.ctx L.rows) a.givens (i.val + 1)
      have cap : rowParts (emittedPool w.ctx L a) direct ≤ rowBudget w.ctx L a := rowParts_le _
      have hfil := filter_take_succ' hgi allSel
      simp only [allSel, ↓reduceIte] at hfil
      have path := QueryCanon.pathRep_length_le hw hg.2.2.1
      have idx := Lists.path_lt hg.2.2.1
      refine own_step_k hw hg hgm (hlab g hgm) hat I hS (by omega) (by omega) ?_
      rintro b2 ⟨I2, hS2⟩
      refine spec_bind (graphCall (cons_step (hC.mono hx hw) hg hgm (hgd g hgm) (hgc g hgm) .All hwk
        (by simp; omega) I2 (hS2.mono (by omega) : Sz _ (N0 + givenBudget allSel w.ctx (TW W w.ctx L.rows) (a.givens.take i.val) + memberDebit allSel (a.givens.take i.val) g + rowParts (emittedPool w.ctx L a) direct)) hD hW (by omega) (by omega))) ?_
      rintro ⟨W', heap3, b3, walked3⟩ ⟨call, hW', hx3, hw3, hc3, site, direct', walks', A', E', I3, hS3, hD3,
        hW3, hwk3⟩
      dsimp only at hW' hx3 hw3 hc3 I3 hS3 hD3 hW3 hwk3 ⊢
      subst hW'
      obtain ⟨i7, hi7, hi7v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi7]
      show (do
        let i7 ← ok i7
        ok (cont (RS W' heap3 b3 walked3 i7))) ⦃ _ ⦄
      rw [bind_ok, spec_ok]
      have hi7' : i7.val = i.val + 1 := by simpa using hi7v
      refine ⟨⟨heap3, b3, walked3, i7, rfl, ⟨by omega, heapExtends_trans hx hx3, hw3, ?_,
        ⟨direct', walks', A', E', ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact hc3.trans hcl
      · rw [hi7', hfil]; exact I3
      · rw [hi7', hsG]; exact hS3.mono (by omega)
      · rw [hi7', htk]; exact hD3
      · rw [hi7', htk]; exact hW3
      · rw [hi7', htk]; exact hwk3
      · rw [hi7']
        exact .step ⟨i.val,x,g,heap',b2,walked',heap3,b3,walked3⟩ visits
          ⟨hxg,hgi,hx,hcl,hw,hg.2.2.2.2.2.2.1,hgc g hgm,hwk,call,site⟩ trivial
      · show a.givens.length - i7.val < a.givens.length - i.val
        omega
    · simp only [hc, ↓reduceIte, spec_ok]
      have : i.val = a.givens.length := by
        have : ¬ i.val < cl.givens.val.length := by simpa [alloc.vec.Vec.len] using hc
        omega
      rw [this] at I hS hD hW hwk visits
      exact ⟨heap', b', walked', rfl, ⟨le_refl _, hx, hw, hcl, ⟨direct, walks, A, E, I, hS, hD, hW⟩,
        hwk⟩, visits⟩
  · exact ⟨heap, b0, walked0, 0#usize, rfl, I0, .start⟩

/-- The keys of the parts of a loop of all the `given`s: the closure graph of the own keys that
`sel` keeps, the row keys and the open walks with the ends. -/
theorem lp_spells {nodes : List ir.program.Node} {w : World} {L : Limits} {heap0 : eval.heap.Heap}
    {a : AClosed} {sel : AGiven → Bool} {ends : eval.query.graph.Ends} {steps : Nat}
    {N0 : Nat} {heap : eval.heap.Heap} {b : eval.query.graph.GraphBuilder}
    {walked : eval.table.KeyTable}
    (h : LP nodes w L heap0 a sel ends steps N0 a.givens.length heap b walked) :
    ∃ A, BuilderRep b A ∧ ∀ k, A.Spells k ↔ (closedGraph a sel).Spells k ∨
      RowsSpelled w.ctx L a (EndsF w.ctx.prog w.ctx.ann ends) (EndsSel w.ctx.prog ends) k := by
  obtain ⟨direct, walks, A, E, I, -, hD, hW⟩ := h.st
  rw [List.take_length] at I hD hW
  refine ⟨A, I.rep, fun k => ?_⟩
  rw [parts_spells I.parts rfl k, hD k, hW k]
  unfold RowsSpelled
  constructor
  · rintro (h | ⟨g, hg, h⟩ | ⟨g, hg, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hg, Or.inl h⟩
    · exact Or.inr ⟨g, hg, Or.inr h⟩
  · rintro (h | ⟨g, hg, h | h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨g, hg, h⟩)
    · exact Or.inr (Or.inr ⟨g, hg, h⟩)

/-- The invariant before the first `given`: the builder of the contexts and the edges. -/
theorem lp_init {nodes : List ir.program.Node} {w : World} {L : Limits} {heap : eval.heap.Heap}
    {a : AClosed} (sel : AGiven → Bool) (ends : eval.query.graph.Ends) (steps : Nat)
    (hw : WfHeap nodes heap) (hok : a.GraphOK) (h0 : ∀ e ∈ a.edges, e.2.2 ≠ 0)
    {b : eval.query.graph.GraphBuilder} (hb : CtxBuilt a a.edges b) {walked : eval.table.KeyTable}
    (hwe : walked.entries.val = []) (hwf : WfKeyTable walked) :
    LP nodes w L heap a sel ends steps (a.nodes + runCharge (edgeRuns a) + 1) 0 heap b walked := by
  have hne : ne b = 1 := by unfold ne; rw [hb.noEnd 0 0]; simp
  have := hb.nodes; have := hb.keys; have := hb.pats; have := hb.edges
  simp only [runCharge, edgeRuns, List.length_map] at *
  refine ⟨Nat.zero_le _, heapExtends_refl _, hw, by simp, ⟨[], [], _, _,
    by simpa using pstate_init hok h0 hb, ⟨by simp; omega, by simp; omega, by simp; omega,
      by simp; omega⟩, by simpa using dirSem_nil w L ends, by simpa using walkSem_nil w L ends⟩,
    hwf, fun d l => ?_, by simp [hwe]⟩
  simp [QueryWorld.keyGet_nil hwe]

/-- The Reach producer retains its own walked table through the loop.
The Rust result discards it and keeps the pruned graph. -/
def ReachBuild (nodes : List ir.program.Node) (W : eval.query.world.World) (w : World) (L : Limits)
    (heap : eval.heap.Heap) (cl : eval.query.machine.Closed) (a : AClosed)
    (g : eval.query.graph.KeyGraph) (last : eval.heap.Heap)
    (start : eval.query.graph.GraphBuilder) (av : alloc.vec.Vec Usize)
    (ctx : eval.query.graph.GraphBuilder) (kt : eval.table.KeyTable) (raw : eval.query.graph.GraphBuilder) : Prop :=
  ∃ walked, eval.query.graph.GraphBuilder.new = ok start ∧
    eval.query.graph.contexts heap start cl = ok (av,ctx) ∧ eval.table.KeyTable.new = ok kt ∧
    eval.query.graph.reach_graph_loop W.ctx.program W.ctx.annotations W.ctx.tables
      W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished W.waiting
      W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths W.globals W.global_sets
      heap cl.givens ctx av kt 0#usize = ok (RD W last raw) ∧
    LP nodes w L heap a allSel .All (TW W w.ctx L.rows) (a.nodes + runCharge (edgeRuns a) + 1)
      a.givens.length last raw walked ∧
    Consultations nodes W w L heap cl a .All kt (fun _ => True) a.givens.length last walked ∧
    eval.query.graph.GraphBuilder.finish raw = ok g

/-- **`reach_graph`** keeps the world and the heap size, and
builds a well formed graph that spells exactly `ReachSpells` of the closure `Reaches` that
`ClosedRep` relates to `a`. -/
theorem reach_graph_spec_build (hC : CEnv nodes W w L heap ps)
    (hrep : ClosedRep W.ctx.request.values.val heap ps cl a) (hok : a.GraphOK)
    (hkind : a.kind = .reaches) (h0 : ∀ e ∈ a.edges, e.2.2 ≠ 0)
    (hlab : ∀ g ∈ a.givens, g.label < nameLimit)
    (hgd : ∀ g ∈ a.givens, g.place.frame.instance.definition = g.definition)
    (hgc : ∀ g ∈ a.givens, ∀ rv, g.supplied = some rv → ∃ k, w.ctx.req k = some rv)
    (hroom : a.nodes + runCharge (edgeRuns a) + 1 + givenBudget allSel w.ctx (TW W w.ctx L.rows) a.givens + rowBudget w.ctx L a + 6 ≤ Usize.max)
    (hheap : heap.cells.val.length < Usize.max) :
    eval.query.graph.reach_graph W heap cl ⦃ r =>
      (∃ start av ctx kt raw,
        ReachBuild nodes W w L heap cl a r.1 r.2.2 start av ctx kt raw) ∧
      r.2.1 = W ∧ HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧
      r.2.2.cells.val.length ≤ heap.cells.val.length ∧
      GraphWf r.1 ∧ ∀ k, (decodeGraph r.1).Spells k ↔ ReachSpells w.ctx L a k ⦄ := by
  have hcl : cl.closure = .Reaches := by
    have := hrep.kind
    rw [hkind] at this
    cases h : cl.closure with
    | Reaches => rfl
    | Pending => rw [h] at this; exact absurd this (by simp [KindRep])
  unfold eval.query.graph.reach_graph
  rw [hcl]
  refine spec_bind (core.cmp.PartialEq.ne.trait_default.spec _ _ _ ?_) ?_
  · show eval.query.machine.Closure.Insts.CoreCmpPartialEqClosure.eq .Reaches .Reaches ⦃ _ ⦄
    simp [eval.query.machine.Closure.Insts.CoreCmpPartialEqClosure.eq]
  intro bb hbb
  have hbb' : bb = false := by simpa using hbb
  subst hbb'
  simp only [massert, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, bind_ok]
  obtain ⟨b, hb, hrepb, hbn, hk, hke, hp, he⟩ := spec_imp_exists graphBuilder_new_spec
  rw [hb, bind_ok]
  obtain ⟨⟨av, b2⟩, hc, hat, hc2⟩ := spec_imp_exists
    (contexts_spec hC.hw hrep hok (by omega) hrepb hbn hk hke hp he)
  simp only at hat hc2
  rw [hc, bind_ok]
  obtain ⟨kt, hkt, hkte, hktw⟩ := QueryWorld.keyTable_new_ok
  rw [hkt]
  change (Std.bind (ok kt) _) ⦃ _ ⦄
  rw [bind_ok]
  refine spec_bind (graphCall (reach_loop_spec hC hrep hlab hgd hgc hat hroom hheap
    (lp_init allSel .All (TW W w.ctx L.rows) hC.hw hok h0 hc2 hkte hktw))) ?_
  rintro y ⟨loopEq, heap', b', walked', rfl, hLP, visits⟩
  show (do
    let kg ← eval.query.graph.GraphBuilder.finish b'
    ok (kg, W, heap')) ⦃ _ ⦄
  obtain ⟨A, hA, hsp⟩ := lp_spells hLP
  refine spec_bind (graphCall (finish_spells hA)) ?_
  rintro kg ⟨finishEq, hwf, hk⟩
  rw [spec_ok]
  refine ⟨⟨b,av,b2,kt,b',walked',hb,hc,hkt,loopEq,hLP,visits,finishEq⟩,?_⟩
  refine ⟨rfl, hLP.hx, hLP.hw, hLP.cells,
    hwf, fun k => ?_⟩
  rw [hk k, hsp k]
  rfl

theorem reach_graph_spec (hC : CEnv nodes W w L heap ps)
    (hrep : ClosedRep W.ctx.request.values.val heap ps cl a) (hok : a.GraphOK)
    (hkind : a.kind = .reaches) (h0 : ∀ e ∈ a.edges, e.2.2 ≠ 0)
    (hlab : ∀ g ∈ a.givens, g.label < nameLimit)
    (hgd : ∀ g ∈ a.givens, g.place.frame.instance.definition = g.definition)
    (hgc : ∀ g ∈ a.givens, ∀ rv, g.supplied = some rv → ∃ k, w.ctx.req k = some rv)
    (hroom : a.nodes + runCharge (edgeRuns a) + 1 + givenBudget allSel w.ctx (TW W w.ctx L.rows) a.givens + rowBudget w.ctx L a + 6 ≤ Usize.max)
    (hheap : heap.cells.val.length < Usize.max) :
    eval.query.graph.reach_graph W heap cl ⦃ r =>
      r.2.1 = W ∧ HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧
      r.2.2.cells.val.length ≤ heap.cells.val.length ∧
      GraphWf r.1 ∧ ∀ k, (decodeGraph r.1).Spells k ↔ ReachSpells w.ctx L a k ⦄ :=
  spec_mono (reach_graph_spec_build hC hrep hok hkind h0 hlab hgd hgc hroom hheap) fun _ h => h.2

/-- The `given`s of a closure have the definition of the instance of their place, and each supplied value comes from a request key. -/
theorem givens_ok {c : Ctx} {A : Annotations} {L : Limits} {a : AClosed} {π₀ : Place}
    {kind : ClosureKind} {time : Nat → Place → Nat} {etime : Nat × Key × Nat → Nat}
    (hc : ClosedCore (c.widening A L) a π₀ kind time etime) :
    (∀ g ∈ a.givens, g.place.frame.instance.definition = g.definition) ∧
    (∀ g ∈ a.givens, ∀ rv, g.supplied = some rv → ∃ k, c.req k = some rv) := by
  refine ⟨fun g hg => ?_, fun g hg rv hrv => ?_⟩
  · obtain ⟨Φ, l, fb, hp, -, -, -, -, hd, -⟩ := (hc.givens g).mp hg
    rw [hp, hd]
  · obtain ⟨Φ, l, fb, -, -, -, -, -, -, -, hs, -⟩ := (hc.givens g).mp hg
    rw [hs] at hrv
    split at hrv
    · exact ⟨_, hrv⟩
    · cases hrv

/-- **`reach_graph` refines `Reach`** (C6b): from the closure `Reaches` of the place of an entry of
an answer that `ClosedRep` relates to `a` (`ClosedSem`, what `close` establishes), the graph that
`reach_graph` builds spells exactly the keys that `Reach` gives for the place. -/
theorem reach_graph_closed {c : Ctx} {A : Annotations} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hcl : ClosedSem (c.widening A L) a e.place .reaches)
    (hC : CEnv nodes W (c.widening A L) L heap ps)
    (hrep : ClosedRep W.ctx.request.values.val heap ps cl a)
    (hlab : ∀ g ∈ a.givens, g.label < nameLimit)
    (hroom : a.nodes + runCharge (edgeRuns a) + 1 + givenBudget allSel c (TW W c L.rows) a.givens + rowBudget c L a + 6 ≤
      Usize.max)
    (hheap : heap.cells.val.length < Usize.max) :
    eval.query.graph.reach_graph W heap cl ⦃ r =>
      r.2.1 = W ∧ HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧
      r.2.2.cells.val.length ≤ heap.cells.val.length ∧
      GraphWf r.1 ∧ ∀ k, (decodeGraph r.1).Spells k ↔ Reach c A L e.place k ⦄ := by
  have hR := closed_reach hS hT he hcl
  obtain ⟨time, etime, hc⟩ := hcl
  obtain ⟨hgd, hgc⟩ := givens_ok hc
  refine spec_mono (reach_graph_spec hC hrep hc.graph hc.kindEq (closed_edge0 hc) hlab hgd hgc
    hroom hheap) ?_
  rintro r ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, h4, h5, fun k => (h6 k).trans (hR k).symm⟩

end Loop

end Lemma.Link.QueryGraphKnown
