module

public import Proofs.Query.Contract
public import Proofs.Query.WorldRep
public import Proofs.Query.EmptyRequest
public import Proofs.Query.StepRoom
public import Proofs.Query.RustWorldNew
public import Proofs.Query.MustSpec
public import Proofs.Machine.Extend
public import Proofs.StepRefinesAll
public import Proofs.Steps.CursorFinal
public import Proofs.Determinism
public import Proofs.Query.NeededGraph
public import Proofs.Query.NeededSited
public import Proofs.Query.KnownGraph
public import Proofs.Query.CloseLoop
public import Proofs.QueryFiniteNeeded
public import Proofs.Machine.Top
public import Proofs.FiniteAnswers

/-! The contracts of the functions that `eval::query` and `eval::must` call, each on the state of
the Rust as the Lean (`WorldRep`, `ClosedRep`), and `QueryCorrect` and `MustCorrect` from them.

- `world_new_spec`: `World::new` is the empty world of its kind.
- `close_spec`: `close` gives the places of `Pending` or `Reaches` from the place, and the `given`s
  among them, or stops for the indices.
- `needed_graph_spec`, `known_graph_spec`: the graphs of the two closures spell `Needed` and `Known`.
- `must_spec`: `must` gives the keys of `Must`, or stops for the indices. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryContract

open Lemma.Link Lemma.Ir Lemma.Link.QueryTop Lemma.Link.HeapSpec

/-- **What `total` leaves** are inputs of `query` and `must`: the heap it returns extends the one it
starts from, the context stands for `c` and is well formed there, and the memo it returns is that of an
answer of its law (`Machine.total_from`, `Machine.memoRep_fun`). -/
theorem inputs_of_total {ctx : eval.context.Ctx} {heap0 heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hrep : CtxRep ctx heap0 c) (hwf : WfCtx ctx heap0) (hinit : InitialHeap c heap0)
    (hrepr : c.Representable) (hδ : c.δ = δRust) (hS : Setup c c.ann)
    (htot : eval.total ctx heap0 = .ok (.Ok memo, heap1))
    (hmemo : MemoRep c ctx.program.exprs.nodes.val heap1 memo es)
    (hplace : PlaceRep ctx.program.exprs.nodes.val heap1 place π) (hent : HasEntry es π) :
    QueryInputs ctx heap1 c memo es place π := by
  obtain ⟨E, hE⟩ := hS.structural.total
  obtain ⟨r, heap', hr, hpost⟩ := Machine.total_from Lemma.Proofs.stepRefines stepCursor_proof
    determinism hrep hwf hinit.2 hrepr hδ hS hE
  rw [htot] at hr
  simp only [ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨es', -, henv, hT⟩ := hpost
  refine ⟨henv.1, henv.2.1, henv.2.2.2.2.2.2.2.1, hrepr, hδ, hS, hmemo, ?_, hplace, hent⟩
  rw [Machine.memoRep_fun hmemo henv.2.2.2.2.2.1]
  exact hT

/-- **`Request::step_room`** of the request of an entry of `total`: room for a step that reads its
values, or a stop for the indices. -/
theorem step_room_spec {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) :
    eval.request.Request.step_room ctx.request ⦃ r =>
      match r with
      | .Ok _ => True
      | .Err s => s = .Index ⦄ := by
  refine spec_mono (Machine.request_step_room_wf hin.wf.2.2.2.1) ?_
  intro r hr
  cases r with
  | Ok u => trivial
  | Err s => exact hr

/-- **`World::new`**: the world of a context, of no place, and for the accepting world a context
whose request supplies nothing. -/
theorem world_new_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (kind : eval.query.world.Kind) (hc : CtxRep ctx heap (worldOf c kind).ctx)
    (hw : WfCtx ctx heap) (hsm : CellsSmall heap) (hk : kind = .Accepting → ctx.request.entries.val = []) :
    eval.query.world.World.new ctx kind ⦃ W => W.ctx = ctx ∧ W.kind = kind ∧
      WorldRep ctx.program.exprs.nodes.val c (worldOf c kind) W heap [] ⦄ :=
  world_new_proof kind hc hw hsm hk

/-- **`close`** from the place of an entry of `total`, in the world of the requests that widen the
request: the places of `Pending` or `Reaches` from it, and the `given`s among them, or a stop for
the indices. The world keeps its context and kind, and stands for the same Lean world with more
places. -/
theorem close_spec {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep ctx.program.exprs.nodes.val c (wide c) W heap ps) (hctx : W.ctx = ctx)
    (hkind : W.kind = .Widening) (hx : HeapExtends heap1 heap)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (k : eval.query.machine.Closure) :
    eval.query.machine.close W heap place k ⦃ r => match r.1 with
      | .Ok cl => HeapExtends heap r.2.2 ∧ WfHeap ctx.program.exprs.nodes.val r.2.2 ∧
          r.2.1.ctx = W.ctx ∧ r.2.1.kind = W.kind ∧ ∃ ps', ps <+: ps' ∧
          WorldRep ctx.program.exprs.nodes.val c (wide c) r.2.1 r.2.2 ps' ∧
          ClosedRep c ctx.request.values.val r.2.2 ps' k π cl
      | .Err s => s = .Index ⦄ := by
  have hT := hin.total
  obtain ⟨e, he, hep⟩ := hin.entry
  subst hep
  have hp := heapExtends_place hx hin.place
  refine spec_mono (CloseLoop.close_full_spec hin.setup hT he hin.representable hin.precision hW
    hkind hwf k (by rw [hctx]) hp) ?_
  rintro ⟨r, W', heap'⟩ hr
  cases r with
  | Err s => exact hr
  | Ok cl =>
    obtain ⟨ps', hst, hc⟩ := hr
    exact ⟨hst.heap, hst.wf, hst.ctx, hst.kind, ps', hst.places, hst.rep, hc⟩

/-- **`needed_graph`** of the closure `Pending` from the place of an entry spells `Needed`. -/
theorem needed_graph_spec {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) {heap : eval.heap.Heap}
    {ps : List Place} (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    {cl : eval.query.machine.Closed} (hcl : ClosedRep c ctx.request.values.val heap ps .Pending π cl) :
    eval.query.graph.needed_graph heap cl ⦃ r => match r with
      | .Ok g => ∀ k, Needed c c.ann π k ↔ (decodeGraph g).Spells k
      | .Err s => s = .Index ⦄ := by
  obtain ⟨hk, xs, -, -, hcl, hgs, hall⟩ := hcl
  have hT := hin.total
  have hS : Setup c c.ann := hin.setup
  obtain ⟨e, he, hep⟩ := hin.entry
  subst hep
  refine spec_mono (QueryGraph.needed_graph_trie hwf cl hk (fun g hg => ?_)) ?_
  · obtain ⟨-, Φ, l, fb, -, -, hp, -⟩ := hgs g hg
    exact ⟨_, hp⟩
  intro r hr
  cases r with
  | Err s => exact hr
  | Ok kg =>
    intro k
    rw [hr k]
    constructor
    · rintro ⟨Φ, l, hp, harg, hm, hreq, -⟩
      obtain ⟨g, hg, hgp⟩ := hall Φ l none hp harg
      obtain ⟨-, Φ', l', fb', hps, -, hpath, -, hlab, hfb, hsup, -⟩ := hgs g hg
      rw [hgp] at hps
      simp only [Option.some.injEq, Place.mk.injEq, Expr.given.injEq] at hps
      obtain ⟨rfl, rfl, rfl⟩ := hps
      refine ⟨g, hg, by simp [hfb], ?_, Φ.instance.path, hpath, by rw [hlab]; exact hm⟩
      cases hsv : g.supplied with
      | none => rfl
      | some v =>
        exfalso
        rw [hsv] at hsup
        obtain ⟨rv, hrv, -⟩ := hsup
        have hne : c.req (Φ.keyOf l) ≠ none := by rw [hrv]; simp
        rw [Key.eq_of_matches (QuerySimGiven.no_zero_of_req hS.intake hne) hm] at hreq
        exact hne hreq
    · rintro ⟨g, hg, hfb, hsup, κ, hκ, hm⟩
      obtain ⟨hxs, Φ, l, fb, hps, harg, hpath, -, hlab, hfb', hsup', -⟩ := hgs g hg
      have hκe : κ = Φ.instance.path := given_pathRep_functional hκ hpath
      subst hκe
      have hfb0 : fb = none := by
        cases fb with
        | none => rfl
        | some _ => simp [hfb] at hfb'
      subst hfb0
      have hp : Pending (c.widening c.ann) e.place ⟨Φ, .given l none⟩ :=
        (hcl _).mp ⟨_, hxs, hps⟩
      rw [hlab] at hm
      rw [hsup] at hsup'
      refine ⟨Φ, l, hp, harg, hm, ?_, NeededSited.reached_rowsSited hS hT he
        (QueryFinitePattern.finP_pending_reaches hp) l hm⟩
      by_cases hz : Segment.position 0 ∈ Φ.instance.path
      · exact QueryFinitePattern.finP_unsupplied hS.intake
          (QueryFiniteNeeded.finN_reaches hT he
            (QueryFinitePattern.finP_pending_reaches hp)).instance'.holds hz hm
      · rw [Key.eq_of_matches (Frame.keyOf_no_zero hz) hm]
        exact hsup'

/-- **`known_graph`** of the closure `Reaches` from the place of an entry spells `Known`. -/
theorem known_graph_spec {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep ctx.program.exprs.nodes.val c (wide c) W heap ps) (hctx : W.ctx = ctx)
    (hkind : W.kind = .Widening) (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    {cl : eval.query.machine.Closed} (hcl : ClosedRep c ctx.request.values.val heap ps .Reaches π cl) :
    eval.query.graph.known_graph W heap cl ⦃ r => match r.1 with
      | .Ok g => ∀ k, Known c c.ann π k ↔ (decodeGraph g).Spells k
      | .Err s => s = .Index ⦄ := by
  obtain ⟨hk, xs, -, -, hcl, hgs, hall⟩ := hcl
  have hT := hin.total
  have hS : Setup c c.ann := hin.setup
  obtain ⟨e, he, hep⟩ := hin.entry
  subst hep
  rw [← hctx] at hgs
  refine spec_mono (QueryGraph.known_graph_lang hW hkind hwf hS hin.representable hin.precision hk
    (fun g hg => (hgs g hg).2)) ?_
  rintro ⟨r, W'⟩ ⟨hr, -⟩
  cases r with
  | Err s => exact hr
  | Ok kg =>
  intro k
  rw [hr k, Closure.known_iff hS hT he k, Closure.reach_iff hS hT he k]
  -- a `given` reached from the place of the entry is a `given` of the closure, and back
  have hfwd : ∀ (P : Frame → Nat → Prop), (∃ Φ l fb, Reaches (c.widening c.ann) e.place
      ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧ P Φ l) →
      ∃ g ∈ cl.givens.val, ∃ Φ l fb, ps[g.place.val]? = some ⟨Φ, .given l fb⟩ ∧
        Φ.instance.argument l = none ∧ P Φ l := by
    rintro P ⟨Φ, l, fb, hr, hb, hp⟩
    obtain ⟨g, hg, hpg⟩ := hall Φ l fb hr hb
    exact ⟨g, hg, Φ, l, fb, hpg, hb, hp⟩
  have hbwd : ∀ (P : Frame → Nat → Prop), (∃ g ∈ cl.givens.val, ∃ Φ l fb,
      ps[g.place.val]? = some ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧ P Φ l) →
      ∃ Φ l fb, Reaches (c.widening c.ann) e.place ⟨Φ, .given l fb⟩ ∧
        Φ.instance.argument l = none ∧ P Φ l := by
    rintro P ⟨g, hg, Φ, l, fb, hpg, hb, hp⟩
    exact ⟨Φ, l, fb, (hcl _).mp ⟨_, (hgs g hg).1, hpg⟩, hb, hp⟩
  constructor
  · rintro (h | ⟨hq, h⟩)
    · exact Or.inl (hfwd _ h)
    · exact Or.inr ⟨hq, hfwd _ h⟩
  · rintro (h | ⟨hq, h⟩)
    · exact Or.inl (hbwd _ h)
    · exact Or.inr ⟨hq, hbwd _ h⟩

/-- **`must`** at the place of an entry of `total`, in the world of the requests that a plan may
accept: the keys of `Must`, or a stop for the indices. -/
theorem must_spec {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) {W : eval.query.world.World}
    (hW : WorldRep ctx.program.exprs.nodes.val c (worldOf c .Accepting) W heap1 [])
    (hkind : W.kind = .Accepting) :
    eval.query.machine.must W heap1 place ⦃ r =>
      match r.1 with
      | .Ok mk => MustGood c π r.2.2 mk
      | .Err s => s = .Index ⦄ := by
  have hT := hin.total
  obtain ⟨e, he, rfl⟩ := hin.entry
  exact MustLoop.must_entry_spec hin.setup hT he hin.representable hin.precision hW hkind
    hin.wf.2.2.1 hin.place

/-- **`query` is correct** (`QueryCorrect`), from the contracts of the functions it calls. -/
theorem queryCorrect_holds : QueryCorrect := by
  intro ctx heap1 c memo es place π hin
  obtain ⟨hrep1, hwf1c, hsm1, -⟩ := _root_.id hin
  have hn : WfExprs ctx.program.exprs.nodes.val := hwf1c.1.1
  have hwf1 : WfHeap ctx.program.exprs.nodes.val heap1 := hwf1c.2.2.1
  have hmemo := hin.memo
  have hplace := hin.place
  have hent := hin.entry
  obtain ⟨o, ho, hpo⟩ := spec_imp_exists (Machine.index_of_spec hn hwf1 hmemo hplace)
  have hnone : o.isNone = false := by
    cases o with
    | none =>
      obtain ⟨e, he, hep⟩ := hent
      exact absurd hep (hpo.1.mp rfl e he)
    | some _ => rfl
  have hroom := Machine.run_room_ok hin.rep hin.representable
  obtain ⟨r1, hr1, hp1⟩ := spec_imp_exists (step_room_spec hin)
  have hcw : CtxRep ctx heap1 (worldOf c .Widening).ctx := hrep1
  obtain ⟨W, hWn, hWctx, hWk, hW⟩ := spec_imp_exists
    (world_new_spec (heap := heap1) (c := c) .Widening hcw hwf1c hsm1 (fun h => by cases h))
  unfold eval.query
  simp only [ho, core.option.Option.is_none, hnone, hroom, hr1, hWn, bind_ok, massert,
    Bool.false_eq_true, not_false_eq_true, ite_true, core.result.Result.Insts.CoreOpsTry.branch]
  cases r1 with
  | Err s =>
    refine ⟨.Err s, heap1, by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from], hp1⟩
  | Ok u =>
    obtain ⟨⟨r2, W1, heap2⟩, hc2, hres2⟩ :=
      spec_imp_exists (close_spec hin hW hWctx hWk (heapExtends_refl heap1) hwf1
        (place := place) .Pending)
    simp only [hc2, bind_ok, uncurry]
    cases r2 with
    | Err s =>
      exact ⟨.Err s, heap2, by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from], hres2⟩
    | Ok cl =>
      obtain ⟨hext2, hwf2, hctx2, hkind2, ps2, -, hW2, hres2⟩ := hres2
      obtain ⟨r1', hg1, hgood1⟩ := spec_imp_exists (needed_graph_spec (heap := heap2) hin hwf2 hres2)
      simp only [hg1, bind_ok]
      cases r1' with
      | Err s =>
        exact ⟨.Err s, heap2, by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from], hgood1⟩
      | Ok g1 =>
      obtain ⟨⟨r3, W2, heap3⟩, hc3, hres3⟩ :=
        spec_imp_exists (close_spec (W := W1) (heap := heap2) hin hW2 (hctx2.trans hWctx) (hkind2.trans hWk) hext2 hwf2
          (place := place) .Reaches)
      simp only [hc3, bind_ok, uncurry]
      cases r3 with
      | Err s =>
        exact ⟨.Err s, heap3, by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from], hres3⟩
      | Ok cl' =>
        obtain ⟨-, hwf3, hctx3, hkind3, ps3, -, hW3, hres3⟩ := hres3
        obtain ⟨⟨r5, W3⟩, hg2, hgood2⟩ := spec_imp_exists
          (known_graph_spec (W := W2) (heap := heap3) hin hW3 ((hctx3.trans hctx2).trans hWctx)
            ((hkind3.trans hkind2).trans hWk) hwf3 hres3)
        simp only [hg2, bind_ok]
        cases r5 with
        | Err s =>
          exact ⟨.Err s, heap3, by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from], hgood2⟩
        | Ok g2 =>
          exact ⟨.Ok (g1, g2), heap3, by simp, hgood1, hgood2⟩

/-- **`must` is correct** (`MustCorrect`), from the contracts of the functions it calls. -/
theorem mustCorrect_holds : MustCorrect := by
  intro ctx heap1 c memo es place π hin
  obtain ⟨hrep1, hwf1c, hsm1, -⟩ := _root_.id hin
  have hn : WfExprs ctx.program.exprs.nodes.val := hwf1c.1.1
  have hwf1 : WfHeap ctx.program.exprs.nodes.val heap1 := hwf1c.2.2.1
  have hmemo := hin.memo
  have hplace := hin.place
  have hent := hin.entry
  obtain ⟨o, ho, hpo⟩ := spec_imp_exists (Machine.index_of_spec hn hwf1 hmemo hplace)
  have hnone : o.isNone = false := by
    cases o with
    | none =>
      obtain ⟨e, he, hep⟩ := hent
      exact absurd hep (hpo.1.mp rfl e he)
    | some _ => rfl
  have hcw : CtxRep (mustCtx ctx) heap1 (worldOf c .Accepting).ctx :=
    ⟨hrep1.1, hrep1.2.1, emptyRequest_rep heap1⟩
  have hwfm : WfCtx (mustCtx ctx) heap1 :=
    ⟨hwf1c.1, hwf1c.2.1, hwf1c.2.2.1, emptyRequest_wf heap1, hwf1c.2.2.2.2⟩
  obtain ⟨W, hWn, hWctx, hWk, hW⟩ := spec_imp_exists
    (world_new_spec (heap := heap1) (c := c) .Accepting hcw hwfm hsm1
      (fun _ => by simp [mustCtx, emptyRequest, alloc.vec.Vec.new]))
  obtain ⟨⟨r, W1, heap2⟩, hm, hgood⟩ := spec_imp_exists
    (must_spec (W := W) hin hW hWk)
  unfold eval.must
  simp only [ho, core.option.Option.is_none, hnone, request_new_eq, bind_ok, massert,
    Bool.false_eq_true, not_false_eq_true, ite_true]
  have hnew : eval.query.world.World.new { ctx with request := emptyRequest }
      eval.query.world.Kind.Accepting = ok W := hWn
  simp only [hnew, bind_ok, hm, uncurry]
  exact ⟨r, heap2, rfl, hgood⟩

/-! ## `QueryRefines` and `MustRefines` -/

open Classical in
/-- The work of the answer for every place of the request, which bounds the heap that `total` leaves
(`total_cells`). -/
noncomputable def totalWork (c : Ctx) : Nat :=
  if h : ∃ E, TotalLaw c E then Machine.machineWork c h.choose else 0

/-- `total` leaves at most the cells of the work of its answer. -/
theorem total_cells {ctx : eval.context.Ctx} {heap heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap)
    (hinit : InitialHeap c heap) (hrepr : c.Representable) (hδ : c.δ = δRust) (hS : Setup c c.ann)
    (htot : eval.total ctx heap = .ok (.Ok memo, heap1)) :
    heap1.cells.val.length ≤ totalWork c := by
  have h : ∃ E, TotalLaw c E := hS.structural.total
  rw [totalWork, dite_eq_left h]
  have hE := h.choose_spec
  generalize h.choose = E at hE ⊢
  obtain ⟨r, heap', hr, hpost⟩ := Machine.total_run Lemma.Proofs.stepRefines stepCursor_proof
    determinism hrep hwf hinit hrepr hδ hS hE
  rw [htot] at hr
  simp only [ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨es, -, hT, hcells⟩ := hpost
  have hp : es.Perm E := (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ hT.1.1)
    (List.Nodup.of_map _ hE.1.1)).mpr (Lemma.Ir.TotalLaw.unique hT hE)
  have hl := hp.length_eq
  have hs := Machine.supSum_le_ref (c := c) (E := E) hT.1.1
    (fun e he => ⟨e, hp.mem_iff.mp he, rfl⟩)
  rw [hl] at hcells
  simp only [Machine.machineWork, Nat.add_mul]
  omega

/-- `query` meets its contract for every work that covers the cells `total` leaves and those of
`q`. -/
theorem queryRefines_of {W : Works} {q : Ctx → Annotations → Place → Nat}
    (hW : ∀ c π, totalWork c + q c c.ann π ≤ W.query c c.ann π)
    (hc : QueryCorrect) (hw : QueryWork q) : QueryRefines W := by
  intro ctx heap heap1 c memo es place π h1 h2 h3 h4 h5 h6 h7 _ h9 h10 h11
  have hin := inputs_of_total h1 h2 h3 h4 h5 h6 h7 h9 h10 h11
  obtain ⟨r, heap2, hr, hg⟩ := hc _ _ _ _ _ _ _ hin
  have hlt : 64 * W.query c c.ann π < 2 ^ Usize.numBits → ∃ a, r = .Ok a := fun hlt =>
    hw _ _ _ _ _ _ _ hin (by
      have := total_cells h1 h2 h3 h4 h5 h6 h7
      have := hW c π
      omega) r heap2 hr
  refine ⟨r, heap2, hr, ?_, hlt⟩
  cases r with
  | Err s => exact ⟨hg, fun h => by obtain ⟨_, h'⟩ := hlt h; cases h'⟩
  | Ok g => exact hg

/-- `must` meets its contract for every work that covers the cells `total` leaves and those of
`m`. -/
theorem mustRefines_of {W : Works} {m : Ctx → Annotations → Place → Nat}
    (hW : ∀ c π, totalWork c + m c c.ann π ≤ W.must c c.ann π)
    (hc : MustCorrect) (hw : MustWork m) : MustRefines W := by
  intro ctx heap heap1 c memo es place π h1 h2 h3 h4 h5 h6 h7 _ h9 h10 h11
  have hin := inputs_of_total h1 h2 h3 h4 h5 h6 h7 h9 h10 h11
  obtain ⟨r, heap2, hr, hg⟩ := hc _ _ _ _ _ _ _ hin
  have hlt : 64 * W.must c c.ann π < 2 ^ Usize.numBits → ∃ a, r = .Ok a := fun hlt =>
    hw _ _ _ _ _ _ _ hin (by
      have := total_cells h1 h2 h3 h4 h5 h6 h7
      have := hW c π
      omega) r heap2 hr
  refine ⟨r, heap2, hr, ?_, hlt⟩
  cases r with
  | Err s => exact ⟨hg, fun h => by obtain ⟨_, h'⟩ := hlt h; cases h'⟩
  | Ok mk =>
    cases mk with
    | All => exact hg
    | Keys ks => exact hg

end Lemma.Link.QueryContract
