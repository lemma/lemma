module
public import Proofs.Query.GivenTrace

/-! **`given_rules` in the ledger**
(`given_rules_L`), charged by its exact count of cells per call (`givenDr`).

At a `given` that no argument binds, `given_rules` calls `supplies` twice (once inside `unsettled`),
each with at most two pushes. Normalization can allocate only on the first call and only
when the path contains a zero position (`supplies_cells_paid`). It also calls `path_push` of the key of the member twice more (one in
`unsettled`, `unsettled_cells_held`, one in `given_rules`), `supplied_rules` when the place is
opened (`supplied_outcomes`, `9`: `supplied_rules_cells`), and `given_rows` when the request gives
rows to a list of rows (two cells a row of a table among the lists of the abstract step,
`given_rows_spec`). These are charged to the open run. The reads (`given_reads`) make no cell of
the run: the units a supplied value names are walked (`WalkWildL`, a walk premise: the walk
makes hash-consed objects and places, not run cells), the size frames are hash-consed objects
(`make_frame_new`, `wl_newObjs`), the places are ids (`id_L`), and the fallback is recalled
(`recall_L`, the renamer's cells). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.RoomLedger Lemma.Ir.Room

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {rs : Runs}

/-- **Premise: the walk of a unit in the ledger, with the flags**:
`WalkWildL` with `StpF` for `Stp`: the walk also keeps the records of the finished places, finishes
only the places `recall` materializes (`FinMat`) and decides no place (`NoDec`). The compute chain
takes this form, so that `compute` keeps `FinMat` and `NoDec` (`ComputeLedger`). -/
def WalkWildF (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (ctx : eval.context.Ctx) (w : World) (wid : Bool) (T : List Key)
    (Wu : Key → Prop) : Prop :=
  ∀ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (rs : Runs)
    (root : Usize) (R : Key), W.ctx = ctx → RequestRep heap ctx.request w.ctx.req →
    WfHeap nodes heap → CellsSmall heap → WL nodes P A N U heapB w wid T rs W heap ps →
    PathRep heap root.val R → Segment.position 0 ∉ R → Wu R →
    eval.query.world.World.walk W heap root true ⦃ r =>
      (P.queryRoom A N ≤ roomCap → KeyWalkRun AppRun RowRun MergeRun ListRun W heap root true r) ∧
      CellsSmall r.2.2 ∧
      ∃ ps', ReadStep P A N nodes w wid T W heap ps r.2.1 r.2.2 ps' ∧
        WL nodes P A N U heapB w wid T rs r.2.1 r.2.2 ps' ∧
        (Sited w R → ReadSlots nodes W.ctx w wid T (WalkDem w (ToUnit R)) ps ps') ∧
        match r.1 with
        | .Ok x => AtKeyW nodes w r.2.2 ps' true R x.1.val ∧ ReadsOk ps' x.2 ∧
            (∀ ρ, Holds ps' x.2 ρ ↔ LRd w true R R.length ρ)
        | .Err q => ∃ σ, PlaceRep nodes r.2.2 q σ ∧ WalkDem w (WTo true R) σ ∧ Unfin r.2.1 ps' σ ⦄

/-- **What the ledger needs of a unit `(ml, ul)` read along `R`**: the size frame of every instance
at a key that matches `R` is an object of the universe, and the place of the size there a place of
the universe (`unit_reads_of` interns the frame and gives the place an id). -/
def UnitCover (U : Univ) (w : World) (R : Key) (ml ul : Nat) : Prop :=
  ∀ κ I xs, Key.Matches κ R → AInstanceAt w κ I xs →
    SObj.frame I.sizeFrame ∈ U.obj ∧ (⟨I.sizeFrame, .sizeOf ml ul⟩ : Place) ∈ U.places

/-! ## `unit_reads_of` in the ledger -/

/-- What the loop of `unit_reads_of` gives, in the ledger. -/
abbrev UnitLoopDoneL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (states : Children) (expr : Usize) (out0 : eval.query.table.IdSet) (ml ul : Nat)
    (r : WTup (eval.heap.Heap × eval.query.table.IdSet)) : Prop :=
  ∃ (W' : eval.query.world.World) (heap' : eval.heap.Heap) (out : eval.query.table.IdSet)
    (ps' : List Place), r = tup W' (heap', out) ∧
    (P.queryRoom A N ≤ roomCap → SizePrefix SmallReads states expr W0 heap0 out0 states.val.length W' heap' out) ∧
    ReadStep P A N nodes w wid T W0 heap0 ps0 W' heap' ps' ∧
    (∀ p ∈ ps', p ∈ ps0 ∨ (InternAt nodes W0.ctx w wid T p ∧ SQ nodes heap0 ps0 states.val (UnitP ml ul) states.val.length J0 p)) ∧
    WL nodes P A N U heapB w wid T rs W' heap' ps' ∧ CellsSmall heap' ∧ ReadsOk ps' out ∧
    (∀ ρ, Holds ps' out ρ ↔ Holds ps0 out0 ρ ∨
      SQ nodes heap0 ps0 states.val (UnitP ml ul) states.val.length J0 ρ)

/-- **The loop of `unit_reads_of` in the ledger**: each state's reads, and the size of the unit at
its instance (a new frame object, a place of the universe). -/
theorem unit_loop_L {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {T : List Key} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place}
    (hw0 : WfHeap nodes heap0) (hcs0 : CellsSmall heap0)
    (h0 : WL nodes P A N U heapB w wid T rs W0 heap0 ps0)
    {states : alloc.vec.Vec eval.query.world.Reached} {ml ul : Nat}
    (hst : ∀ x ∈ states.val, ∃ I, InstanceRep nodes heap0 x.«instance».val I)
    (hcov : ∀ x ∈ states.val, ∀ I, InstanceRep nodes heap0 x.«instance».val I →
      SObj.frame I.sizeFrame ∈ U.obj ∧ (⟨I.sizeFrame, .sizeOf ml ul⟩ : Place) ∈ U.places)
    (hsr : ReadsAll ps0 states.val) {out0 : eval.query.table.IdSet} (hout : ReadsOk ps0 out0)
    {expr : Usize} (hex : ExprRep nodes expr.val (.sizeOf ml ul))
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.unit_reads_of_loop W0 heap0 states out0 expr 0#usize ⦃
      UnitLoopDoneL nodes P A N U heapB w wid T rs W0 heap0 ps0 states expr out0 ml ul ⦄ := by
  unfold eval.query.world.World.unit_reads_of_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet × Usize =>
      states.val.length + 1 - q.2.2.2.val)
    (inv := fun q => ∃ ps', q.2.2.2.val ≤ states.val.length ∧
      (P.queryRoom A N ≤ roomCap → SizePrefix SmallReads states expr W0 heap0 out0 q.2.2.2.val q.1 q.2.1 q.2.2.1) ∧
      ReadStep P A N nodes w wid T W0 heap0 ps0 q.1 q.2.1 ps' ∧
      (∀ p ∈ ps', p ∈ ps0 ∨ (InternAt nodes W0.ctx w wid T p ∧ SQ nodes heap0 ps0 states.val (UnitP ml ul) states.val.length J0 p)) ∧
      WL nodes P A N U heapB w wid T rs q.1 q.2.1 ps' ∧ CellsSmall q.2.1 ∧ ReadsOk ps' q.2.2.1 ∧
      (∀ ρ, Holds ps' q.2.2.1 ρ ↔ Holds ps0 out0 ρ ∨
        SQ nodes heap0 ps0 states.val (UnitP ml ul) q.2.2.2.val J0 ρ))
  · rintro ⟨W1, heap1, out, i⟩ ⟨ps1, hi, prefixRun, hS1, prior, hl1, hsm1, hout1, hh1⟩
    dsimp only at hi hS1 hl1 hsm1 hout1 hh1 ⊢
    unfold eval.query.world.World.unit_reads_of_loop.body
    have hL1 := wl_load hl1 hS1.wf hf
    unfold wlR at hL1
    have hp01 : ps0.length ≤ ps1.length := hS1.pre.length_le
    by_cases hlt : i < alloc.vec.Vec.len states
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < states.val.length := by simpa using hlt
      obtain ⟨x, hx⟩ : ∃ x, states.val[i.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hx, bind_ok]
      have hxm : x ∈ states.val := List.mem_of_getElem? hx
      obtain ⟨I, hI0⟩ := hst x hxm
      obtain ⟨hcO, hcP⟩ := hcov x hxm I hI0
      have hI1 := gv_instanceRep_ext hS1.ext hI0
      obtain ⟨frame, heap2, hfr, hst2, hfrr, hnew⟩ := make_frame_new (o := none) (ol := none) hwe
        hS1.wf (by omega) hI1 trivial
      have hsm2 := make_frame_small (o := none) (ol := none) hwe hS1.wf (by omega) hI1 trivial hfr
        hsm1
      rw [hfr, bind_ok]
      have hl2 : WL nodes P A N U heapB w wid T rs W1 heap2 ps1 :=
        wl_newObjs hl1 hst2.1 hnew (fun o ho => by rw [ho]; exact hcO)
      have hS2 := ReadStep.of_stp_same (P := P) (A := A) (N := N) (Stp.heap hl1.rep hst2).1
      obtain ⟨xs, hxs, hxl⟩ := hout1
      obtain ⟨ys, hys, hyl⟩ := hsr x hxm
      have hxlen := readsOk_length hxs hxl
      have hylen := readsOk_length hys hyl
      refine spec_bind (with_call (idSet_insert_all_spec hxs hys (by omega))) ?_
      rintro ⟨b, out1⟩ ⟨joinCall,-, hout1'⟩
      have hp : PlaceRep nodes heap2 { frame := frame, expr := expr }
          ⟨I.sizeFrame, .sizeOf ml ul⟩ := ⟨hfrr, hex⟩
      step with with_call (id_slots_L hf hwe hst2.2.1 hl2 hp hcP (by omega)) as
        ⟨sid, W3, lookup, ps3, change, hS3, hid, hl3⟩
      have growth (p : Place) (mem : p ∈ ps3) : p ∈ ps0 ∨ (InternAt nodes W0.ctx w wid T p ∧
          SQ nodes heap0 ps0 states.val (UnitP ml ul) states.val.length J0 p) := by
        rcases change with rfl | ⟨fresh,rfl⟩
        · exact prior p mem
        rcases List.mem_append.mp mem with old | newSlot
        · exact prior p old
        cases List.mem_singleton.mp newSlot
        exact .inr ⟨⟨W1,heap2,ps1,_,sid,W3,hS1.ctx,hl2.rep,hp,lookup,fresh,hid,hl3.rep⟩,
          i.val,hlt',x,I,hx,hI0,.inr rfl⟩
      have hL3 := wl_load hl3 hst2.2.1 hf
      unfold wlR at hL3
      have hzl : (idUnion xs ys).length ≤ xs.length + ys.length := idUnion_length
      refine spec_bind (with_call (idSet_insert_spec hout1' sid (by omega))) ?_
      rintro ⟨b2, out2⟩ ⟨insertCall,-, hout2⟩
      have hsl := states.property
      obtain ⟨i2, hi2e, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      rw [hi2e]
      show (do let i2 ← (ok i2 : Result Usize); ok (cont (W3, heap2, out2, i2))) ⦃ _ ⦄
      rw [bind_ok, spec_ok]
      have hp13 : ps1 <+: ps3 := hS3.1.pre
      have hp03 : ps0 <+: ps3 := hS1.pre.trans hp13
      have paidMid : ReadsOk ps3 out1 := by
        refine ⟨_,hout1',fun y hy => ?_⟩
        rcases mem_idUnion.mp hy with old | more
        · exact lt_of_lt_of_le (hxl y old) hp13.length_le
        · exact lt_of_lt_of_le (hyl y more) hp03.length_le
      have paidOut : ReadsOk ps3 out2 := by
        refine ⟨_,hout2,?_⟩
        intro y hy
        have hy' : y ∈ idUnion xs ys ∨ y = sid.val := by
          split at hy
          · exact Or.inl hy
          · simpa using hy
        rcases hy' with hy' | rfl
        · rcases mem_idUnion.mp hy' with hy' | hy'
          · exact lt_of_lt_of_le (hxl y hy') hp13.length_le
          · exact lt_of_lt_of_le (hyl y hy') hp03.length_le
        · exact (List.getElem?_eq_some_iff.mp hid).1
      refine ⟨⟨ps3, show i2.val ≤ _ by omega, ?_, hS1.trans (hS2.trans hS3), growth, hl3, hsm2,
        paidOut, ?_⟩, show _ - i2.val < _ by omega⟩
      · intro plan
        have cap := (givenCounts hf hl3 hst2.2.1 plan).2
        change SizePrefix _ _ _ _ _ _ i2.val _ _ _
        rw [hi2']
        exact .next (prefixRun plan) hx hfr
          (Machine.GlobalBytes.rootWrite hfr (givenCounts hf hl3 hst2.2.1 plan).1) joinCall ⟨ps3,cap,paidMid⟩ lookup insertCall ⟨ps3,cap,paidOut⟩
      · intro ρ
        rw [hi2', holds_ins hout1' hout2 hid, holds_idUnion hxs hys hout1',
          holds_iff hp13 ⟨xs, hxs, hxl⟩, holds_iff hp03 ⟨ys, hys, hyl⟩, hh1 ρ, sq_succ hx hI0]
        simp only [or_assoc]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : i.val = states.val.length := by
        have : ¬ i.val < states.val.length := by simpa using hlt
        omega
      refine ⟨W1, heap1, out, ps1, rfl, by rw [← hie]; exact prefixRun, hS1, prior, hl1, hsm1, hout1, fun ρ => ?_⟩
      rw [← hie]
      exact hh1 ρ
  · refine ⟨ps0, by simp, fun plan => .start ⟨ps0,(givenCounts hf h0 hw0 plan).2,hout⟩, ReadStep.refl hw0 h0.rep, (fun _ h => .inl h), h0, hcs0, hout, fun ρ => ?_⟩
    exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' sq_zero)⟩

/-- What `World::unit_reads_of` gives, in the ledger. -/
def UnitOutL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (R : Key)
    (ml ul : Nat)
    (r : core.result.Result eval.query.table.IdSet eval.outcome.Place × eval.query.world.World ×
      eval.heap.Heap) : Prop :=
  CellsSmall r.2.2 ∧ ∃ ps', (∀ p ∈ ps', p ∈ ps ∨ ∀ z, UnitSlot nodes W.ctx w wid T (R,ml,ul,z) ps' p) ∧
    ReadStep P A N nodes w wid T W heap ps r.2.1 r.2.2 ps' ∧
    WL nodes P A N U heapB w wid T rs r.2.1 r.2.2 ps' ∧
    match r.1 with
    | .Ok out => ReadsOk ps' out ∧
        ∀ z ρ, Holds ps' out ρ ↔ ∃ xs, UnitReads w (R, ml, ul, z) xs ∧ ρ ∈ xs
    | .Err q => ∃ σ, PlaceRep nodes r.2.2 q σ ∧ WalkDem w (ToUnit R) σ ∧ Unfin r.2.1 ps' σ

/-- **`World::unit_reads_of` in the ledger**: the places reading the unit `(ml, ul)` along `R`
reads (`UnitReads`), or a place on the way that is not finished; the runs are kept (no cell of
the run: the walk is `WalkWildL`'s, the size frames objects of `UnitCover`). -/
theorem unit_reads_of_L {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {ctx : eval.context.Ctx} {T : List Key} {Wu : Key → Prop}
    (hwalk : WalkWildF nodes P A N U heapB ctx w wid T Wu) {W : eval.query.world.World}
    (hctx : W.ctx = ctx) (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place} (hw : WfHeap nodes heap)
    (hcs : CellsSmall heap) (h : WL nodes P A N U heapB w wid T rs W heap ps) {key : Usize}
    {R : Key} (hp : PathRep heap key.val R) (hz : Segment.position 0 ∉ R) (hWu : Wu R)
    {m u : Usize} {ml ul : Nat} (hm : NatRep m ml) (hu : NatRep u ul)
    (hex : ∃ i, ExprRep nodes i (.sizeOf ml ul)) (hcov : UnitCover U w R ml ul)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.unit_reads_of W heap key m u ⦃
      q => (P.queryRoom A N ≤ roomCap → RawUnit W heap key m u q) ∧
      UnitOutL nodes P A N U heapB w wid T rs W heap ps R ml ul q ⦄ := by
  unfold eval.query.world.World.unit_reads_of
  step with with_call (hwalk W heap ps rs key R hctx (hctx ▸ hreq) hw hcs h hp hz hWu) as
    ⟨r, W1, heap1, walk, history, hsm1, ps1, hS1, hl1, origins, hres⟩
  have segments (plan : P.queryRoom A N ≤ roomCap) :=
    pathCopies hw (givenCounts hf h hw plan).1 key _ hp
  have walked (p : Place) (mem : p ∈ ps1) : p ∈ ps ∨ ∀ z, UnitSlot nodes W.ctx w wid T (R,ml,ul,z) ps1 p := by
    by_cases old : p ∈ ps
    · exact .inl old
    obtain ⟨j,atJ⟩ := List.getElem?_of_mem mem
    exact .inr fun _ => .inl ⟨W,heap,ps,key,r,W1,heap1,ps1,j,rfl,h.rep,hp,walk,hS1.rep,hS1.pre,List.prefix_refl _,old,atJ,
      fun site => (origins site p mem).resolve_left old⟩
  cases r with
  | Err q =>
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    exact ⟨fun plan => ⟨_,_,_,_,walk,(segments plan).choose_spec,history plan,rfl⟩,hsm1, ps1, walked, hS1, hl1, hres⟩
  | Ok val =>
    rw [branch_ok', bind_ok]
    obtain ⟨states, out0⟩ := val
    obtain ⟨hat, hout0, hlr⟩ := hres
    dsimp only at hS1 hl1 hat hout0 hlr ⊢
    have hex' : ∃ i, ExprRep W1.ctx.program.exprs.nodes.val i (.sizeOf ml ul) := by
      rw [hS1.ctx, ← hc.nodes]; exact hex
    refine spec_bind (with_call (size_of_expr_rep (hS1.ctx ▸ hc.agree.tables) hm hu hex')) ?_
    rintro expr ⟨exprCall,hexpr⟩
    rw [hS1.ctx, ← hc.nodes] at hexpr
    have hst : ∀ x ∈ states.val, ∃ I, InstanceRep nodes heap1 x.«instance».val I := fun x hx => by
      obtain ⟨J, hJ, -⟩ := hat.1.2.1 x hx
      exact ⟨J, hJ⟩
    have hcv : ∀ x ∈ states.val, ∀ I, InstanceRep nodes heap1 x.«instance».val I →
        SObj.frame I.sizeFrame ∈ U.obj ∧ (⟨I.sizeFrame, .sizeOf ml ul⟩ : Place) ∈ U.places := by
      intro x hx I hI
      obtain ⟨J, hJ, κ, xs, hκ, hA⟩ := hat.1.2.1 x hx
      rw [Lists.instanceFun hI _ hJ]
      exact hcov κ J xs hκ hA
    refine spec_bind (with_call (unit_loop_L hf hwe hS1.wf hsm1 hl1 hst hcv hat.1.1 hout0 hexpr hroom)) ?_
    rintro _ ⟨loopCall,W2, heap2, out, ps2, rfl, prefixRun,hS2, sizes, hl2, hsm2, hout, hh⟩
    show (ok (core.result.Result.Ok out, W2, heap2) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    have covered (p : Place) (mem : p ∈ ps2) : p ∈ ps ∨ ∀ z, UnitSlot nodes W.ctx w wid T (R,ml,ul,z) ps2 p := by
      rcases sizes p mem with earlier | ⟨lookup,source⟩
      · exact (walked p earlier).imp_right fun slot z => (slot z).extend hS2.pre
      exact .inr fun z => .inr ⟨hS1.ctx ▸ lookup,(unitReads_iff hat ml ul z p).mpr (.inr (sq_all.mp source))⟩
    refine ⟨fun plan => ⟨_,_,_,_,walk,(segments plan).choose_spec,history plan,
      expr,out,exprCall,loopCall,prefixRun plan,rfl,ps2,(givenCounts hf hl2 hS2.wf plan).2,hout⟩,
      hsm2, ps2, covered, hS1.trans hS2, hl2, hout, fun z ρ => ?_⟩
    rw [hh ρ, unitReads_iff hat ml ul z ρ, hlr, sq_all]

/-! ## `unit_reads_all` and `request_reads` in the ledger -/

/-- What a function that adds reads gives, in the ledger: the runs kept; on `Ok`, the reads `Rd`
added; on `Err`, a place of which `Er` holds, not finished. -/
def UPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (quiet : Prop) (fresh : List Place → Place → Prop) (S0 Rd Er : Place → Prop)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.IdSet) : Prop :=
  CellsSmall q.2.2.1 ∧ ∃ ps', (quiet → ps' = ps0) ∧ (∀ p ∈ ps', p ∈ ps0 ∨ fresh ps' p) ∧ ReadStep P A N nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧
    WL nodes P A N U heapB w wid T rs q.2.1 q.2.2.1 ps' ∧
    (q.1 = .Ok () → PlacesOf ps' q.2.2.2 (fun σ => S0 σ ∨ Rd σ)) ∧
    (∀ e, q.1 = .Err e → (∃ S, PlacesOf ps' q.2.2.2 S) ∧
      ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧ Er σ)

/-- **The loop of `unit_reads_all` in the ledger** over the named units `fs` (`NamedRep` of `Fs`),
each walked by `WalkWildL` and covered (`UnitCover`). -/
theorem unit_reads_all_L {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {T : List Key} {Wu : Key → Prop} {W0 : eval.query.world.World}
    (hwalk : WalkWildF nodes P A N U heapB W0.ctx w wid T Wu) {heap0 : eval.heap.Heap}
    {ps0 : List Place} (hc : WCtx nodes W0.ctx w) (hreq : RequestRep heap0 W0.ctx.request w.ctx.req)
    (hw0 : WfHeap nodes heap0) (h0 : WL nodes P A N U heapB w wid T rs W0 heap0 ps0)
    (hcs0 : CellsSmall heap0) (fs : Slice (Usize × Usize × Usize))
    {Fs : List (Key × Nat × Nat × Int)} (hfs : List.Forall₂ (NamedRep heap0) fs.val Fs)
    (hok : ∀ f ∈ Fs, UnitOk nodes f ∧ Wu f.1 ∧ UnitCover U w f.1 f.2.1 f.2.2.1)
    {reads0 : eval.query.table.IdSet} {S0 : Place → Prop} (hS0 : PlacesOf ps0 reads0 S0)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.unit_reads_all W0 heap0 fs reads0
      ⦃ q => (P.queryRoom A N ≤ roomCap → UnitHistory RawUnit SmallReads fs (W0,heap0,reads0,0#usize) q) ∧
      UPostL nodes P A N U heapB w wid T rs W0 heap0 ps0 (Fs = []) (fun out p => ∃ f ∈ Fs, UnitSlot nodes W0.ctx w wid T f out p) S0
          (fun σ => ∃ f ∈ Fs, ∃ xs, UnitReads w f xs ∧ σ ∈ xs)
          (fun σ => ∃ f ∈ Fs, WalkDem w (ToUnit f.1) σ) q ⦄ := by
  have hlen : fs.val.length = Fs.length := hfs.length_eq
  have hmax := fs.property
  unfold eval.query.world.World.unit_reads_all eval.query.world.World.unit_reads_all_loop
  apply plannedHistory (P.queryRoom A N ≤ roomCap)
    (measure := fun q => Fs.length + 1 - q.2.2.2.val)
    (inv := fun x => ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
      (reads : eval.query.table.IdSet) (k : Usize), x = (W, heap, reads, k) ∧ k.val ≤ Fs.length ∧ (Fs = [] → ps = ps0) ∧
      (∀ p ∈ ps, p ∈ ps0 ∨ ∃ f ∈ Fs, UnitSlot nodes W0.ctx w wid T f ps p) ∧
      ReadStep P A N nodes w wid T W0 heap0 ps0 W heap ps ∧ WL nodes P A N U heapB w wid T rs W heap ps ∧
      CellsSmall heap ∧
      PlacesOf ps reads (fun σ => S0 σ ∨ ∃ f ∈ Fs.take k.val, ∃ xs, UnitReads w f xs ∧ σ ∈ xs))
  · rintro x ⟨W1, heap1, ps1, reads1, k, rfl, hk, quiet, prior, hS1, hl1, hcs1, hrd1⟩
    dsimp only
    unfold eval.query.world.World.unit_reads_all_loop.body
    by_cases hlt : k < Slice.len fs
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < Fs.length := by
        have : k.val < fs.val.length := by simpa using hlt
        omega
      obtain ⟨e, f, he, hf', hef⟩ := forall₂_getElem?_both hfs (i := k.val) (by omega)
      have hix : Slice.index_usize fs k = ok e := by simp [Slice.index_usize, he]
      rw [hix, bind_ok]
      obtain ⟨i1, i2, i3⟩ := e
      have hmem : f ∈ Fs := List.mem_of_getElem? hf'
      obtain ⟨⟨hz, hex⟩, hWu, hcov⟩ := hok f hmem
      have hp1 : PathRep heap1 i1.val f.1 := pathRep_mono hS1.1.ext hef.1
      have hc1 : WCtx nodes W1.ctx w := hS1.1.ctx ▸ hc
      have hreq1 : RequestRep heap1 W1.ctx.request w.ctx.req := by
        rw [hS1.1.ctx]; exact gv_requestRep_ext hS1.1.ext hreq
      step with with_call (unit_reads_of_L hf hwe hwalk hS1.1.ctx hc1 hreq1 hS1.1.wf hcs1 hl1 hp1 hz hWu
        hef.2.1 hef.2.2 hex hcov hroom) as ⟨r2, W2, heap2,unitCall,trace,hpost⟩
      obtain ⟨hcs2, ps2, slots, hS2, hl2, hres⟩ := hpost
      have covered (p : Place) (mem : p ∈ ps2) : p ∈ ps0 ∨ ∃ f ∈ Fs, UnitSlot nodes W0.ctx w wid T f ps2 p := by
        rcases slots p mem with old | added
        · exact (prior p old).imp_right fun ⟨f,named,slot⟩ => ⟨f,named,slot.extend hS2.pre⟩
        exact .inr ⟨f,hmem,hS1.ctx ▸ added f.2.2.2⟩
      have hL2 := wl_load hl2 hS2.wf hf
      unfold wlR at hL2
      cases r2 with
      | Ok out =>
        obtain ⟨hro, hho⟩ := hres
        rw [branch_ok', bind_ok]
        dsimp only
        step with with_call (placesOf_insert_all (placesOf_mono hS2.pre hrd1) hro (by omega)) as
          ⟨b2, reads2,insertAll, hrd2⟩
        obtain ⟨k2, hk2, hk2v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
        have hk2' : k2.val = k.val + 1 := by simpa using hk2v
        rw [hk2, bind_ok, spec_ok]
        refine ⟨fun plan => .inr ⟨_,_,_,_,_,_,he,unitCall,trace plan,b2,reads2,k2,insertAll,
          ⟨ps2,(givenCounts hf hl2 hS2.wf plan).2,?_⟩,hk2',rfl⟩,⟨W2, heap2, ps2, reads2, k2, rfl, by omega, (fun nil => by simp [nil] at hmem), covered, hS1.trans (hS2), hl2,
          hcs2, ?_⟩, ?_⟩
        · obtain ⟨xs,rep,bound,-⟩ := hrd2
          exact ⟨xs,rep,bound⟩
        · rw [hk2', take_succ_of hf']
          refine placesOf_iff hrd2 (fun σ => ?_)
          rw [hho f.2.2.2 σ]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ((h | ⟨f', hf'', hσ⟩) | ⟨xs, hxs, hσ⟩)
            · exact Or.inl h
            · exact Or.inr ⟨f', Or.inl hf'', hσ⟩
            · exact Or.inr ⟨f, Or.inr rfl, xs, hxs, hσ⟩
          · rintro (h | ⟨f', hf'' | rfl, hσ⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr ⟨f', hf'', hσ⟩)
            · exact Or.inr hσ
        · show Fs.length + 1 - k2.val < Fs.length + 1 - k.val
          omega
      | Err q =>
        obtain ⟨σ, hpq, hwd, hu⟩ := hres
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        refine ⟨fun plan => .inr ⟨_,_,_,_,_,_,he,unitCall,trace plan,rfl⟩,hcs2, ps2, (fun nil => by simp [nil] at hmem), covered, hS1.trans (hS2), hl2, fun h => (nomatch h),
          fun e' he' => ?_⟩
        injection he' with he'
        subst he'
        exact ⟨⟨_,placesOf_mono hS2.pre hrd1⟩,σ, hpq, hu, f, hmem, hwd⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : k.val = Fs.length := by
        have : ¬ k.val < fs.val.length := by simpa using hlt
        omega
      rw [hie, List.take_length] at hrd1
      exact ⟨fun _ => .inl ⟨by rw [hlen]; exact hie,rfl⟩,hcs1, ps1, quiet, prior, hS1, hl1, fun _ => hrd1, fun e he => (nomatch he)⟩
  · refine ⟨W0, heap0, ps0, reads0, 0#usize, rfl, by simp, (fun _ => rfl), (fun _ old => .inl old), ReadStep.refl hw0 h0.rep, h0, hcs0, ?_⟩
    exact placesOf_iff hS0 (fun σ => by simp)

/-- **What the ledger needs of the units a value `RV` names** (when it has the shape of the
member): each is walked (`Wu`) and covered (`UnitCover`). -/
def NamedCover (U : Univ) (w : World) (Wu : Key → Prop) (RV : ReqVal) : Prop :=
  ∀ f, RV.Names f → Wu f.1 ∧ UnitCover U w f.1 f.2.1 f.2.2.1

/-- **`World::request_reads` in the ledger** at the `given` `l` of the frame `frame` (`Φ`) whose
member is `m`, of the request value `RV`. -/
theorem request_reads_L {L : Limits} {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB)
    (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust) (hset : Setup w.ctx w.ctx.ann L)
    {T : List Key} {Wu : Key → Prop} {W : eval.query.world.World}
    (hwalk : WalkWildF nodes P A N U heapB W.ctx w wid T Wu) {heap : eval.heap.Heap}
    {ps : List Place} (hc : WCtx nodes W.ctx w) (hH : WHeap nodes W.ctx heap w)
    (hreq : RequestRep heap W.ctx.request w.ctx.req) (hw : WfHeap nodes heap)
    (h : WL nodes P A N U heapB w wid T rs W heap ps) (hcs : CellsSmall heap)
    {frame l : Usize} {fb : Option Usize} {Φ : Frame} {D : Definition} {m : MemberDecl}
    {ty : ir.syntax.Ty} (hfr : FrameRep nodes heap frame.val Φ)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l.val = some m)
    (hT : TyRep ty m.ty) {rv : Usize} {RV : ReqVal}
    (hRV : ReqValRep W.ctx.request.values.val heap rv.val RV) (hcost : RV.cost + 64 ≤ 2 ^ 32)
    (hNC : Shape w.ctx Φ.instance.definition l.val m.ty RV → NamedCover U w Wu RV)
    {reads : eval.query.table.IdSet} {S0 : Place → Prop} (hS0 : PlacesOf ps reads S0)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.request_reads W heap { frame := frame, l := l, fb := fb } ty rv reads
      ⦃ q => (P.queryRoom A N ≤ roomCap → RequestTrace RawUnit SmallReads W heap ⟨frame,l,fb⟩ ty rv reads q) ∧
      UPostL nodes P A N U heapB w wid T rs W heap ps (Shape w.ctx Φ.instance.definition l.val m.ty RV → ∀ f, ¬ RV.Names f)
          (fun out p => Shape w.ctx Φ.instance.definition l.val m.ty RV ∧ ∃ f, RV.Names f ∧ UnitSlot nodes W.ctx w wid T f out p) S0
          (ReqRead w Φ.instance.definition l.val m.ty RV)
          (ReqErr w Φ.instance.definition l.val m.ty RV) q ⦄ := by
  have hca := hc.agree
  unfold eval.query.world.World.request_reads
  step with with_call (shape_of_member_spec hrep hδ hset hca hH hw hreq hfr hD hm hT hRV hcost) as ⟨b,shape, hb⟩
  have checked := Machine.GlobalBytes.shapeMember
    ⟨w.ctx,hca.prog,hrep.1.2,
      .of_small (Nat.le_of_not_gt fun lt => hset.planned.hsmall (Or.inr (Or.inl lt))),
      hset.planned.haccepted.htyped.2.1⟩ hw
    (memberTypeSpace hrep.1.2 hD hm hT) hRV hcost shape
  cases b with
  | false =>
    have hns : ¬ Shape w.ctx Φ.instance.definition l.val m.ty RV := fun h => by
      simpa using hb.mpr h
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    refine spec_mono (with_call (unit_reads_all_L hf hH.wfExprs hwalk hc hreq hw h hcs
      (alloc.vec.Vec.deref (alloc.vec.Vec.new (Usize × Usize × Usize))) (Fs := [])
      (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.new]) (by simp) hS0 hroom)) ?_
    rintro q ⟨batch,path,hcs', ps', quiet, slots, hS, hl, hok, herr⟩
    refine ⟨fun plan => ⟨false,alloc.vec.Vec.new _,shape,copy_ty_ok ty,checked,rfl,
      Machine.graphRoom (by unfold VecFits; decide) (by decide),batch,path plan⟩,
      hcs', ps', (fun _ => quiet rfl), (fun p mem => .inl (quiet rfl ▸ mem)), hS, hl, fun h => placesOf_iff (hok h) (fun σ => ?_), fun e he => ?_⟩
    · simp only [List.not_mem_nil, false_and, exists_false, or_false, ReqRead]
      exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h'.1 hns)⟩
    · obtain ⟨-,σ, hp, hu, f, hf, -⟩ := herr e he
      cases hf
  | true =>
    have hS := hb.mp rfl
    simp only [↓reduceIte]
    step with with_call (named_spec W.ctx hH.wfReq hRV hcost) as ⟨fs,names,work, hsound, hcomp, hlen⟩
    obtain ⟨Fs, hFs⟩ := exists_forall₂_of (P := fun e f => RV.Names f ∧ NamedRep heap e f) hsound
    have hnm : ∀ f ∈ Fs, RV.Names f := fun f hf => by
      obtain ⟨e, -, he⟩ := forall₂_mem_right hFs hf
      exact he.1
    refine spec_mono (with_call (unit_reads_all_L hf hH.wfExprs hwalk hc hreq hw h hcs
      (alloc.vec.Vec.deref fs) (by simpa [alloc.vec.Vec.deref] using hFs.imp fun _ _ h => h.2)
      (fun f hf => ⟨⟨shape_names_no_zero hS (hnm f hf), shape_names_sizeNode hc hS (hnm f hf)⟩,
        hNC hS f (hnm f hf)⟩) hS0 hroom)) ?_
    rintro q ⟨batch,path,hcs', ps', quiet, slots, hSt, hl, hok, herr⟩
    refine ⟨fun plan => ⟨true,fs,shape,copy_ty_ok ty,checked,⟨names,work⟩,namedRoom hlen hcost,batch,path plan⟩,
      hcs', ps', (fun hn => quiet (List.eq_nil_iff_forall_not_mem.mpr fun f hf => hn hS f (hnm f hf))),
      (fun p mem => (slots p mem).imp_right fun ⟨f,hf,slot⟩ => ⟨hS,f,hnm f hf,slot⟩), hSt, hl, fun h => placesOf_iff (hok h) (fun σ => ?_), fun e he => ?_⟩
    · simp only [ReqRead]
      constructor
      · rintro (h | ⟨f, hf, xs, hxs, hσ⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hS, f, xs, hnm f hf, hxs, hσ⟩
      · rintro (h | ⟨-, f, xs, hn, hxs, hσ⟩)
        · exact Or.inl h
        · obtain ⟨e, he, hef⟩ := hcomp f hn
          obtain ⟨f', hf', -, hef'⟩ := forall₂_mem_left hFs he
          have h1 : f.1 = f'.1 := given_pathRep_functional hef.1 hef'.1
          have h2 : f.2.1 = f'.2.1 := hef.2.1.1.symm.trans hef'.2.1.1
          have h3 : f.2.2.1 = f'.2.2.1 := hef.2.2.1.symm.trans hef'.2.2.1
          obtain ⟨a, b, c, z⟩ := f
          obtain ⟨a', b', c', z'⟩ := f'
          simp only at h1 h2 h3
          subst h1 h2 h3
          exact Or.inr ⟨_, hf', xs, unitReads_pow hxs, hσ⟩
    · obtain ⟨buffers,σ, hp, hu, f, hf, hwd⟩ := herr e he
      exact ⟨buffers,σ, hp, hu, hS, f, hnm f hf, hwd⟩

/-! ## `fallback_elements` and `given_reads` in the ledger -/

/-- A grown heap of the open run in the world ledger, with the step of the rules (`StpF`). -/
theorem wl_grow {T : List Key} {W : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {ps : List Place} {π : Place} {u c : Nat}
    (h : WL nodes P A N U heapB w wid T (rs ++ [(π, u)]) W heap ps) (he : HeapExtends heap heap')
    (hw' : WfHeap nodes heap') (hc : heap'.cells.val.length ≤ heap.cells.val.length + c)
    (hu : u + c ≤ U.dr π) :
    ReadStep P A N nodes w wid T W heap ps W heap' ps ∧
      WL nodes P A N U heapB w wid T (rs ++ [(π, u + c)]) W heap' ps :=
  ⟨ReadStep.of_stp_same ⟨he, hw', rfl, keepsR_refl W, rfl, rfl, List.prefix_refl _,
    worldRep_mono he h.rep⟩, wl_bump h he hc hu⟩

/-- What `fallback_elements` gives in the ledger, the fallback place `fbl`: on `Ok`, the fallback
place finished and the elements and families of its record added when it has an outcome; on `Err`,
the fallback place, not finished. The runs are kept. -/
def FbPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (el : eval.query.world.Elems) (fbl : Option Place) (E0 : Thunk → Prop) (F0 : Place → Prop)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems) : Prop :=
  CellsSmall q.2.2.1 ∧ ∃ ps', (fbl = none → ps' = ps0) ∧
    ReadSlots nodes W0.ctx w wid T (fun src => fbl = some src) ps0 ps' ∧ ReadStep P A N nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧
    WL nodes P A N U heapB w wid T rs q.2.1 q.2.2.1 ps' ∧
    (q.1 = .Ok () →
      (∀ σ, fbl = some σ → ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' σ a) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.elems (fun t => E0 t ∨
        ∃ ρ ∈ fbSrc fbl (recOf nodes q.2.1 q.2.2.1 ps'), t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.families (fun σ => F0 σ ∨
        ∃ ρ ∈ fbSrc fbl (recOf nodes q.2.1 q.2.2.1 ps'),
          σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e → q.2.2.2 = el ∧ ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧ fbl = some σ)

/-- **`World::fallback_elements` in the ledger** (`fallback_elements_R` without a bound on the
load): the fallback place, of the universe of the places, recalled (`recall_L`). -/
theorem fallback_elements_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    (hwe : WfExprs nodes) {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WL nodes P A N U heapB w wid T rs W heap ps) {frame : Usize}
    {fb : Option Usize} {fbl : Option Place}
    (hfb : match fb with
      | none => fbl = none
      | some e => ∃ ρ, fbl = some ρ ∧ PlaceRep nodes heap { frame := frame, expr := e } ρ)
    (hfbU : ∀ σ, fbl = some σ → σ ∈ U.places)
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} {F0 : Place → Prop}
    (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.fallback_elements W heap frame fb el
      ⦃ q => (P.queryRoom A N ≤ roomCap → FallbackTrace ChildRecord W heap frame fb el q) ∧
      FbPostL nodes P A N U heapB w wid T rs W heap ps el fbl E0 F0 q ⦄ := by
  unfold eval.query.world.World.fallback_elements
  cases fb with
  | none =>
    subst hfb
    simp only [spec_ok]
    refine ⟨fun _ => rfl,hcs, ps, (fun _ => rfl), (fun _ mem => .inl mem), ReadStep.refl hw h.rep, h, fun _ => ⟨fun σ hσ => (by cases hσ), ?_, ?_⟩,
      fun e he => (nomatch he)⟩
    · exact thunksOf_iff hE (fun t => by simp [fbSrc])
    · exact placesOf_iff hF (fun σ => by simp [fbSrc])
  | some e =>
    obtain ⟨ρ, rfl, hp⟩ := hfb
    step with with_call (recall_source_L E h64 hf hwe hw hcs h hp (hfbU ρ rfl) hroom) as
      ⟨r, W2, h2, recallCall,source,hcs2, ps2, recalled, hS2, hmem2, hl2, hok2, herr2, hfin2⟩
    have slots : ReadSlots nodes W.ctx w wid T (fun src => some ρ = some src) ps ps2 := by
      exact recalled.readSlots rfl hS2.ctx hS2.wf hl2.rep hl2.choose_spec.fams
    cases r with
    | Err e' =>
      obtain ⟨rfl, hu⟩ := herr2 _ rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨fun _ => ⟨_,recallCall,rfl,rfl⟩,hcs2, ps2, (fun eq => nomatch eq), slots, hS2, hl2, fun h => (nomatch h), fun e2 he2 => ?_⟩
      injection he2 with he2
      subst he2
      exact ⟨rfl,ρ, heapExtends_place hS2.1.ext hp, hu, rfl⟩
    | Ok val =>
      obtain ⟨a2, hra, -, hF2⟩ := hok2 val rfl
      have hR2 : recOf nodes W2 h2 ps2 ρ = a2 := recOf_eq hS2.1.rep.table.2.1 hF2
      rw [branch_ok', bind_ok]
      have hE2 := thunksOf_mono hS2.1.ext hE
      have hF2' := placesOf_mono hS2.1.pre hF
      have hL2 := wl_load hl2 hS2.1.wf hf
      unfold wlR at hL2
      step with with_call (QuerySearch.rep_isEmptyB_spec hra.1) as ⟨b,empty, hb⟩
      cases b with
      | true =>
        simp only [↓reduceIte, spec_ok]
        have he : (recOf nodes W2 h2 ps2 ρ).rep.isEmptyB = true := by rw [hR2, ← hb]
        refine ⟨fun plan => ⟨_,recallCall,source plan _ rfl,true,empty,rfl⟩,hcs2, ps2, (fun eq => nomatch eq), slots, hS2, hl2, fun _ => ⟨fun σ hσ => ?_, ?_, ?_⟩,
          fun e2 he2 => (nomatch he2)⟩
        · injection hσ with hσ
          subst hσ; exact ⟨a2, hF2⟩
        · exact thunksOf_iff hE2 (fun t => by simp [fbSrc, Option.filter, he])
        · exact placesOf_iff hF2' (fun σ => by simp [fbSrc, Option.filter, he])
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have he : (recOf nodes W2 h2 ps2 ρ).rep.isEmptyB = false := by rw [hR2, ← hb]
        have he' : a2.rep.isEmptyB = false := hR2 ▸ he
        step with with_call (elems_add_spec hE2 hF2' hra (by omega) (by omega)) as ⟨el2,add, hE3, hF3⟩
        refine ⟨fun plan => ⟨_,recallCall,source plan _ rfl,false,empty,add⟩,hcs2, ps2, (fun eq => nomatch eq), slots, hS2, hl2, fun _ => ⟨fun σ hσ => ?_, ?_, ?_⟩,
          fun e2 he2 => (nomatch he2)⟩
        · injection hσ with hσ
          subst hσ; exact ⟨a2, hF2⟩
        · exact thunksOf_iff hE3 (fun t => by simp [fbSrc, Option.filter, he', hR2])
        · exact placesOf_iff hF3 (fun σ => by simp [fbSrc, Option.filter, he', hR2])

/-- `GReadsPost` in the ledger: the runs kept and the heap small in place of the bound on the
load. -/
def GReadsPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (d l : Nat) (Tm : Ty) (y : Option ReqVal) (fbl : Option Place) (S0 : Place → Prop)
    (E0 : Thunk → Prop) (F0 : Place → Prop)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.IdSet × eval.query.world.Elems) : Prop :=
  CellsSmall q.2.2.1 ∧ ∃ ps', ((y = none → fbl = none) → (∀ RV, y = some RV → Shape w.ctx d l Tm RV → ∀ f, ¬ RV.Names f) → ps' = ps0) ∧
    (∀ p ∈ ps', p ∈ ps0 ∨ (∃ src, y = none ∧ fbl = some src ∧ ReadDestination nodes W0.ctx w wid T src p) ∨
      ∃ rv f, y = some rv ∧ Shape w.ctx d l Tm rv ∧ rv.Names f ∧ UnitSlot nodes W0.ctx w wid T f ps' p) ∧
    ReadStep P A N nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧
    WL nodes P A N U heapB w wid T rs q.2.1 q.2.2.1 ps' ∧
    (q.1 = .Ok () →
      PlacesOf ps' q.2.2.2.1 (fun σ => S0 σ ∨ ∃ RV, y = some RV ∧ ReqRead w d l Tm RV σ) ∧
      (y = none → ∀ σ, fbl = some σ → ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' σ a) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.2.elems (fun t => E0 t ∨
        (y = none ∧ ∃ ρ ∈ fbSrc fbl (recOf nodes q.2.1 q.2.2.1 ps'),
          t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems)) ∧
      PlacesOf ps' q.2.2.2.2.families (fun σ => F0 σ ∨
        (y = none ∧ ∃ ρ ∈ fbSrc fbl (recOf nodes q.2.1 q.2.2.1 ps'),
          σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families))) ∧
    (∀ e, q.1 = .Err e → (∃ S E F, PlacesOf ps' q.2.2.2.1 S ∧ ThunksOf nodes q.2.2.1 q.2.2.2.2.elems E ∧
        PlacesOf ps' q.2.2.2.2.families F) ∧
      ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      ((y = none ∧ fbl = some σ) ∨ ∃ RV, y = some RV ∧ ReqErr w d l Tm RV σ))

/-- **`World::given_reads` in the ledger** (`given_reads_spec` without a bound on the load): the
runs kept; the fallback place of the universe of the places, the units a value names walked and
covered. -/
theorem given_reads_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust)
    (hset : Setup w.ctx w.ctx.ann L) (hf : UnivFits P A N U Dr heapB) {T : List Key}
    {Wu : Key → Prop} {W : eval.query.world.World}
    (hwalk : WalkWildF nodes P A N U heapB W.ctx w wid T Wu) {heap : eval.heap.Heap}
    {ps : List Place} (hc : WCtx nodes W.ctx w) (hH : WHeap nodes W.ctx heap w)
    (hreq : RequestRep heap W.ctx.request w.ctx.req) (hw : WfHeap nodes heap)
    (h : WL nodes P A N U heapB w wid T rs W heap ps) (hcs : CellsSmall heap)
    {frame l : Usize} {fb : Option Usize} {fbl : Option Place} {Φ : Frame} {D : Definition}
    {m : MemberDecl} {ty : ir.syntax.Ty} (hfr : FrameRep nodes heap frame.val Φ)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l.val = some m)
    (hT : TyRep ty m.ty)
    (hfb : match fb with
      | none => fbl = none
      | some e => ∃ ρ, fbl = some ρ ∧ PlaceRep nodes heap { frame := frame, expr := e } ρ)
    (hfbU : ∀ σ, fbl = some σ → σ ∈ U.places)
    {supplied : Option Usize} {y : Option ReqVal}
    (hsup : (supplied = none ∧ y = none) ∨ ∃ (v : Usize) (x : ReqVal), supplied = some v ∧
      ReqValRep W.ctx.request.values.val heap v.val x ∧ y = some x)
    (hcost : ∀ RV, y = some RV → RV.cost + 64 ≤ 2 ^ 32)
    (hNC : ∀ RV, y = some RV → Shape w.ctx Φ.instance.definition l.val m.ty RV →
      NamedCover U w Wu RV)
    {reads : eval.query.table.IdSet} {S0 : Place → Prop} (hS0 : PlacesOf ps reads S0)
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} {F0 : Place → Prop}
    (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.given_reads W heap { frame := frame, l := l, fb := fb } ty supplied
      reads el ⦃ q => (P.queryRoom A N ≤ roomCap →
        ReadTrace RawUnit SmallReads ChildRecord W heap ⟨frame,l,fb⟩ ty supplied reads el q) ∧
        GReadsPostL nodes P A N U heapB w wid T rs W heap ps Φ.instance.definition l.val
        m.ty y fbl S0 E0 F0 q ⦄ := by
  unfold eval.query.world.World.given_reads
  rcases hsup with ⟨rfl, rfl⟩ | ⟨v, RV, rfl, hRV, rfl⟩
  · dsimp only
    refine spec_bind (with_call (fallback_elements_L E h64 hf hH.wfExprs hw hcs h hfb hfbU hE hF hroom)) ?_
    rintro ⟨r, W1, heap1, el1⟩ ⟨call,trace,hcs1, ps1, quiet, slots, hS1, hl1, hok1, herr1⟩
    dsimp only at hS1 hl1 hcs1 hok1 herr1 ⊢
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨fun plan => ⟨rfl,_,call,trace plan,rfl⟩,hcs1, ps1, (fun fb _ => quiet (fb rfl)), (fun p mem => (slots p mem).imp_right
      fun ⟨src,fb,dest⟩ => .inl ⟨src,rfl,fb,dest⟩), hS1, hl1, fun hO => ?_, fun e he => ?_⟩
    · obtain ⟨hfin, hE1, hF1⟩ := hok1 hO
      refine ⟨placesOf_iff (placesOf_mono hS1.1.pre hS0) (fun σ => by simp), fun _ σ hσ => ?_,
        thunksOf_iff hE1 (fun t => by simp), placesOf_iff hF1 (fun σ => by simp)⟩
      exact hfin σ hσ
    · obtain ⟨rfl,σ, hp, hu, hσ⟩ := herr1 e he
      exact ⟨⟨_,_,_,placesOf_mono hS1.1.pre hS0,thunksOf_mono hS1.1.ext hE,
        placesOf_mono hS1.1.pre hF⟩,σ, hp, hu, Or.inl ⟨rfl, hσ⟩⟩
  · dsimp only
    refine spec_bind (with_call (request_reads_L hf hrep hδ hset hwalk hc hH hreq hw h hcs (fb := fb) hfr hD hm
      hT hRV (hcost RV rfl) (hNC RV rfl) hS0 hroom)) ?_
    rintro ⟨r, W1, heap1, reads1⟩ ⟨call,trace,hcs1, ps1, quiet, slots, hS1, hl1, hok1, herr1⟩
    dsimp only at hS1 hl1 hcs1 hok1 herr1 ⊢
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨fun plan => ⟨rfl,_,call,trace plan,rfl⟩,hcs1, ps1, (fun _ names => quiet (names RV rfl)), (fun p mem => (slots p mem).imp_right
      fun ⟨shape,f,named,slot⟩ => .inr ⟨RV,f,rfl,shape,named,slot⟩), hS1, hl1, fun hO => ?_, fun e he => ?_⟩
    · refine ⟨placesOf_iff (hok1 hO) (fun σ => by simp), fun h => (nomatch h),
        thunksOf_iff (thunksOf_mono hS1.1.ext hE) (fun t => by simp),
        placesOf_iff (placesOf_mono hS1.1.pre hF) (fun σ => by simp)⟩
    · obtain ⟨⟨_,reads⟩,σ, hp, hu, hσ⟩ := herr1 e he
      exact ⟨⟨_,_,_,reads,thunksOf_mono hS1.1.ext hE,
        placesOf_mono hS1.1.pre hF⟩,σ, hp, hu, Or.inr ⟨RV, rfl, hσ⟩⟩

/-! ## `given_rules` in the ledger -/

/-- The canonical root was met on the way to this compute. Its
normalized prefixes are already included in the root catalogue. -/
def GivenRoots (U : Univ) (T : List Key) (π : Place) : Prop :=
  ∀ n, Innermost (Place.path π) n → 0 < n →
    ∀ k, k <+: Demand.zeroToOne ((Place.path π).take n) → SObj.key k ∈ U.robj T

/-- A new normalized prefix cannot precede the first zero. Up to the
last row root it belongs to that root. After it, the application makers
of the active history pay for its key. -/
theorem normalized_prefix {T : List Key} {π : Place} (roots : GivenRoots U T π)
    (active : π ∈ U.activeRuns T) (given : π.expr.IsGiven)
    {heap : eval.heap.Heap} {id : Nat} (path : PathRep heap id (Place.path π))
    (k : Key) (pre : k <+: Demand.zeroToOne (Place.path π)) (fresh : ∀ i, ¬ PathRep heap i k) :
    SObj.key k ∈ U.paidObjs T := by
  let q := (Place.path π).take k.length
  have pq : q <+: Place.path π := List.take_prefix ..
  have eq : k = Demand.zeroToOne q := by
    simpa only [q,Demand.zeroToOne,List.map_take] using List.prefix_iff_eq_take.mp pre
  have zero : Segment.position 0 ∈ q := by
    by_contra absent
    rw [zeroToOne_of_no_zero absent] at eq
    obtain ⟨i,hi⟩ := QueryClose.pathRep_prefix_held path pq
    exact fresh i (eq.symm ▸ hi)
  have pos := List.length_pos_of_mem zero
  have last := innermost_innerOf (Place.path π)
  by_cases before : q.length ≤ innerOf (Place.path π)
  · apply Finset.mem_union_left
    apply roots _ last (by omega)
    rw [eq]
    exact (List.prefix_of_prefix_length_le pq (List.take_prefix _ _) (by
      simpa only [List.length_take] using le_min before pq.length_le)).map _
  · apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨π,Finset.mem_filter.mpr ⟨active,given⟩,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,List.mem_filter.mpr
        ⟨(List.mem_inits _ _).mpr pq,decide_eq_true ⟨zero,?_⟩⟩,congrArg SObj.key eq.symm⟩)⟩
    intro n hn
    exact lt_of_le_of_lt (innermost_max last hn) (by omega)

/-- Deduplicate the fresh keys in the shared object ledger before
charging the three remaining pushes to this run. -/
theorem wl_normalized {T : List Key} {W : eval.query.world.World}
    {heap out : eval.heap.Heap} {ps : List Place} {π : Place} {u : Nat}
    (h : WL nodes P A N U heapB w wid T (rs ++ [(π,u)]) W heap ps)
    (roots : GivenRoots U T π) (given : π.expr.IsGiven) {id : Nat}
    (path : PathRep heap id (Place.path π))
    (growth : NormalizedGrowth nodes heap out (Place.path π) 3) (hu : u + 3 ≤ U.dr π) :
    WL nodes P A N U heapB w wid T (rs ++ [(π,u + 3)]) W out ps := by
  obtain ⟨mid,ext,wf,fresh,post,bound⟩ := growth
  obtain ⟨ob,h⟩ := h
  have active := (h.ledger.runs (π,u) (by simp)).1
  obtain ⟨ks, -, ledger⟩ := ledger_newPrefixesPaid h.ledger wf ext fresh fun k pre missing =>
    .inr (normalized_prefix roots active given path k pre missing)
  exact wl_bump ⟨_,worldLedger_heap h ext ledger⟩ post bound hu

/-- `unsettled_given` with its exact count of cells (`unsettled_cells_held`). -/
theorem unsettled_given_cells {L : Limits} (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust)
    (hset : Setup w.ctx w.ctx.ann L) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (frame d l : Usize) (Φ : Frame) (D : Definition) (m : MemberDecl)
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann) (hH : WHeap nodes W.ctx heap w)
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (hreq : RequestRep heap W.ctx.request w.ctx.req) (hkind : W.kind = .Widening ↔ wid = true)
    (ho : OpenOf w wid) (hf : FrameRep nodes heap frame.val Φ) (hd : d.val = Φ.instance.definition)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l.val = some m)
    (hl : l.val < nameLimit) (hroom : guF heap.cells.val.length + 2 ≤ Usize.max) :
    eval.query.world.World.unsettled_given W heap frame d l ⦃ r =>
      (∀ mr, W.ctx.member d l = ok (some mr) → ProbeTrace W heap frame l mr.ty r) ∧ r.2.1 = W ∧
      HeapGrow nodes (guF heap.cells.val.length) heap r.2.2 ∧ CellsSmall r.2.2 ∧
      (r.1 = true ↔ w.Unsettled Φ l.val m.ty) ∧
      r.2.2.cells.val.length ≤ heap.cells.val.length + normCells Φ.instance.path + 3 ∧
      NormalizedGrowth nodes heap r.2.2 Φ.instance.path 3 ∧
      ∃ i, PathRep r.2.2 i (Demand.zeroToOne Φ.instance.path) ⦄ := by
  unfold eval.query.world.World.unsettled_given
  step with with_call (given_member hca.prog hca.tables d l) as ⟨o,member, hom⟩
  rw [hd, hD] at hom
  dsimp only at hom
  rw [hm] at hom
  obtain ⟨mr, rfl, hmr⟩ := hom
  dsimp only
  refine spec_mono (unsettled_cells_held hrep hδ hset hca hH hw hcs hreq hkind ho hf hD hm hmr.2.1 hl hroom) ?_
  rintro r ⟨work,post⟩
  refine ⟨fun other eq => ?_,post⟩
  cases Option.some.inj (Result.ok_injective (member.symm.trans eq))
  exact work

/-- A free given can make three pushes in `unsettled_given`, two in
the second `supplies`, and one further member key. An opened given adds
at most nine cells for `supplied_rules`. A supplied list of rows adds two
cells per element. The first normalization is paid separately through
`wl_normalized`, and the second uses the path held since the first. -/
noncomputable def givenCells (w : World) (rows : Nat) (π : Place) : Nat :=
  match π.expr with
  | .given l _ =>
    if π.frame.instance.argument l = none then
      6 + (if OpenedAt w π then 9 else 0) +
        (if (∃ n, w.ctx.req (π.frame.keyOf l) = some (.rows n)) ∧
            ∃ m, memberOf? w π.frame.instance l = some m ∧ rowDef? m.ty ≠ none then
          2 * rows else 0)
    else 0
  | _ => 0

noncomputable def givenDr (w : World) (St : ARep) (π : Place) : Nat :=
  givenCells w (keyedSum (listsOf St)) π

/-- The static charge of a named unit consists of the walk and the
size frame. The calling given supplies all place IDs at its current table. -/
def GivenObjects (U : Univ) (w : World) (Wu : Key → Prop) (π : Place) : Prop :=
  ∀ f, RoomCount.UnitKeyReq w π f → Wu f.1 ∧
    ∀ κ I xs, Key.Matches κ f.1 → AInstanceAt w κ I xs → SObj.frame I.sizeFrame ∈ U.obj

def FundedUnit (U : Univ) (w : World) (Wu : Key → Prop) (R : Key) : Prop :=
  Wu R ∧ Sited w R ∧ ∀ p, WalkDem w (ToUnit R) p → p ∈ U.places

/-- `GRulesPost` in the ledger: the open run at `π` of `rs ++ [(π, u)]` charged at most
`givenDr` more cells, and the heap small, in place of the bound on the load. -/
def GRulesPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (π : Place)
    (u : Nat) (St A0 : ARep) (S0 : Place → Prop) (E0 : Thunk → Prop) (F0 : Place → Prop)
    (q : core.result.Result Bool eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.Rep × eval.query.table.IdSet × eval.query.world.Elems) : Prop :=
  CellsSmall q.2.2.1 ∧ ∃ ps' u', u' ≤ u + givenDr w St π ∧ (LeafW w π → ps' = ps0) ∧
    GivenGrowth nodes W0.ctx w wid T π ps0 ps' ∧ ReadStep P A N nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧
    WL nodes P A N U heapB w wid T (rs ++ [(π, u')]) q.2.1 q.2.2.1 ps' ∧
    (∀ b, q.1 = .Ok b →
      GivenHeld q.2.2.1 π ∧ (b = true ↔ OpenGiven w π) ∧
      (∃ C, RepRep nodes q.2.2.1 q.2.2.2.1 C ∧ ARep.Same C (givenRep w π A0)) ∧
      PlacesOf ps' q.2.2.2.2.1 (fun σ => S0 σ ∨ SupRead w π σ) ∧
      (∀ ρ ∈ fallbackFin w π, ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' ρ a) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.2.2.elems (fun t => E0 t ∨ t ∈ suppliedEls w π ∨
        t ∈ givenRowsEls w St π ∨ ∃ ρ ∈ fallbackSrc w (recOf nodes q.2.1 q.2.2.1 ps') π,
          t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.2.2.families (fun σ => F0 σ ∨
        ∃ ρ ∈ fallbackSrc w (recOf nodes q.2.1 q.2.2.1 ps') π,
          σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e → (∃ C S E F, RepRep nodes q.2.2.1 q.2.2.2.1 C ∧ PlacesOf ps' q.2.2.2.2.1 S ∧
        ThunksOf nodes q.2.2.1 q.2.2.2.2.2.elems E ∧ PlacesOf ps' q.2.2.2.2.2.families F) ∧
      ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧ Demands w π σ ∧ OperandNeed w π σ)

/-- `given_rules` at a place that is no free `given`, in the ledger: everything kept. -/
theorem gRulesPostL_off {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {π : Place} {u : Nat} (hw : WfHeap nodes heap)
    (h : WL nodes P A N U heapB w wid T (rs ++ [(π, u)]) W heap ps)
    (hcs : CellsSmall heap) (hoff : GivenOff π) {St A0 : ARep}
    {rep : eval.query.table.Rep} (hA : RepRep nodes heap rep A0)
    {reads : eval.query.table.IdSet} {S0 : Place → Prop} (hS0 : PlacesOf ps reads S0)
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} {F0 : Place → Prop}
    (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0) :
    GRulesPostL nodes P A N U heapB w wid T rs W heap ps π u St A0 S0 E0 F0
      (.Ok false, W, heap, rep, reads, el) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    givenOff_model (w := w) hoff St (recOf nodes W heap ps) A0
  refine ⟨hcs, ps, u, Nat.le_add_right _ _, (fun _ => rfl), (fun _ mem => .inl mem), ReadStep.refl hw h.rep, h, fun b hb => ?_,
    fun e he => (nomatch he)⟩
  cases hb
  refine ⟨fun l fb he ha => absurd ha (hoff l fb he), by simp [h6],
    ⟨A0, hA, by rw [h7]; exact ARep.Same.refl _⟩,
    placesOf_iff hS0 (fun σ => by simp [h5]), by simp [h4],
    thunksOf_iff hE (fun t => by simp [h1, h2, h3]), placesOf_iff hF (fun σ => by simp [h3])⟩

/-- **`World::given_rules` in the ledger** (`given_rules_R` without a bound on the load) at the
place `π` of a reached place, whose open run of `rs ++ [(π, u)]` has room for `givenDr`: every
call that makes cells charged to the open run, exactly as `givenDr` counts it. -/
theorem given_rules_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Ar : Annotations}
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hrep : w.ctx.Representable)
    (hδ : w.ctx.δ = δRust) (hset : Setup w.ctx w.ctx.ann L) (hf : UnivFits P A N U Dr heapB)
    {T : List Key} {Wu : Key → Prop} {W : eval.query.world.World}
    (hwalk : WalkWildF nodes P A N U heapB W.ctx w wid T (FundedUnit U w Wu)) {heap : eval.heap.Heap}
    {ps : List Place} (hc : WCtx nodes W.ctx w) (hH : WHeap nodes W.ctx heap w)
    (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (hkind : W.kind = .Widening ↔ wid = true) (ho : OpenOf w wid) (hw : WfHeap nodes heap)
    {π : Place} {u : Nat} (h : WL nodes P A N U heapB w wid T (rs ++ [(π, u)]) W heap ps)
    (hcs : CellsSmall heap) {p : eval.outcome.Place}
    (hp : PlaceRep nodes heap p π) (hπ : OutcomeReach.Reached w Ar π)
    {step : eval.query.table.Rep} {St : ARep} (hSt : RepRep nodes heap step St)
    {rep : eval.query.table.Rep} {A0 : ARep} (hA : RepRep nodes heap rep A0)
    {reads : eval.query.table.IdSet} {S0 : Place → Prop} (hS0 : PlacesOf ps reads S0)
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} {F0 : Place → Prop}
    (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (objects : GivenObjects U w Wu π) (roots : GivenRoots U T π) (fund : ∀ p, OperandNeed w π p → p ∈ U.places) (hu : u + givenDr w St π ≤ U.dr π)
    (hroom : 18 * S P A N + 2 ^ 34 ≤ Usize.max) :
    eval.query.world.World.given_rules W heap p step rep reads el ⦃ q =>
      (P.queryRoom A N ≤ roomCap → GivenRaw W heap p step rep reads el q) ∧
      GRulesPostL nodes P A N U heapB
      w wid T rs W heap ps π u St A0 S0 E0 F0 q ⦄ := by
  obtain ⟨Φ, x⟩ := π
  have hwe := hH.wfExprs
  have hca := hc.agree
  have h0rep := h.rep
  rcases given_node hp.2 with ⟨l, j, lv, fbx, hnG, rfl, ⟨hul, hlt⟩, hj⟩ | ⟨n, hn, hG, hx⟩
  swap
  · have hNn : W.ctx.program.exprs.nodes.val[p.expr.val]? = some n := hc.nodes ▸ hn
    rw [given_rules_other hNn hG, spec_ok]
    refine ⟨fun _ => .inl ⟨fun u j eq => hG u j (Option.some.inj (hNn.symm.trans eq)),rfl⟩,?_⟩
    exact gRulesPostL_off hw h hcs (fun l fb he => absurd he (hx l fb)) hA hS0 hE hF
  subst hul
  have hNn : W.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Given l j) := hc.nodes ▸ hnG
  unfold eval.query.world.World.given_rules
  rw [s1_node_index W.ctx p _ hNn, bind_ok]
  dsimp only
  step with with_call (gv_frame_instance hp.1) as ⟨i,frameCall, hi⟩
  step with with_call (gv_instance_argument hi l) as ⟨o,argCall, ho'⟩
  cases o with
  | some t =>
    obtain ⟨T0, hT0, -⟩ := ho'
    simp only [Option.isSome_some, ↓reduceIte, spec_ok]
    refine ⟨fun _ => .inr ⟨l,j,i,hNn,frameCall,.inl ⟨t,argCall,rfl⟩⟩,?_⟩
    exact gRulesPostL_off hw h hcs (fun l fb he => by cases he; simp [hT0]) hA hS0 hE hF
  | none =>
  have hb : Φ.instance.argument l.val = none := ho'
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨D, m, hD, hm⟩ := given_member_of_reached hπ rfl
  step with with_call (gv_instance_definition hi) as ⟨d,defCall, hd⟩
  have hOpen : OpenedAt w ⟨Φ, .given l.val fbx⟩ ↔ w.Unsettled Φ l.val m.ty :=
    opened_free_iff hb hD hm
  have hgd : givenDr w St ⟨Φ, .given l.val fbx⟩ = 6 +
      (if OpenedAt w ⟨Φ, .given l.val fbx⟩ then 9 else 0) +
      (if (∃ n, w.ctx.req (Φ.keyOf l.val) = some (.rows n)) ∧ rowDef? m.ty ≠ none then
        2 * keyedSum (listsOf St) else 0) := by
    simp only [givenDr, givenCells, hb, ↓reduceIte, memberOf_free hD hm, Option.some.injEq, exists_eq_left']
  rw [hgd] at hu
  have hL0 := wl_load h hw hf
  unfold wlR at hL0
  -- `unsettled_given`
  step with with_call (unsettled_given_cells hrep hδ hset W heap p.frame d l Φ D m hca hH hw hcs hreq hkind ho
    hp.1 hd.1 hD hm hlt (by unfold guF; omega)) as ⟨b1, W1, heap1,probeCall,probe, hW1, hg1, hcs1, hb1, _, growth, normalizedId, held⟩
  subst hW1
  obtain ⟨path, -, hpath⟩ := spec_imp_exists (gv_instance_path hi)
  have hl1 := wl_normalized h roots (by trivial) hpath growth (by omega)
  have hS1 : ReadStep P A N nodes w wid T W1 heap ps W1 heap1 ps :=
    ReadStep.of_stp_same ⟨hg1.1, hg1.2.1, rfl, keepsR_refl W1, rfl, rfl, List.prefix_refl _,
      worldRep_mono hg1.1 h.rep⟩
  have hL1 := wl_room hl1 hg1.2.1 hf (c := 0) (by omega)
  refine spec_bind (Pₘ := fun q : eval.query.world.World × eval.heap.Heap × eval.query.table.Rep ×
      eval.query.world.Elems =>
      (if b1 then W1.supplied_rules heap1 p rep el = ok q ∧ SupTrace W1 heap1 p rep el q
       else q.2 = (heap1,rep,el)) ∧ q.1 = W1 ∧ ReadStep P A N nodes w wid T W1 heap ps W1 q.2.1 ps ∧
      WL nodes P A N U heapB w wid T (rs ++ [(⟨Φ, .given l.val fbx⟩,
        u + 3 +
          (if OpenedAt w ⟨Φ, .given l.val fbx⟩ then 9 else 0))]) W1 q.2.1 ps ∧
      CellsSmall q.2.1 ∧ PathRep q.2.1 normalizedId (Demand.zeroToOne Φ.instance.path) ∧
      (∃ C, RepRep nodes q.2.1 q.2.2.1 C ∧ ARep.Same C (givenRep w ⟨Φ, .given l.val fbx⟩ A0)) ∧
      q.2.2.2.families = el.families ∧
      ThunksOf nodes q.2.1 q.2.2.2.elems (fun t => E0 t ∨ t ∈ suppliedEls w ⟨Φ, .given l.val fbx⟩))
    ?_ ?_
  · cases b1 with
    | true =>
      have hUn := hb1.mp rfl
      have hO := hOpen.mpr hUn
      simp only [↓reduceIte]
      refine spec_mono (with_call (supplied_rules_cells hca (wHeap_mono hg1.1 hH) hδ hg1.2.1 hl1.rep hcs1
        (heapExtends_place hg1.1 hp) hb hD hm (repRep_mono hg1.1 hA) (thunksOf_mono hg1.1 hE)
        (by omega))) ?_
      rintro ⟨W2, heap2, rep1, el1⟩ ⟨made,history,hW2, he2, hw2, hc2, hcs2, Os, -, hOs, ⟨C, hC, hCs⟩, hfam, hel⟩
      dsimp only at hW2 he2 hw2 hc2 hcs2 hOs hC hCs hfam hel ⊢
      subst hW2
      rw [ite_eq_left_of_eq_true _ _ (eq_true hO)] at hu
      obtain ⟨hS2, hl2⟩ := wl_grow (c := 9) hl1 he2 hw2 hc2 (by omega)
      refine ⟨⟨made,history⟩,rfl, hS1.trans hS2, by rw [ite_eq_left_of_eq_true _ _ (eq_true hO)]; exact hl2, hcs2,
        gv_pathRep_ext he2 held, ⟨C, hC, ARep.Same.trans' hCs (supplied_given_same hO
          (fun o ho => (hOs o).mp ho) A0)⟩, hfam,
        thunksOf_iff hel (fun t => or_congr Iff.rfl (supEls_iff hb hD hm hUn hOs t))⟩
    | false =>
      have hUn : ¬ w.Unsettled Φ l.val m.ty := fun hU => by simpa using hb1.mpr hU
      have hO : ¬ OpenedAt w ⟨Φ, .given l.val fbx⟩ := fun h' => hUn (hOpen.mp h')
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨trivial,trivial, hS1, by rw [ite_eq_right_of_eq_false _ _ (eq_false hO), Nat.add_zero]; exact hl1, hcs1, held,
        ⟨A0, repRep_mono hg1.1 hA, by rw [givenRep_settled hb hD hm hUn]; exact ARep.Same.refl _⟩,
        trivial, thunksOf_iff (thunksOf_mono hg1.1 hE)
          (fun t => by simp [suppliedEls_settled hD hm hUn])⟩
  rintro ⟨W2, heap2, rep1, el1⟩ ⟨produced,hW2, hS2, hl2, hcs2, held2, hrep1, hfam1, hel1⟩
  dsimp only at hW2 hS2 hl2 hcs2 held2 hrep1 hfam1 hel1 ⊢
  subst hW2
  set Op := (if OpenedAt w ⟨Φ, .given l.val fbx⟩ then 9 else 0) with hOp
  set Rw := (if (∃ n, w.ctx.req (Φ.keyOf l.val) = some (.rows n)) ∧ rowDef? m.ty ≠ none then
        2 * keyedSum (listsOf St) else 0) with hRw
  step with with_call (given_member hca.prog hca.tables d l) as ⟨o1,memberCall, hom⟩
  rw [hd.1, hD] at hom
  dsimp only at hom
  rw [hm] at hom
  obtain ⟨mr, rfl, hmr⟩ := hom
  dsimp only
  have hTy : TyRep mr.ty m.ty := hmr.2.1
  have hL2 := wl_room hl2 hS2.1.wf hf (c := 2 + 1 + Rw) (by omega)
  have hreq2 : RequestRep heap2 W2.ctx.request w.ctx.req :=
    Lemma.Machine.requestRep_mono hS2.1.ext hw.2.1 hreq hH.wfReq
  -- `supplies`
  step with with_call (supplies_cells_paid hwe hca hS2.1.wf hreq2 hkind ho (heapExtends_frame hS2.1.ext hp.1)
    hlt (by omega) 0 (.inr ⟨normalizedId, held2⟩)) as ⟨glob, W3, heap3,supplyCall, hW3, hg3, hcs3f, hglob, hc3, _, _, _, ks3, hks3⟩
  subst hW3
  obtain ⟨hS3, hl3⟩ := wl_grow (c := 2) hl2 hg3.1 hg3.2.1 hc3 (by omega)
  have hcs3 := hcs3f hcs2
  have he3 : HeapExtends heap heap3 := heapExtends_trans hS2.1.ext hg3.1
  -- `path_push`
  step with with_call (gv_instance_path (heapExtends_instance he3 hi)) as ⟨path,pathCall, hpath⟩
  obtain ⟨key, heap4, hpush, hst4, hkey⟩ := path_push_step (s := .Label l) (g := .label l.val) hwe
    hg3.2.1 (by omega) hpath ⟨rfl, hlt⟩
  have hc4 := path_push_len (s := .Label l) (g := .label l.val) hwe hg3.2.1 (by omega) hpath
    ⟨rfl, hlt⟩ hpush
  have hcs4 := path_push_small hg3.2.1 (by omega) hpath hpush hcs3
  rw [hpush, bind_ok]
  obtain ⟨hS4, hl4⟩ := wl_grow (c := 1) hl3 hst4.1 hst4.2.1 hc4 (by omega)
  have he4 : HeapExtends heap heap4 := heapExtends_trans he3 hst4.1
  have hreq4 : RequestRep heap4 W3.ctx.request w.ctx.req :=
    Lemma.Machine.requestRep_mono he4 hw.2.1 hreq hH.wfReq
  -- `given_rows`
  step with with_call (given_request_lookup hst4.2.1 hreq4 hkey) as ⟨sup,lookup, hsup⟩
  have hSt4 := repRep_mono he4 hSt
  have hel1' := thunksOf_mono (heapExtends_trans hg3.1 hst4.1) hel1
  have hL4 := wl_room hl4 hst4.2.1 hf (c := Rw) (by omega)
  step with with_call (given_rows_spec (y := w.ctx.req (Φ.keyOf l.val)) hst4.2.1 hsup hTy hSt4 hel1'
    (fun hy hr => by
      have : Rw = 2 * keyedSum (listsOf St) := by rw [hRw, ite_eq_left_of_eq_true _ _ (eq_true ⟨hy, hr⟩)]
      omega)) as ⟨heap5, el2,rowsCall, hG5, hgr5, hfam5, hel5⟩
  obtain ⟨hS5, hl5⟩ := wl_grow (c := Rw) hl4 hG5.1 hG5.2.1 hG5.2.2.1 (by omega)
  have hcs5 : CellsSmall heap5 := hG5.2.2.2 hcs4
  have he5 : HeapExtends heap heap5 := heapExtends_trans he4 hgr5.1
  -- `given_reads`
  have hfb : (match (generalizing := false) j with
      | none => fbx.map (fun e => (⟨Φ, e⟩ : Place)) = none
      | some e => ∃ ρ, fbx.map (fun e => (⟨Φ, e⟩ : Place)) = some ρ ∧
          PlaceRep nodes heap5 { frame := p.frame, expr := e } ρ) := by
    cases j with
    | none => simp [hj]
    | some j =>
      obtain ⟨e, rfl, he⟩ := hj
      exact ⟨_, rfl, heapExtends_frame he5 hp.1, he⟩
  have hfbU : ∀ σ, fbx.map (fun e => (⟨Φ, e⟩ : Place)) = some σ → σ ∈ U.places := by
    intro σ hσ
    cases fbx with
    | none => cases hσ
    | some e =>
      injection hσ with hσ
      subst hσ
      exact fund _ (.inr .fallback)
  have hsup5 : (sup = none ∧ w.ctx.req (Φ.keyOf l.val) = none) ∨ ∃ (v : Usize) (x : ReqVal),
      sup = some v ∧ ReqValRep W3.ctx.request.values.val heap5 v.val x ∧
        w.ctx.req (Φ.keyOf l.val) = some x := by
    rcases hsup with h0 | ⟨v, x, h1, h2, h3⟩
    · exact Or.inl h0
    · exact Or.inr ⟨v, x, h1, gv_reqValRep_ext hgr5.1 h2, h3⟩
  have namedCover : ∀ rv, w.ctx.req (Φ.keyOf l.val) = some rv →
      Shape w.ctx Φ.instance.definition l.val m.ty rv → NamedCover U w (FundedUnit U w Wu) rv := by
    intro rv found shape f named
    obtain ⟨d,Γ,ns,a,typed⟩ := QueryDepthW.Family.good_placeTyW (OutcomeReach.reached_good hπ)
    obtain ⟨_,_,_,eq,D1,m1,defn,member,expr,_⟩ := QueryDepthW.TS.GivenP.given_ctx
      (OutcomeReach.reached_hyp hπ).choose_spec typed
    subst d
    cases Option.some.inj (defn.symm.trans hD)
    cases Option.some.inj (member.symm.trans hm)
    have req : RoomCount.UnitKeyReq w ⟨Φ,.given l.val fbx⟩ f :=
      ⟨_,_,_,_,_,_,rfl,hb,hD,hm,expr,shape,named,found⟩
    obtain ⟨walk,frames⟩ := objects f req
    obtain ⟨dd,e,site,_⟩ := QueryWorld.shape_names_site shape named
    have sited : Sited w f.1 :=
      ⟨_,dd,Key.matches_self (site_no_zero ((Ctx.sitesRight w.ctx _ _).mp site)),site⟩
    refine ⟨⟨walk,sited,fun p dem => fund p (.inl (.unit req dem))⟩,fun κ I xs matchesKey reached =>
      ⟨frames κ I xs matchesKey reached,?_⟩⟩
    exact fund _ (.inl (.read (.supplied hb hD hm found shape named (.size matchesKey reached)
      (by simp))))
  step with with_call (given_reads_L E h64 hrep hδ hset hf hwalk hc (wHeap_mono he5 hH)
    (Lemma.Machine.requestRep_mono he5 hw.2.1 hreq hH.wfReq) hgr5.2.1 hl5 hcs5
    (heapExtends_frame he5 hp.1) hD hm hTy hfb hfbU hsup5
    (fun RV hy => hrep.2.2.2.2.1 _ RV hy)
    namedCover hS0 hel5
    (by rw [hfam5, hfam1]; exact hF) (by omega)) as
    ⟨r, W6, heap6, reads1, el3,readsCall,readTrace, hpost⟩
  obtain ⟨hcs6, ps6, quiet, origins, hS6, hl6, hok6, herr6⟩ := hpost
  dsimp only at hS6 hl6 hcs6 hok6 herr6
  have leafSlots (leaf : LeafW w ⟨Φ,.given l.val fbx⟩) : ps6 = ps := by
    apply quiet
    · intro absent
      obtain ⟨_,_,_,_,_,_,_,rows | fb⟩ := QueryDepthW.Rank.RKP.leaf_given leaf
      · obtain ⟨n,found⟩ := rows
        rw [absent] at found
        contradiction
      · simp [fb]
    · exact fun _ _ shape _ named => leaf_names leaf hD hm shape named
  have growth : GivenGrowth nodes W3.ctx w wid T ⟨Φ,.given l.val fbx⟩ ps ps6 := by
    intro p mem
    rcases origins p mem with old | ⟨src,absent,fb,dest⟩ | ⟨rv,f,found,shape,named,slot⟩
    · exact .inl old
    · cases fbx with
      | none => cases fb
      | some e =>
        cases fb
        exact .inr (.inl ⟨_,.inl (fallback_demands hπ hb absent),.inr .fallback,dest⟩)
    · rcases slot with walked | ⟨lookup,xs,unit,atP⟩
      · obtain ⟨d,Γ,ns,a,typed⟩ := QueryDepthW.Family.good_placeTyW (OutcomeReach.reached_good hπ)
        obtain ⟨_,_,_,eq,D1,m1,defn,member,expr,_⟩ := QueryDepthW.TS.GivenP.given_ctx
          (OutcomeReach.reached_hyp hπ).choose_spec typed
        subst d
        cases Option.some.inj (defn.symm.trans hD)
        cases Option.some.inj (member.symm.trans hm)
        exact .inr (.inr ⟨f,⟨Φ,l.val,fbx,_,_,rv,rfl,hb,hD,hm,expr,shape,named,found⟩,walked⟩)
      · have own : MayReadOwn w ⟨Φ,.given l.val fbx⟩ p := .supplied hb hD hm found shape named unit atP
        exact .inr (.inl ⟨p,.inl (.read (Record.mayReadOwn_mayRead own)),.inl (.read own),.inl ⟨rfl,lookup⟩⟩)
  have hSall := ((((hS2.trans hS3).trans hS4).trans hS5).trans hS6)
  have hπfb := fallback_free (w := w) hb (recOf nodes W6 heap6 ps6) (fb := fbx)
  have hule : u + 3 + Op + 2 + 1 + Rw ≤
      u + givenDr w St ⟨Φ, .given l.val fbx⟩ := by
    rw [hgd]; omega
  have work (plan : P.queryRoom A N ≤ roomCap) :
      GivenRaw W3 heap p step rep reads el
        ((match r with | .Ok _ => .Ok glob | .Err x => .Err x),W6,heap6,rep1,reads1,el3) := by
    have free : ∃ u ty, eval.query.astep.unbound_given W3.ctx heap1 p = ok (some (u,ty)) ∧
        TypeSpace ty := by
      have hp1 : PlaceRep W3.ctx.program.exprs.nodes.val heap1 p ⟨Φ,.given l.val fbx⟩ :=
        hc.nodes ▸ heapExtends_place hg1.1 hp
      obtain ⟨o,call,post⟩ := spec_imp_exists (QuerySearch.unbound_given_spec hca.prog hca.tables
        hp1 (fun _ => ⟨D,m,hD,hm⟩))
      cases o with
      | none => exact (post hb).elim
      | some pair =>
        obtain ⟨u,ty⟩ := pair
        obtain ⟨_,_,D1,m1,defn,member,rep⟩ := post
        exact ⟨u,ty,call,memberTypeSpace hrep.1.2 defn member rep⟩
    have cap1 := (givenCounts hf hl1 hg1.2.1 plan).1
    have cap2 := (givenCounts hf hl2 hS2.wf plan).1
    have cap3 := (givenCounts hf hl3 hg3.2.1 plan).1
    have cap4 := (givenCounts hf hl4 hst4.2.1 plan).1
    have cap5 := (givenCounts hf hl5 hgr5.2.1 plan).1
    have opened := supplySpace (w := w) hwe hca hS2.wf (heapExtends_frame hS2.ext hp.1)
      hlt (by omega) supplyCall cap3
    refine .inr ⟨l,j,i,hNn,frameCall,.inr ⟨argCall,d,mr,b1,heap1,heap2,el1,glob,heap3,path,key,
      heap4,sup,heap5,el2,r,defCall,memberCall,probeCall,probe mr memberCall,
      memberTypeSpace hrep.1.2 hD hm hTy,fun _ => free,cap1,?_,opened,
      pathCall,Machine.GlobalBytes.pathStore hpush cap4,lookup,rowsCall,rowsCopy hSt4 cap4 h64 hst4.2.1 (ledgerBytes hf hl5 hgr5.2.1 hcs5 plan) rowsCall,hfam5,
      ⟨nodes,heap5,_,hel5,cap5⟩,readsCall,readTrace plan,by cases r <;> rfl⟩⟩
    split at produced
    · rename_i yes
      rw [ite_eq_left_of_eq_true _ _ (eq_true yes)]
      exact ⟨produced.1,produced.2,cap2,ledgerBytes hf hl2 hS2.wf hcs2 plan⟩
    · rename_i no
      rw [ite_eq_right_of_eq_false _ _ (eq_false no)]
      exact produced
  cases r with
  | Ok v =>
    cases v
    rw [branch_ok', bind_ok]
    simp only [spec_ok]
    obtain ⟨hrd, hfin, hel6, hfam6⟩ := hok6 rfl
    refine ⟨work,hcs6, ps6, _, hule, leafSlots, growth, hSall, hl6, fun b hbv => ?_, fun e he => (nomatch he)⟩
    cases hbv
    obtain ⟨C, hC, hCs⟩ := hrep1
    have he46 : HeapExtends heap4 heap6 := heapExtends_trans hgr5.1 hS6.1.ext
    refine ⟨fun l' fb' he' _ => ?_, hglob.trans (openGiven_free hb hD hm).symm,
      ⟨C, repRep_mono (heapExtends_trans (heapExtends_trans hg3.1 hst4.1)
        (heapExtends_trans hgr5.1 hS6.1.ext)) hC, hCs⟩,
      placesOf_iff hrd (fun σ => or_congr Iff.rfl (supRead_free hb hD hm σ).symm),
      fun ρ hρ => ?_, thunksOf_iff hel6 (fun t => ?_), placesOf_iff hfam6 (fun σ => ?_)⟩
    · cases he'
      exact ⟨⟨ks3, heapExtends_path (heapExtends_trans hst4.1 he46) hks3⟩,
        ⟨key.val, heapExtends_path he46 hkey⟩⟩
    · obtain ⟨hy, hρ'⟩ := (hπfb.1 ρ).mp hρ
      exact hfin hy ρ hρ'
    · rw [givenRowsEls_free hb hD hm St t]
      constructor
      · rintro (((h0 | h1) | h2) | ⟨hy, ρ, hρ, ht⟩)
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr ⟨ρ, (hπfb.2 ρ).mpr ⟨hy, hρ⟩, ht⟩))
      · rintro (h0 | h1 | h2 | ⟨ρ, hρ, ht⟩)
        · exact Or.inl (Or.inl (Or.inl h0))
        · exact Or.inl (Or.inl (Or.inr h1))
        · exact Or.inl (Or.inr h2)
        · obtain ⟨hy, hρ'⟩ := (hπfb.2 ρ).mp hρ
          exact Or.inr ⟨hy, ρ, hρ', ht⟩
    · constructor
      · rintro (h0 | ⟨hy, ρ, hρ, ht⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨ρ, (hπfb.2 ρ).mpr ⟨hy, hρ⟩, ht⟩
      · rintro (h0 | ⟨ρ, hρ, ht⟩)
        · exact Or.inl h0
        · obtain ⟨hy, hρ'⟩ := (hπfb.2 ρ).mp hρ
          exact Or.inr ⟨hy, ρ, hρ', ht⟩
  | Err e =>
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    obtain ⟨⟨_,_,_,readsOk,els,fams⟩,σ, hpe, hu', hσ⟩ := herr6 e rfl
    refine ⟨work,hcs6, ps6, _, hule, leafSlots, growth, hSall, hl6, fun b hbv => (nomatch hbv),
      fun e' he' => ?_⟩
    cases he'
    obtain ⟨C,hC,-⟩ := hrep1
    refine ⟨⟨C,_,_,_,repRep_mono (heapExtends_trans (heapExtends_trans hg3.1 hst4.1)
      (heapExtends_trans hgr5.1 hS6.1.ext)) hC,readsOk,els,fams⟩,σ, hpe, hu', ?_⟩
    rcases hσ with ⟨hy, hfσ⟩ | ⟨RV, hy, hrq⟩
    · cases fbx with
      | none => cases hfσ
      | some e0 =>
        cases hfσ
        exact ⟨fallback_demands hπ hb hy,.inr .fallback⟩
    · obtain ⟨d,Γ,ns,a,typed⟩ := QueryDepthW.Family.good_placeTyW (OutcomeReach.reached_good hπ)
      obtain ⟨_,_,_,eq,D1,m1,defn,member,expr,_⟩ := QueryDepthW.TS.GivenP.given_ctx (OutcomeReach.reached_hyp hπ).choose_spec typed
      subst d
      cases Option.some.inj (defn.symm.trans hD)
      cases Option.some.inj (member.symm.trans hm)
      obtain ⟨shape,f,named,walk⟩ := hrq
      exact ⟨reqErr_demands hb hD hm hy ⟨shape,f,named,walk⟩,
        .inl (.unit ⟨_,_,_,_,_,_,rfl,hb,hD,hm,expr,shape,named,hy⟩ walk)⟩

end Lemma.Link.QueryWorld
