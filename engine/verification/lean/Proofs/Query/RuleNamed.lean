module

public import Proofs.Query.RuleUnits
public import Proofs.Query.RuleGiven
public import Proofs.Query.ComputeDefs

/-! **What the query knows of the value supplied for a `given`** (`World::named_by`): what following
the paths that the value names gives (`KnownOk`), and the ways of what reading
its units reads (`SupRead`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists Lemma.Ir.QuerySimGiven Lemma.Link.PathsSpec

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-! ## The shape of the value -/

/-- Whether the value supplied for a `given` has the shape of the member, with what following its
paths gives. -/
theorem shape_at (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (A : At nodes c w R E id.val π pi W heap ps) {frame : Usize} {Φ : Frame}
    (hf : FrameRep nodes heap frame.val Φ) {l : Usize} {D : Definition} {m : MemberDecl}
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l.val = some m)
    {rv : Usize} {RV : ReqVal} (hRV : ReqValRep W.ctx.request.values.val heap rv.val RV)
    (hreq : c.req (Φ.keyOf l.val) = some RV) {F : Prop} {M : Memo} {kn : eval.given.KnownPaths}
    (hk : KnownRep nodes heap c M F kn RV) :
    ∃ src raw b, eval.given.supplied_member W.ctx heap frame l = ok src ∧
      W.ctx.request.values.val[rv.val]? = some raw ∧ src.frame = frame ∧ TyRep src.ty m.ty ∧
      F1.DimCall c.prog (fun buffer state =>
        eval.given.try_shape_top buffer W.ctx kn src raw state) b (ReqStepRoom RV) ∧
      (b = true ↔ Shape c Φ.instance.definition l.val m.ty RV) := by
  obtain ⟨memo, -, hm0, hmi⟩ := spec_imp_exists MemoSpec.new_spec
  have hE : StepEnvCore W.ctx heap c memo [] :=
    ⟨A.ctxRep hS, A.known.core.wfCtx, .of_fits hrep, hδ, hS.setup,
      ⟨by rw [hm0]; exact .nil, hmi⟩, by simp [MemoOk]⟩
  have hN := A.known.core.nodesEq
  refine Machine.shape_of_member_checked hE (by rw [hN]; exact hf) rfl hD hm hRV
    (hrep.2.2.2 _ RV hreq).2 (F := False) fun k hk' => ?_
  obtain ⟨q, i, kp, h1, h2, h3, h4, h5, h6, -⟩ := hk k hk'
  exact ⟨q, i, kp, h1, h2, h3, h4, h5, h6, False.elim⟩

/-! ## `named_by` -/

/-- A rule that adds cells to the heap, and to the world what is found of the paths that supplied
values name. -/
theorem At.followed (A : At nodes c w R E id.val π pi W heap ps) {heap' : eval.heap.Heap}
    (he : HeapExtends heap heap') (hwf : WfHeap nodes heap') (hsm : CellsSmall heap')
    {np : eval.paths.NamedPaths} {m : eval.outcome.Memo}
    (hN : Follow.NamedOk (wide c) c.ann nodes W.ctx heap' np m) :
    Move nodes c w id.val W heap ps { W with named := np, met := m } heap' ps 0 ∧
      At nodes c w R E id.val π pi { W with named := np, met := m } heap' ps := by
  have hC : WorldCore nodes c w { W with named := np, met := m } heap' ps :=
    { WorldMono.worldCore_mono A.known.core he hwf hsm with named := fun _ => hN }
  have M : Move nodes c w id.val W heap ps { W with named := np, met := m } heap' ps 0 :=
    ⟨⟨he, hwf, rfl, rfl, List.prefix_refl _, rfl, List.prefix_refl _, rfl, rfl, rfl, by simp, by simp,
      List.prefix_refl _, hC⟩, by simp, fun _ _ => rfl, fun _ _ _ h => Or.inl h,
      fun _ h => Or.inl h, fun _ v h => ⟨v, h, Nat.le_refl _⟩⟩
  exact ⟨M, A.next M (A.known.move M A.known.wanted fun _ h => Or.inl h)⟩

theorem At.follow_input (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) {Φ : Frame} {u : Usize}
    {fb : Option Expr} (hπ : π = ⟨Φ, .given u.val fb⟩)
    (A : At nodes c w R E id.val π pi W heap ps)
    (hb : Φ.instance.argument u.val = none) {rv : Usize} {RV : ReqVal}
    (hRV : ReqValRep W.ctx.request.values.val heap rv.val RV)
    (hreq : c.req (Φ.keyOf u.val) = some RV) {D : Definition} {m : MemberDecl}
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member u.val = some m) :
    w = wide c ∧ Follow.Env (wide c) c.ann W.ctx heap ∧
      Follow.Sup (wide c) c.ann W.ctx heap pi u rv Φ fb D m RV ∧
      Follow.NamedOk (wide c) c.ann W.ctx.program.exprs.nodes.val W.ctx heap W.named W.met := by
  subst hπ
  -- a world with late reads has no request
  have hnc : ¬ w.cut := fun hc => by rw [hS.req hc] at hreq; cases hreq
  obtain rfl := hS.wide hnc
  refine ⟨rfl, ?_⟩
  have hn1 := A.known.core.nodesEq
  have E0 : Follow.Env (wide c) c.ann W.ctx heap :=
    ⟨hS.fam, rfl, hrep, hδ, A.ctxRep hS, A.known.core.wfCtx, A.known.core.small⟩
  have V : Follow.Sup (wide c) c.ann W.ctx heap pi u rv Φ fb D m RV :=
    ⟨by rw [hn1]; exact A.rep, A.good, hb, hD, hm, hreq, hRV⟩
  have hNO : Follow.NamedOk (wide c) c.ann W.ctx.program.exprs.nodes.val W.ctx heap W.named W.met := by
    rw [hn1]
    refine A.known.core.named ?_
    cases hk : W.kind with
    | Widening => rfl
    | Accepting => exact (hnc (A.known.core.kind.mp hk)).elim
  exact ⟨E0,V,hNO⟩

/-- **`paths::follow_alone`** at a `given` that no argument binds and the request supplies. -/
theorem At.follow (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) {Φ : Frame} {u : Usize}
    {fb : Option Expr} (hπ : π = ⟨Φ, .given u.val fb⟩)
    (A : At nodes c w R E id.val π pi W heap ps)
    (hb : Φ.instance.argument u.val = none) {rv : Usize} {RV : ReqVal}
    (hRV : ReqValRep W.ctx.request.values.val heap rv.val RV)
    (hreq : c.req (Φ.keyOf u.val) = some RV) {D : Definition} {m : MemberDecl}
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member u.val = some m) :
    w = wide c ∧ eval.paths.follow_alone W.ctx heap W.named W.met pi (u, rv) ⦃ r =>
      (HeapExtends heap r.2.1 ∧ WfHeap nodes r.2.1 ∧ CellsSmall r.2.1) ∧
      Follow.FollowSize w c.ann RV heap r.2.1 W.met r.2.2.2 (∃ s, r.1 = .Err s) ∧
      match r.1 with
      | .Err s => s = .Index
      | .Ok f => Follow.NamedOk w c.ann nodes W.ctx r.2.1 r.2.2.1 r.2.2.2 ∧
          Follow.FollowOk w c.ann nodes r.2.1
            (Shape c Φ.instance.definition u.val m.ty RV) RV f ⦄ := by
  obtain ⟨rfl,E0,V,hNO⟩ := A.follow_input hS hrep hδ hπ hb hRV hreq hD hm
  refine ⟨rfl, ?_⟩
  have hn1 := A.known.core.nodesEq
  have h := Follow.follow_alone_spec E0 V hNO
  rw [hn1] at h
  exact h

def directNamed (self : eval.query.world.World) (heap : eval.heap.Heap)
    (pi : eval.outcome.Place) : Result (core.result.Result (eval.paths.Followed × eval.query.table.IdSet) eval.query.table.Halt × eval.query.world.World × eval.heap.Heap) :=
  Std.bind (eval.query.world.World.try_named_by
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldRecordBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot
      eval.query.world.Reached)
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot (Std.Usize ×
      (Option eval.outcome.Place)))
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot
      eval.query.ways.Way)
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot
      eval.query.world.Walk)
      plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalStacksVisitBuffer
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot
      eval.given.KnownPath)
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.paths.Found)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer
      eval.outcome.Place)
      plan.occurrences.Direct.Insts.Lemma_irEvalContextDimensionBuffer
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot Std.Usize)
      plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot (Std.Usize ×
      Std.Usize × Std.Usize)) self heap pi ()) fun x => ok (x.1, x.2.1, x.2.2.1)

theorem try_named_eq (self : eval.query.world.World) (heap : eval.heap.Heap)
    (pi : eval.outcome.Place) :
    eval.query.world.World.try_named_by
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldRecordBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot
      eval.query.world.Reached)
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot (Std.Usize ×
      (Option eval.outcome.Place)))
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot
      eval.query.ways.Way)
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot
      eval.query.world.Walk)
      plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalStacksVisitBuffer
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot
      eval.given.KnownPath)
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.paths.Found)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer
      eval.outcome.Place)
      plan.occurrences.Direct.Insts.Lemma_irEvalContextDimensionBuffer
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot Std.Usize)
      plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot (Std.Usize ×
      Std.Usize × Std.Usize)) self heap pi () = (do
      let (r,t,g) ← directNamed self heap pi
      ok (r,t,g,())) := WorldStorage.restore_three _

/-- At a place that is no `given` nothing is known. -/
theorem named_by_other {n : ir.program.Node} (hn : W.ctx.program.exprs.nodes.val[pi.expr.val]? = some n)
    (hG : ∀ l fb, n ≠ .Given l fb) :
    directNamed W heap pi = (do
      let ways ← eval.query.table.IdSet.new
      let kp ← eval.paths.Followed.new
      ok (core.result.Result.Ok (kp, ways), W, heap)) := by
  unfold directNamed
  unfold eval.query.world.World.try_named_by
  simp only [direct_new_ids,Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated,
    core.result.Result.Insts.CoreOpsTry.branch]
  rw [HeapSpec.vec_index_ok hn]
  cases n <;> first
    | exact absurd rfl (hG _ _)
    | simp only [bind_ok,Std.bind_assoc]

/-- **`World::named_by`**: what is known of the paths that the value supplied for a `given` names,
and the ways of what reading its units reads (`SupRead`). -/
theorem named_by_spec (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (A : At nodes c w R E id.val π pi W heap ps) (hfit : Fit heap 0) :
    directNamed W heap pi ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2 fun t ps' =>
        KnownOk nodes r.2.2 w π t.1 ∧
        WaysOf ps' r.2.1.ways t.2 (SupRead w π) ⦄ := by
  have hbig := usize_big
  have hN := A.known.core.nodesEq
  obtain ⟨kn0, hkn0, hmet0⟩ : ∃ f, eval.paths.Followed.new = ok f ∧ f.met.val = [] := by
    obtain ⟨k, hk, -⟩ := Machine.KnownBase.new (c := c) (heap := heap)
    exact ⟨⟨k, alloc.vec.Vec.new _⟩, by unfold eval.paths.Followed.new; rw [hk, bind_ok], rfl⟩
  obtain ⟨s0, hs0e, hs0⟩ := spec_imp_exists idSet_new_spec
  -- with no value supplied at the place nothing is named
  have hcx := hS.ctx
  have hoff : ∀ {heap' : eval.heap.Heap} {k : Nat}, Grew nodes heap heap' k →
      (∀ Φ l fb rv, π = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
        c.req (Φ.keyOf l) ≠ some rv) →
      Post nodes c w R E id.val π W heap ps (.Ok (kn0, s0)) W heap' fun t ps' =>
        KnownOk nodes heap' w π t.1 ∧
        WaysOf ps' W.ways t.2 (SupRead w π) := by
    intro heap' k hg hno
    obtain ⟨M, A'⟩ := A.grew hg
    refine ⟨ps, 0, M, A'.known, ⟨fun Φ l fb rv D m hπ hb _ _ hr => (hno Φ l fb rv hπ hb (hcx ▸ hr)).elim, fun _ => hmet0⟩,
      WaysOf.congr (WaysOf.empty hs0) fun σ => ⟨False.elim, ?_⟩⟩
    rintro ⟨Φ, l, fb, D, m, rv, f, rs, hπ, hb, -, -, hr, -⟩
    exact hno Φ l fb rv hπ hb (hcx ▸ hr)
  have hg0 : Grew nodes heap heap 0 := Grew.refl A.known.wf
  obtain ⟨Φ, x⟩ := π
  rcases given_node A.rep.2 with ⟨u, j, l, fb, hnode, rfl, ⟨hul, hlt⟩, hj⟩ | ⟨n, hn, hG, hx⟩
  swap
  · rw [named_by_other (hN ▸ hn) hG, hs0e, bind_ok,
      hkn0, bind_ok, spec_ok]
    exact hoff hg0 fun Φ l fb rv h => by cases h; exact absurd rfl (hx l fb)
  subst hul
  unfold directNamed
  unfold eval.query.world.World.try_named_by
  simp only [direct_new_ids,Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated,
    core.result.Result.Insts.CoreOpsTry.branch]
  rw [hs0e, bind_ok, HeapSpec.vec_index_ok (hN ▸ hnode), bind_ok]
  simp only [Std.bind_assoc]
  refine spec_bind (gv_frame_instance A.rep.1) ?_
  intro i hi
  refine spec_bind (gv_instance_argument hi u) ?_
  intro o ho
  cases o with
  | some t =>
    obtain ⟨T0, hT0, -⟩ := ho
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, hkn0, bind_ok, spec_ok]
    refine hoff hg0 fun Φ l fb rv h hb => ?_
    cases h
    rw [hT0] at hb
    cases hb
  | none =>
  have hb : Φ.instance.argument u.val = none := ho
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
  obtain ⟨D, m, hD, hm⟩ := given_member_of_good hS A.good
  refine spec_bind (gv_instance_path hi) ?_
  intro path hpath
  simp only [plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer,
    plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer.extend,
    Std.bind_assoc,bind_ok,uncurry]
  refine spec_bind (Apply.path_push_grew (Machine.gvInternAt_of A.exprs) (s := .Label u)
    (g := .label u.val) A.known.wf (hfit.room (by omega)) hpath ⟨rfl, hlt⟩) ?_
  rintro ⟨key, heap1⟩ ⟨hg1, hkey⟩
  dsimp only at hg1 hkey
  obtain ⟨M1, A1⟩ := A.grew hg1
  refine spec_bind (given_request_lookup hg1.2.1 (A1.env hS).req hkey) ?_
  rintro o (⟨rfl, hnone⟩ | ⟨rv, RV, rfl, hRV, hsome⟩)
  · simp only [hkn0, bind_ok, spec_ok]
    refine hoff hg1 fun Φ l fb rv h _ hr => ?_
    cases h
    exact absurd (hnone.symm.trans hr) (by simp)
  simp only
  have hreq : c.req (Φ.keyOf u.val) = some RV := hsome
  have hf1 := heapExtends_frame hg1.1 A.rep.1
  have hleaf : ∀ f, Shape c Φ.instance.definition u.val m.ty RV → RV.Names f →
      ¬ LeafW (wide c) ⟨Φ, .given u.val fb⟩ :=
    fun f hsh hf hL => leaf_names hL hD hm hsh hf
  obtain ⟨rfl, hfollow⟩ := A1.follow hS hrep hδ rfl hb hRV hreq hD hm
  simp only [WorldStorage.try_follow_eq,Std.bind_assoc,uncurry,bind_ok]
  refine spec_bind hfollow ?_
  rintro ⟨r, heap2, np, mm⟩ ⟨⟨hext2, hw2, hcs2⟩, -, hr⟩
  dsimp only at hext2 hw2 hcs2 hr
  cases r with
  | Err s =>
    simp only [bind_ok, from_halt, spec_ok]
    exact hr ▸ rfl
  | Ok f =>
  obtain ⟨hNO2, hr⟩ := hr
  obtain ⟨M2, A2⟩ := A1.followed hext2 hw2 hcs2 hNO2
  have M12 := M1.trans M2
  simp only [bind_ok, Std.bind_assoc]
  refine spec_bind (world_room_spec A2.known.core) ?_
  intro r2 hr2
  cases r2 with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    replace hr2 : h = .Stop .Index := hr2
    subst hr2
    exact rfl
  | Ok _ =>
  simp only [bind_ok]
  have hRV2 := heapExtends_reqVal hext2 hRV
  have hf2 := heapExtends_frame hext2 hf1
  have hknown : ∀ {heap' : eval.heap.Heap}, HeapExtends heap2 heap' →
      KnownOk nodes heap' (wide c) ⟨Φ, .given u.val fb⟩ f := by
    intro heap' he
    refine ⟨fun Φ' l' fb' rv' D' m' h _ hD' hm' hr' => ?_, fun h => (h _ _ _ _ rfl hb hreq).elim⟩
    cases h
    rw [show c.prog.definitions[Φ.instance.definition]? = some D' from hD'] at hD
    cases hD
    rw [hm] at hm'
    cases hm'
    rw [show c.req (Φ.keyOf u.val) = some rv' from hr'] at hreq
    cases hreq
    exact hr.mono he
  obtain ⟨es, -, -, -, -, -, hroom, hkn, -⟩ := hr
  obtain ⟨src,raw,b,hbe,atValue,_,_,inspect,hiff⟩ :=
    shape_at hS hrep hδ A2 hf2 hD hm hRV2 hreq hkn
  simp only [hbe,HeapSpec.vec_index_ok atValue,inspect.direct,bind_ok,uncurry]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok,spec_ok]
    refine ⟨ps, _, M12, A2.known, hknown (heapExtends_refl _),
      WaysOf.congr (WaysOf.empty hs0) fun σ => ⟨False.elim, ?_⟩⟩
    rintro ⟨Φ', l', fb', D', m', rv', f, rs, h, -, hD', hm', hr', hsh, -⟩
    cases h
    rw [show c.prog.definitions[Φ.instance.definition]? = some D' from hD'] at hD
    cases hD
    rw [hm] at hm'
    cases hm'
    rw [show c.req (Φ.keyOf u.val) = some rv' from hr'] at hreq
    cases hreq
    simpa using hiff.mpr hsh
  | true =>
    have hsh := hiff.mp rfl
    simp only [↓reduceIte,Std.bind_assoc]
    refine spec_bind (named_spec W.ctx hRV2 hroom) ?_
    rintro _ ⟨v,rfl,hv⟩
    simp only [uncurry,bind_ok,
      WorldStorage.try_ways_eq,Std.bind_assoc]
    have hdv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
    -- with no unit named there is no walk, and a place that names one is no leaf
    have hways : Link.WorldStorage.directUnitWays { W with named := np, met := mm } heap2
        (alloc.vec.Vec.deref v) ⦃ r =>
        Post nodes c (wide c) R E id.val ⟨Φ, .given u.val fb⟩ { W with named := np, met := mm } heap2 ps r.1 r.2.1 r.2.2 fun s ps' =>
          WaysOf ps' r.2.1.ways s fun ρ => ∃ f ∈ RV.factorsRead,
            UnitRead (wide c) f ρ ⦄ := by
      rcases hfr : RV.factorsRead with _ | ⟨f, fs⟩
      · rw [hfr] at hv
        have hv0 : v.val = [] := by cases h : v.val <;> [rfl; (rw [h] at hv; cases hv)]
        unfold Link.WorldStorage.directUnitWays eval.query.world.World.try_unit_ways
        simp only [direct_new_ids,Std.bind_assoc,uncurry,bind_ok,
          eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
        unfold eval.query.world.World.try_unit_ways_loop
        rw [hs0e, bind_ok, loop.eq_def]
        dsimp only
        unfold eval.query.world.World.try_unit_ways_loop.body
        have hlt : 0#usize ≥ Slice.len (alloc.vec.Vec.deref v) := by simp [hdv, hv0]
        simp only [hlt, ↓reduceIte, bind_ok, spec_ok]
        exact A2.ok (WaysOf.congr (WaysOf.empty hs0) fun σ => by simp)
      · rw [← hfr]
        have hmem : f ∈ RV.factorsRead := by rw [hfr]; exact List.mem_cons_self
        exact unit_ways_spec hS.setup hrep (hleaf f hsh (factorsRead_names hmem))
          (fun g hg => unitOk_of_shape hS.setup A2 hsh (factorsRead_names hg)) A2 (by rw [hdv]; exact hv)
    refine spec_bind hways ?_
    rintro ⟨r, W3, heap3⟩ hr
    cases r with
    | Err h =>
      simp only [bind_ok, from_halt, spec_ok]
      exact hr.err.after M12
    | Ok s =>
    simp only [bind_ok, spec_ok]
    obtain ⟨ps3, n3, M3, K3, hs⟩ := hr
    dsimp only at M3 K3 hs
    refine ⟨ps3, _, M12.trans M3, K3, hknown M3.step.heap, WaysOf.congr hs fun σ => ?_⟩
    constructor
    · rintro ⟨f, hf, rs, h1, h2⟩
      exact ⟨Φ, u.val, fb, D, m, RV, f, rs, rfl, hb, hD, hm, hreq, hsh, factorsRead_names hf, h1, h2⟩
    · rintro ⟨Φ', l', fb', D', m', rv', f, rs, h, -, -, -, hr', -, hf, h1, h2⟩
      cases h
      rw [show c.req (Φ.keyOf u.val) = some rv' from hr'] at hreq
      cases hreq
      exact ⟨f, names_factorsRead hsh hf, rs, h1, h2⟩

end Lemma.Link.WorldEnsure
