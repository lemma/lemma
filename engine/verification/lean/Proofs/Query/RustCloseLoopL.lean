module
public import Proofs.Query.RustCloseLoop
public import Proofs.Query.RustCloseCoverL
public import Proofs.Query.RustCloseVisitFullL
public import Proofs.Query.RustCloseWorkFresh

/-! Route B, layer 6 (rd-run-20): **the loop of `close` in the ledger** (`close_loop_specL`). The
state of the loop is `CloseInvL`: `CloseInv` with the world of the run in the ledger. The rooms of the
vectors of the machine at each visit are the premise `VRoomL` on the states of the loop (no room on
the world: the ledger bounds it); the keys interned by a visit are covered by `PlaceCover` of the
place visited, the canonical place of a place asked for (`hUC`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Ir.FramesSitedProof Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {L : Limits} {wid : Bool}

/-- **The rooms of `visit_specL`** at a state of the loop, for the place `π` visited, with the
machine `M` before the pair is taken off its work list: the vectors of the machine; at an open
`given`, those of `Machine::globals` for the `Globals` that `global_reads` returns (at most `Sw`
edges and `Dc` places of the program `P`, the annotations `A` and the rows `N`; rd-run-25, after
lc-run-21's finding that no state has them for every `Globals` that stands for keys). -/
def VRoomL (P : Program) (A : Annotations) (N : Nat) (w : World) (M : eval.query.machine.Machine)
    (a : AClosed) (π : Place) (reads : Nat → Prop) : Prop :=
  ∃ nR : Nat, reads nR ∧
    M.out.givens.val.length < Usize.max ∧ a.nodes + nR + 1 < Usize.max ∧
    M.nodes.entries.val.length + nR + 2 ≤ Usize.max ∧
    M.edge_index.entries.val.length + nR + 2 ≤ Usize.max ∧
    M.out.edges.val.length + nR < Usize.max ∧ M.work.val.length + nR < Usize.max ∧
    (OpenGiven w π → ∀ (M' : eval.query.machine.Machine) (a' : AClosed),
      a'.nodes ≤ a.nodes + nR → M'.classes = M.classes →
      M'.edge_index.entries.val.length ≤ M.edge_index.entries.val.length + nR →
      M'.out.edges.val.length ≤ M.out.edges.val.length + nR →
      M'.work.val.length ≤ M.work.val.length + nR →
      ∀ heap'' gl Ps Es, GlobalsRep heap'' gl Ps Es → Es.length ≤ Room.Sw P A N →
        Ps.length ≤ Room.Dc P A N → GRoomL M' a' gl Es)

/-- A route inserted by a visit retains its finished source record and raw read
at the current table. Both closure machines start with no edges. -/
def RecordEdge (nodes : List ir.program.Node) (w : World) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (T : List Key) (a : AClosed)
    (e : Nat × Key × Nat) : Prop :=
  ∃ n σ ar ρ τ, n < a.nodes ∧ σ ∈ a.places n ∧ FinRec nodes W heap ps σ ar ∧
    ρ ∈ ar.reads ∧ Done w T ρ τ ∧ RouteEdge a n ρ τ e

theorem RecordEdge.ext {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} {T T' : List Key} {a a' : AClosed} {e : Nat × Key × Nat}
    {G : List Key → Prop} (ins : RecordEdge nodes w W heap ps T a e)
    (step : MStepL nodes Λ ctx w wid G W heap ps T W' heap' ps' T') (ext : AExt a a') :
    RecordEdge nodes w W' heap' ps' T' a' e := by
  obtain ⟨n, σ, ar, ρ, τ, hn, met, fin, read, done, edge⟩ := ins
  exact ⟨n, σ, ar, ρ, τ, hn.trans_le ext.nodes, (ext.old n hn).2.2.subset met,
    finRec_keep step.keeps.1 step.recs step.ext step.pre fin, read, done_prefix step.tpre done,
    routeEdge_ext ext hn edge⟩

/-- **The state of the loop of `close` in the ledger** in the run of the entry `π₀`. -/
structure CloseInvL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (π₀ : Place) (vals : List eval.request.ReqVal) (kind : ClosureKind)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (M : eval.query.machine.Machine) (a : AClosed) : Prop where
  world : MWorldL nodes Λ ctx w wid (GR w π₀) W heap ps T
  krep : KindRep M.out.closure kind
  mach : MachRep vals heap ps M a
  eb : EntryBase a
  classRoots : ClassRoots T a
  origins : EntryOrigins w T a
  fx : NodesFixed w T a
  clean : Clean a
  ein : EntryIn a
  sources : ∀ n σ, n < a.nodes → σ ∈ a.places n → ∃ ρ, VisitOrigin w π₀ T ρ σ
  met : ∀ n σ, n < a.nodes → σ ∈ a.places n → Met w π₀ T ps W a n σ
  todo : ∀ n σ, n < a.nodes → σ ∈ a.places n →
    (∃ x ∈ M.work.val, x.1.val = n ∧ ps[x.2.val]? = some σ) ∨ Visited w kind T a n σ
  givens : ∀ g ∈ a.givens, ∃ n σ, n < a.nodes ∧ σ ∈ a.places n ∧ g ∈ givenAt w a n σ
  /-- The work list has no duplicates (rd-run-27, LC's `WorkNodup`): `meet` pushes a pair only
  when it adds the place to the node (`workMet_fresh`). -/
  wnd : M.work.val.Nodup
  /-- One `given` per visited pair (rd-run-27, LC's `GivensOne` with `givens`): `visit_given` runs
  once per pair taken from the work list. -/
  gone : (a.givens.map fun g => (g.node, g.place)).Nodup
  /-- The pair of a `given` is not on the work list: it was taken from it. -/
  gwork : ∀ g ∈ a.givens, ∀ x ∈ M.work.val, x.1.val = g.node → ps[x.2.val]? ≠ some g.place
  inserted : ∀ e ∈ a.edges, RecordEdge nodes w W heap ps T a e ∨ ClassInsertion w T a e
  held : ∀ g ∈ a.givens, GivenHeld heap g.place
  recordOrigin : ∀ n σ, n < a.nodes → σ ∈ a.places n →
    (∃ i : Nat, ps[i]? = some σ ∧ W.finished.val[i]? = some true) ∨ VisitOrigin w π₀ T σ σ

/-- **The places met are bounded** at every state of the loop, in the ledger. -/
theorem closeInvL_pcount {π₀ : Place} {D : Finset Place} {vals : List eval.request.ReqVal}
    {kind : ClosureKind} (hAO : AskOk w A wid (GR w π₀) (GA w π₀) D)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} {a : AClosed}
    (h : CloseInvL nodes Λ ctx w wid π₀ vals kind W heap ps T M a) : pcount a ≤ metBound D :=
  pcount_le h.mach h.world.wf h.world.rep.table.2.1
    (fun n σ hn hσ => ⟨met_inD hAO h.world.run (h.met n σ hn hσ), (h.met n σ hn hσ).2.2.2⟩) h.ein

/-- **The loop of `close`** from a state of `CloseInv`: at its end the work list is empty, in a
step of the world, with `CloseInv`. -/
theorem close_loop_specL (E : Demand.Env w A L) (hwe : WfExprs nodes)
    (hsite : SiteSpec nodes ctx w) (hN : ctx.program.exprs.nodes.val = nodes)
    (hca : Encode.CtxAgree ctx w.ctx.prog w.ctx.ann) (ho : OpenOf w wid) {π₀ : Place}
    (hGM : ∀ T, GR w π₀ T → GoodMet w T) (hTC : ∀ T, GR w π₀ T → TabCover Λ.U w T)
    (hGL : GlobLedgerPrefix nodes Λ ctx w A wid π₀)
    (ann : A = Λ.A) (counts : QueryTop.VisitCounts ctx w wid π₀ Λ.P Λ.A Λ.N) {D : Finset Place}
    (hAO : AskOk w A wid (GR w π₀) (GA w π₀) D)
    (hEns : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD (GR w π₀) (QueryTop.CallerAsk w π₀) σ)
    (hUC : ∀ T σ, GR w π₀ T → (∃ ρ, Asked w T π₀ ρ ∧ Done w T ρ σ) →
      HoldF (Region w) σ.frame → σ ∈ Λ.U.slots T →
      PlaceCover Λ.U w (GR w π₀) T σ (fun read => MayReadOwn w σ read ∧ ∃ t, GR w π₀ t ∧ read ∈ Λ.U.slots t))
    (hg0 : GoodP w A π₀) (hF0 : HoldF (Region w) π₀.frame)
    (hZ0 : HoldF (NoZ w.ctx.prog A) π₀.frame) {kind : ClosureKind}
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key}
    {M0 : eval.query.machine.Machine} {a0 : AClosed}
    (h0 : CloseInvL nodes Λ ctx w wid π₀ ctx.request.values.val kind W0 heap0 ps0 T0 M0 a0)
    {tm0 : Nat → Place → Nat} {et0 : Nat × Key × Nat → Nat} {clk0 : Nat}
    (paid : QueryTop.OrdinaryBalance ctx w wid π₀ .query (GR w π₀) T0 ps0 ∅)
    (hO0 : CloseOrd w π₀ kind a0 tm0 et0 clk0)
    (hroomS : ∀ W heap ps T M a, MStepL nodes Λ ctx w wid (GR w π₀) W0 heap0 ps0 T0 W heap ps T .physical →
      CloseInvL nodes Λ ctx w wid π₀ ctx.request.values.val kind W heap ps T M a →
      ∀ n σ, n < a.nodes → σ ∈ a.places n → VRoomL Λ.P Λ.A Λ.N w M a σ
        (FinishedVisitReads nodes Λ ctx w wid π₀ σ)) :
    eval.query.machine.close_loop W0.ctx.program W0.ctx.annotations W0.ctx.tables
      W0.ctx.request W0.kind W0.rows_limit W0.depth_limit W0.table W0.canon W0.swaps W0.finished
      W0.waiting W0.asked W0.wanted W0.runs W0.gives W0.classes W0.reached W0.renamer W0.depths
      W0.globals W0.global_sets heap0 M0 ⦃ r => ∃ W heap ps T M a, r = tup W (heap, M.out) ∧
      MStepL nodes Λ ctx w wid (GR w π₀) W0 heap0 ps0 T0 W heap ps T .physical ∧
      CloseInvL nodes Λ ctx w wid π₀ ctx.request.values.val kind W heap ps T M a ∧
      (∃ tm et clk, CloseOrd w π₀ kind a tm et clk) ∧ M.work.val = [] ∧
      ∃ calls, VisitSequence nodes ctx w wid π₀ ps0 T0 ps T calls ∧
        CloseTrace W0 heap0 M0 W heap M.out calls ⦄ := by
  subst A
  unfold eval.query.machine.close_loop
  apply loop.spec_decr_nat
    (measure := fun x : WTup (eval.heap.Heap × eval.query.machine.Machine) =>
      (wx x).2.work.val.length + 2 * (metBound D - rcount (wx x).2))
    (inv := fun x => ∃ W heap ps T M a, x = tup W (heap, M) ∧
      MStepL nodes Λ ctx w wid (GR w π₀) W0 heap0 ps0 T0 W heap ps T .physical ∧
      CloseInvL nodes Λ ctx w wid π₀ ctx.request.values.val kind W heap ps T M a ∧
      (∃ calls, VisitSequence nodes ctx w wid π₀ ps0 T0 ps T calls ∧
        ClosePrefix PrivateKeep W0 heap0 M0 W heap M calls) ∧
      QueryTop.OrdinaryBalance ctx w wid π₀ .query (GR w π₀) T ps ∅ ∧ ∃ tm et clk, CloseOrd w π₀ kind a tm et clk)
  · rintro x ⟨W, heap, ps, T, M, a, rfl, hst, hI, ⟨seen,history,path⟩, current, tm, et, clk, hO⟩
    simp only [tup]
    unfold eval.query.machine.close_loop.body
    by_cases hemp : M.work.val = []
    · have hb : alloc.vec.Vec.is_empty M.work = ok true := by
        simp [alloc.vec.Vec.is_empty, hemp]
      rw [hb, bind_ok]
      simp only [↓reduceIte, spec_ok]
      exact ⟨W, heap, ps, T, M, a, rfl, hst, hI, ⟨tm, et, clk, hO⟩, hemp,seen,history,M,path,hemp,rfl,⟨_,_,_,hI.mach⟩,
        by simp [closeBodyAt,eval.query.machine.close_loop.body,hb,tup]⟩
    · obtain ⟨wk0, x, hsplit⟩ : ∃ wk0 x, M.work.val = wk0 ++ [x] :=
        ⟨M.work.val.dropLast, M.work.val.getLast hemp, (List.dropLast_append_getLast hemp).symm⟩
      have hb : alloc.vec.Vec.is_empty M.work = ok false := by
        simp [alloc.vec.Vec.is_empty, hsplit]
      rw [hb, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len M.work) (y := 1#usize)
        (by simp [hsplit])
      have hi' : i.val = wk0.length := by simp [hsplit] at hiv; omega
      rw [hi, bind_ok]
      have hxi : M.work.val[i.val]? = some x := by rw [hsplit, hi']; simp
      rw [vec_index_ok hxi, bind_ok]
      obtain ⟨node, c⟩ := x
      refine spec_bind (with_call (alloc.vec.Vec.resize_spec (BuiltinClone (Usize × Usize)) M.work i
        (0#usize, 0#usize) (meas_builtin_clone _ _))) ?_
      rintro v7 ⟨resize,hv7⟩
      have hv7' : v7.val = wk0 := by
        rw [hv7, Lemma.Link.QuerySearch.resize_eq_take _ _ _ (by rw [hsplit, hi']; simp), hsplit,
          hi']
        simp
      have hxm : (node, c) ∈ M.work.val := by rw [hsplit]; simp
      obtain ⟨hn, π, hc, hπa⟩ := work_place hI.mach hxm
      dsimp only at hn hc hπa
      obtain ⟨ρ, src⟩ := hI.sources _ _ hn hπa
      obtain ⟨hρ, hd⟩ := src.asked_done
      obtain ⟨-, ⟨c', hc', hrec⟩, hinn, hpre⟩ := hI.met _ _ hn hπa
      have hnd : ps.Nodup := hI.world.rep.table.2.1
      have hcc : c' = c.val := ps_inj hnd hc' hc
      subst hcc
      have hG : GoodMet w T := hGM T hI.world.run
      obtain ⟨hgP, hFπ, hNZ⟩ := canon_facts E hG hg0 hF0 hZ0 hρ hd
      obtain ⟨nR, hnR, rG, rN, rI, rE, rV, rW, rGl⟩ :=
        hroomS W heap ps T M a hst hI _ _ hn hπa
      set M1 : eval.query.machine.Machine := { M with work := v7 } with hM1
      have hwk1 : M1.work.val.length = M.work.val.length - 1 := by
        rw [hM1]; dsimp only; rw [hv7', hsplit]; simp
      have hM1r : MachRep ctx.request.values.val heap ps M1 a :=
        machRep_work hI.mach (fun q hq => by rw [hsplit]; rw [hv7'] at hq; simp [hq])
      have hN1 : W.ctx.program.exprs.nodes.val = nodes := by rw [hI.world.hctx]; exact hN
      obtain ⟨_, _, _, ledger, _⟩ := hI.world.led
      obtain ⟨cK, cR⟩ := hUC T π hI.world.run ⟨ρ, hρ, hd⟩ hFπ
        (ledger.ledger.places π (List.mem_of_getElem? hc)) _ hinn
      have recordAt : W.finished.val[c.val]? = some true ∨ VisitOrigin w π₀ T π π := by
        rcases hI.recordOrigin _ _ hn hπa with ⟨i,atI,fin⟩ | source
        · exact .inl ((ps_inj hnd atI hc) ▸ fin)
        · exact .inr source
      refine spec_bind (with_call (visit_specL E hwe hsite hN hca ho hGM hTC hGL hEns
        hI.world (M := M1)
        current hg0 hF0 hI.krep
        hM1r hI.eb hI.fx hI.classRoots hI.origins hn hI.clean hI.ein hπa hc
        src recordAt hgP hNZ hFπ hinn hpre hnR cK cR rG rN rI rE rV (by omega)
        (fun hog M' a' h3 h4 h5 h6 h7 => rGl hog M' a' h3 h4 h5 h6 (by omega)))) ?_
      rintro ⟨M', W', heap'⟩ ⟨visit,ps', T', a', hst', ⟨calls,steps,turn⟩, hM', hE', hFx', hWM, hAE, hgv, hcl', hcln',
        hei', hCR', horig', hnew, hrd, hedg, hglob⟩
      dsimp only at hst' hM' hE' hFx' hWM hAE hgv hcl' hcln' hei' hnew hrd hedg hglob ⊢
      simp only [Std.uncurry_apply_pair, spec_ok]
      set a1 : AClosed := { a with givens := a.givens ++ givenAt w a node.val π } with ha1
      have hAE0 : AExt a a' := (aExt_given a _).trans hAE
      have hnd' : ps'.Nodup := hst'.state.rep.table.2.1
      obtain ⟨xf, hwf, hxnd, hxnew⟩ := workMet_fresh hnd' hAE
        (fun n hn => places_nodup hI.mach hnd hn) (fun n hn => places_nodup hM' hnd' hn) hWM
      obtain ⟨xs, hwx, hpc, hxs, hold⟩ := hWM
      -- the invariant at the new state
      have hmet' : ∀ n σ, n < a'.nodes → σ ∈ a'.places n → Met w π₀ T' ps' W' a' n σ := by
        intro n σ hn' hσ
        rcases hnew n σ hn' hσ with ⟨hna, hσa⟩ | hvn
        · exact met_mono hst'.tpre hst'.pre hst'.keeps hAE0 hna (hI.met n σ hna hσa)
        · rcases hvn.2 with ⟨ρ', hr', -, hd', ⟨c2, hc2, hf2⟩, hcase⟩ | ⟨⟨hA, hinn', hpre', -, hmem⟩, -⟩
          · have hρT := asked_prefix hst'.tpre hρ
            have hdT := done_prefix hst'.tpre hd
            refine ⟨⟨ρ', read_asked hρT hdT hr', hd'⟩, ⟨c2, hc2, Or.inl hf2⟩, ?_⟩
            rcases hcase with ⟨e1, rfl, hi1, hp1⟩ | ⟨he, -⟩
            · subst e1; rw [(hAE0.old _ hn).1]; exact ⟨hi1, hp1⟩
            · obtain ⟨h1, -, h3⟩ := hE' n σ hn' he
              exact ⟨h1, by rw [h3]; exact List.take_prefix _ _⟩
          · obtain ⟨hA1, τ, hτ, hdτ⟩ := hA T' (List.prefix_refl _)
            obtain ⟨c2, hc2⟩ := List.mem_iff_getElem?.mp hmem
            exact ⟨⟨τ, hτ, hdτ⟩, ⟨c2, hc2, Or.inr hA1⟩, hinn', hpre'⟩
      have hvis : Visited w kind T' a' node.val π := by
        refine ⟨fun ρ' hr hf => ?_, hglob, fun g hg => ?_⟩
        · rcases hrd ρ' hr hf with h1 | ⟨π', h1, -, h4, h3⟩
          · exact Or.inl h1
          · exact Or.inr ⟨π', h1, by rw [(hAE0.old _ hn).1]; exact h4, h3⟩
        · rw [givenAt_congr (hAE0.old _ hn).1] at hg
          rw [hgv]
          exact List.mem_append_right _ hg
      obtain ⟨ar, fin, inserted⟩ := hedg
      have hI' : CloseInvL nodes Λ ctx w wid π₀ ctx.request.values.val kind W' heap' ps' T' M' a' := by
        refine ⟨hst'.stateL, by rw [hcl']; exact hI.krep, hM', hE', hCR', horig', hFx', hcln', hei', ?_, hmet', ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro n σ hn' hσ
          rcases hnew n σ hn' hσ with ⟨hna, hσa⟩ | hnext
          · obtain ⟨q, hq⟩ := hI.sources n σ hna hσa
            exact ⟨q, hq.prefix hst'.tpre⟩
          · exact hnext.1
        · intro n σ hn' hσ
          rcases hold n σ hn' hσ with ⟨hna, hσa⟩ | ⟨y, hy, hy1, hy2⟩
          · rcases hI.todo n σ hna hσa with ⟨y, hy, hy1, hy2⟩ | hv
            · rw [hsplit] at hy
              rcases List.mem_append.mp hy with hy | hy
              · left
                refine ⟨y, ?_, hy1, getElem?_of_prefix hst'.pre hy2⟩
                rw [hwx]
                exact List.mem_append_left _ (by rw [hM1]; dsimp only; rw [hv7']; exact hy)
              · simp only [List.mem_singleton] at hy
                subst hy
                dsimp only at hy1 hy2
                rw [hc] at hy2
                cases hy2
                subst hy1
                right
                exact hvis
            · right
              exact visited_mono hst'.tpre hAE0 hI.clean hna hv
          · left
            exact ⟨y, by rw [hwx]; exact List.mem_append_right _ hy, hy1, hy2⟩
        · intro g hg
          rw [hgv] at hg
          rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨n, σ, hn1, hσ1, hg1⟩ := hI.givens g hg
            refine ⟨n, σ, lt_of_lt_of_le hn1 hAE0.nodes, (hAE0.old n hn1).2.2.subset hσ1, ?_⟩
            rw [givenAt_congr (hAE0.old n hn1).1]
            exact hg1
          · refine ⟨node.val, π, lt_of_lt_of_le hn hAE0.nodes, (hAE0.old _ hn).2.2.subset hπa,
              ?_⟩
            rw [givenAt_congr (hAE0.old _ hn).1]
            exact hg
        · -- the work list stays without duplicates
          have hwk0 : M1.work.val = wk0 := by rw [hM1]; exact hv7'
          have hnd0 : (wk0 ++ [(node, c)]).Nodup := hsplit ▸ hI.wnd
          rw [hwf, hwk0]
          refine List.nodup_append.mpr ⟨(List.nodup_append.mp hnd0).1, hxnd, ?_⟩
          rintro y hy z hz rfl
          have hyM : y ∈ M.work.val := by rw [hsplit]; exact List.mem_append_left _ hy
          obtain ⟨hy1, σ, hσ, hσa⟩ := work_place hI.mach hyM
          exact hxnew y hz σ (getElem?_of_prefix hst'.pre hσ) ⟨hy1, hσa⟩
        · -- one `given` per visited pair
          rw [hgv, List.map_append]
          refine List.nodup_append.mpr ⟨hI.gone, ?_, ?_⟩
          · rcases givenAt_one w a node.val π with h0 | ⟨g, h0, -, -⟩ <;> rw [h0] <;> simp
          · intro p hp q hq hpq
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
            obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hq
            obtain ⟨e1, e2⟩ := givenAt_mem hg'
            simp only [Prod.mk.injEq] at hpq
            exact hI.gwork g hg (node, c) hxm (by rw [hpq.1, e1]) (by rw [hc, hpq.2, e2])
        · -- the pair of a `given` is not on the work list
          have hwk0 : M1.work.val = wk0 := by rw [hM1]; exact hv7'
          have hnd0 : (wk0 ++ [(node, c)]).Nodup := hsplit ▸ hI.wnd
          intro g hg y hy hyg hσg
          rw [hwf, hwk0] at hy
          rw [hgv] at hg
          rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨n1, σ1, hn1, hσ1, hg1⟩ := hI.givens g hg
            obtain ⟨e1, e2⟩ := givenAt_mem hg1
            rcases List.mem_append.mp hy with hy | hy
            · have hyM : y ∈ M.work.val := by rw [hsplit]; exact List.mem_append_left _ hy
              obtain ⟨-, σ, hσ, -⟩ := work_place hI.mach hyM
              rw [getElem?_of_prefix hst'.pre hσ] at hσg
              exact hI.gwork g hg y hyM hyg (by rw [hσ, hσg])
            · exact hxnew y hy g.place hσg ⟨by rw [hyg, e1]; exact hn1, by rw [hyg, e1, e2]; exact hσ1⟩
          · obtain ⟨e1, e2⟩ := givenAt_mem hg
            rcases List.mem_append.mp hy with hy | hy
            · have hyM : y ∈ M.work.val := by rw [hsplit]; exact List.mem_append_left _ hy
              obtain ⟨-, σ, hσ, -⟩ := work_place hI.mach hyM
              have hσ' := getElem?_of_prefix hst'.pre hσ
              rw [hσ', e2, Option.some.injEq] at hσg
              subst hσg
              have hyc : y = (node, c) :=
                Prod.ext (UScalar.eq_of_val_eq (hyg.trans e1)) (UScalar.eq_of_val_eq (ps_inj hnd hσ hc))
              subst hyc
              exact (List.nodup_append.mp hnd0).2.2 _ hy _ (List.mem_singleton_self _) rfl
            · exact hxnew y hy g.place hσg ⟨by rw [hyg, e1]; exact hn, by rw [hyg, e1, e2]; exact hπa⟩
        · intro e he
          rcases inserted e he with old | ⟨read, mem, -, -, dest, done, route⟩ | cls
          · exact (hI.inserted e old).imp (fun h => h.ext hst' hAE0)
              (fun h => h.ext hAE0 hst'.tpre)
          · exact Or.inl ⟨node.val, π, ar, read, dest, hn.trans_le hAE0.nodes,
              (hAE0.old _ hn).2.2.subset hπa, fin, mem, done, route⟩
          · exact Or.inr cls.2
        · intro g hg
          rw [hgv] at hg
          rcases List.mem_append.mp hg with old | new
          · exact givenHeld_mono (hI.held g old) hst'.ext
          · rw [(givenAt_mem new).2]
            exact givenHeld_of_fin E hGM hst'.stateL (done_prefix hst'.tpre hd) fin
        · intro n σ hn' member
          rcases hnew n σ hn' member with ⟨old,mem⟩ | ⟨_,own | global⟩
          · rcases hI.recordOrigin n σ old mem with ⟨i,slot,fin⟩ | visited
            · exact .inl ⟨i,getElem?_of_prefix hst'.pre slot,fin_keep hst'.keeps fin⟩
            · exact .inr (visited.prefix hst'.tpre)
          · obtain ⟨_,_,_,_,finished,_⟩ := own
            exact .inl finished
          · obtain ⟨_,τ,_,done⟩ := global.1.1 T' (List.prefix_refl _)
            exact .inr (.global (src.prefix hst'.tpre) global.2.1 (done_self E (hGM _ hst'.state.run) done))
      have hO' : CloseOrd w π₀ kind a' (tmS a tm clk) (etS a et clk) (clk + 1) := by
        have hG' : GoodMet w T' := hGM T' hst'.state.run
        refine closeOrd_step E hO hn hπa hI.clean hAE0 hE' hG' (fun ρ' hr => ?_)
          (fun n σ hn' hσ => (hnew n σ hn' hσ).imp_right And.right) (fun e he => (inserted e he).imp_right
            (VisitInsertion.visitEdge (finRec_exact hst'.state.rep fin)))
        exact (asked_good E hG hg0 hF0 (read_asked hρ hd hr)).2.2
      have visitHistory : VisitTransfer nodes ctx w wid π₀ ps T ps' T' := ⟨calls,steps⟩
      have body : closeBodyAt W heap M = ok (.cont (tup W' (heap',M'))) := by
        simp only [closeBodyAt,eval.query.machine.close_loop.body,hb,bind_ok,Bool.false_eq_true,
          ↓reduceIte,hi,vec_index_ok hxi,resize,Std.uncurry_apply_pair]
        rw [visit,bind_ok]
        rfl
      have next := QueryTop.visit_balance current (hN ▸ visitHistory) E hGM hg0 hF0
      have returned := QueryTop.ordinary_physical_return hst' next E hGM hg0 hF0
        (List.prefix_refl _) hst'.state.run (counts _ hst'.state.run) (by simp)
      refine ⟨⟨W', heap', ps', T', M', a', rfl, hst.trans returned, hI',
        ⟨seen ++ calls,fun H law prior start => by
          simpa only [List.append_assoc] using steps H law _ (history H law prior start),
          path.next body hi hxi resize (by rw [hv7']; exact hsplit) visit turn⟩,
        next, _, _, _, hO'⟩, ?_⟩
      have hb' := closeInvL_pcount hAO hI'
      have hb0 := closeInvL_pcount hAO hI
      have e1 := rcount_eq hI'.mach
      have e0 := rcount_eq hI.mach
      have hpc' : pcount a' = pcount a + xs.length := hpc
      have hwl : M'.work.val.length = M.work.val.length - 1 + xs.length := by
        rw [hwx, List.length_append, hwk1]
      have hpos : 1 ≤ M.work.val.length := by rw [hsplit]; simp
      show M'.work.val.length + 2 * (metBound D - rcount M') <
        M.work.val.length + 2 * (metBound D - rcount M)
      rw [e1, e0, hwl, hpc']
      rw [hpc'] at hb'
      omega
  · have initialStep := QueryTop.ordinary_physical_return (MStepL.refl h0.world) paid E hGM hg0 hF0
      (List.prefix_refl _) h0.world.run (counts _ h0.world.run) (by simp)
    exact ⟨W0, heap0, ps0, T0, M0, a0, rfl, initialStep, h0, ⟨[],fun _ _ _ initial => by simpa using initial,.start⟩, paid, tm0, et0, clk0, hO0⟩

end Lemma.Link.QueryClose
