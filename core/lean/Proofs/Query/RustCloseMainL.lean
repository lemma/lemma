module
public import Proofs.Query.RustCloseMain
public import Proofs.Query.RoomLedgerOrdinary
public import Proofs.Query.RustCloseLoopL
public import Proofs.Query.RustCloseRouteL

/-! Route B, layer 6 (rd-run-20): **`close` in the ledger** (`close_specL`): node 0, the entry
followed (`starts_specL`) and routed from node 0 (`route_specL`, its keys covered by `RouteCover` at
the base `0`), then the loop (`close_loop_specL`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Ir.FramesSitedProof Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {L : Limits} {wid : Bool}

/-- **`CloseInvL` of the start**: nothing met. -/
theorem closeInvL_init {π₀ : Place} {vals : List eval.request.ReqVal} {kind : ClosureKind}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} (hW : MWorldL nodes Λ ctx w wid (GR w π₀) W heap ps T)
    (hk : KindRep M.out.closure kind) (h : MachRep vals heap ps M (aInit kind)) :
    CloseInvL nodes Λ ctx w wid π₀ vals kind W heap ps T M (aInit kind) := by
  have hw0 : M.work.val = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
    obtain ⟨-, σ, -, hσ⟩ := work_place h hx
    simp [aInit] at hσ
  refine ⟨hW, hk, h, fun n π _ he => by simp [aInit] at he, (fun n _ _ hb => absurd rfl hb),
    (fun _ _ _ he => by simp [aInit] at he), fun n _ _ => ⟨?_, Or.inl rfl⟩,
    fun _ _ => rfl, fun n c _ he => by simp [aInit] at he, fun n σ _ hσ => by simp [aInit] at hσ, fun n σ _ hσ => by simp [aInit] at hσ,
    fun n σ _ hσ => by simp [aInit] at hσ, fun g hg => by simp [aInit] at hg, by rw [hw0]; simp,
    by simp [aInit], fun g hg => by simp [aInit] at hg, fun e he => by simp [aInit] at he, fun g hg => by simp [aInit] at hg, fun n σ _ hσ => by simp [aInit] at hσ⟩
  exact fixedIn_zero T _

/-- **The entry routed from node 0** keeps `CloseInvL`: the place met is its canonical place, in
node 0 or as the entry of its node, on the work list. -/
theorem closeInvL_route {π₀ : Place} {vals : List eval.request.ReqVal} {kind : ClosureKind}
    {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps ps' : List Place}
    {T T' : List Key} {M M' : eval.query.machine.Machine} {a' : AClosed} {π' : Place}
    (h : CloseInvL nodes Λ ctx w wid π₀ vals kind W heap ps T M (aInit kind))
    (hst : MStepL nodes Λ ctx w wid (GR w π₀) W heap ps T W' heap' ps' T')
    (hd : Done w T' π₀ π') (hfin : ∃ c : Nat, ps'[c]? = some π' ∧ W'.finished.val[c]? = some true)
    (hM : MachRep vals heap' ps' M' a') (hE : EntryBase a') (hFx : NodesFixed w T' a')
    (hP0 : Segment.position 0 ∉ π₀.frame.instance.path) (hRS : RouteStep (aInit kind) 0 π₀ π' a')
    (hWM : WorkMet ps' M.work.val M'.work.val (aInit kind) a') (hAE : AExt (aInit kind) a')
    (hcl : M'.out.closure = M.out.closure) (hgv : M'.out.givens = M.out.givens)
    (hg0 : M.out.givens.val = []) :
    CloseInvL nodes Λ ctx w wid π₀ vals kind W' heap' ps' T' M' a' := by
  have hn0 : (0 : Nat) < (aInit kind).nodes := by simp [aInit]
  have hga : a'.givens = [] := by
    have hl := hM.out.givens.length_eq
    rw [hgv, hg0] at hl
    exact List.eq_nil_of_length_eq_zero hl.symm
  have hw0 : M.work.val = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
    obtain ⟨-, σ, -, hσ⟩ := work_place h.mach hx
    simp [aInit] at hσ
  have hnd' : ps'.Nodup := hst.state.rep.table.2.1
  obtain ⟨xf, hwf, hxnd, -⟩ := workMet_fresh hnd' hAE (fun n _ => by simp [aInit])
    (fun n hn => places_nodup hM hnd' hn) hWM
  refine ⟨hst.stateL, by rw [hcl]; exact h.krep, hM, hE, (by rw [(routeStep_entry hP0 hRS).2]; exact fun n _ _ hb => absurd rfl hb),
    (by rw [(routeStep_entry hP0 hRS).2]; intro n c hn he; cases he), hFx,
    routeStep_clean hRS hn0 h.clean, routeStep_entryIn hRS h.ein, fun n σ hn hσ => ?_, fun n σ hn hσ => ?_,
    fun n σ hn hσ => ?_, fun g hg => ?_, by rw [hwf, hw0]; exact hxnd, by rw [hga]; simp,
    (fun g hg => by rw [hga] at hg; cases hg), (by
      rw [(routeStep_entry hP0 hRS).2]
      intro e he
      cases he), (by rw [hga]; simp), ?_⟩
  · rcases routeStep_new hRS n σ hσ with hold | ⟨rfl, -⟩
    · simp [aInit] at hold
    · exact ⟨π₀, .entry hd⟩
  · rcases routeStep_new hRS n σ hσ with h1 | ⟨rfl, hcase⟩
    · simp [aInit] at h1
    · refine ⟨⟨π₀, .entry, hd⟩, ?_, ?_⟩
      · obtain ⟨c, hc, hf⟩ := hfin
        exact ⟨c, hc, Or.inl hf⟩
      · rcases hcase with ⟨rfl, e, hinn⟩ | ⟨-, he, -⟩
        · rw [(hAE.old 0 hn0).1, e]
          exact ⟨by simpa [aInit, Place.path] using hinn, by simp [aInit]⟩
        · obtain ⟨h1, -, h3⟩ := hE n σ hn he
          exact ⟨h1, by rw [h3]; exact List.take_prefix _ _⟩
  · obtain ⟨xs, hwx, -, -, hold⟩ := hWM
    rcases hold n σ hn hσ with ⟨-, h1⟩ | ⟨y, hy, hy1, hy2⟩
    · simp [aInit] at h1
    · left
      exact ⟨y, by rw [hwx]; exact List.mem_append_right _ hy, hy1, hy2⟩
  · have hl := hM.out.givens.length_eq
    rw [hgv, hg0] at hl
    rw [List.eq_nil_of_length_eq_zero hl.symm] at hg
    cases hg
  · intro n σ hn mem
    rcases routeStep_new hRS n σ mem with old | ⟨rfl,_⟩
    · simp [aInit] at old
    · exact .inl hfin

/-- **`close` in the ledger** of the entry `π₀` (the place of `q`) for the closure `k` of the kind `kind`: in a
step of the world of the run of `π₀`, the closure returned `M.out` with `CloseInvL` and an empty
work list. -/
theorem close_specL (E : Demand.Env w A L) (hwe : WfExprs nodes)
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
    (hZ0 : HoldF (NoZ w.ctx.prog A) π₀.frame) (hP0 : Segment.position 0 ∉ π₀.frame.instance.path)
    {k : eval.query.machine.Closure} {kind : ClosureKind} (hk : KindRep k kind)
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key}
    (hW0 : MWorldL nodes Λ ctx w wid (GR w π₀) W0 heap0 ps0 T0) (hU0 : RouteCover Λ.U T0 0 π₀)
    {q : eval.outcome.Place}
    (hq : PlaceRep nodes heap0 q π₀)
    (prior : QueryTop.OrdinaryBalance ctx w wid π₀ .query (GR w π₀) T0 ps0 ∅)
    (hroomS : ∀ W heap ps T M a, MStepL nodes Λ ctx w wid (GR w π₀) W0 heap0 ps0 T0 W heap ps T .physical →
      CloseInvL nodes Λ ctx w wid π₀ ctx.request.values.val kind W heap ps T M a →
      ∀ n σ, n < a.nodes → σ ∈ a.places n → VRoomL Λ.P Λ.A Λ.N w M a σ
        (FinishedVisitReads nodes Λ ctx w wid π₀ σ)) :
    eval.query.machine.close W0 heap0 q k ⦃ r => ∃ ps T M a,
      MStepL nodes Λ ctx w wid (GR w π₀) W0 heap0 ps0 T0 r.2.1 r.2.2 ps T .physical ∧
      CloseInvL nodes Λ ctx w wid π₀ ctx.request.values.val kind r.2.1 r.2.2 ps T M a ∧
      (∃ tm et clk, CloseOrd w π₀ kind a tm et clk) ∧ r.1 = M.out ∧ M.work.val = [] ∧
      QueryTop.StartsPrefix ctx w wid π₀ (GR w π₀) W0 heap0 q k ps0 T0 ps T ∧
      QueryTop.VisitInputBalance ctx w wid π₀ kind (GR w π₀) ps0 T0 W0 heap0 q k r.2.1 r.2.2 r.1 ps T ⦄ := by
  subst nodes
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  unfold eval.query.machine.close
  obtain ⟨cs, hcs, hcsv⟩ := vpush_ok (alloc.vec.Vec.new eval.query.machine.Context)
    ({ entry := none, base := 0#usize, base_len := 0#usize,
       definition := W0.ctx.program.root, rows := 0#usize } : eval.query.machine.Context)
    (by simp; omega)
  rw [hcs, bind_ok]
  refine spec_bind (with_call idSet_new_spec) ?_
  rintro s ⟨idsCall,hs⟩
  obtain ⟨pl, hpl, hplv⟩ := vpush_ok (alloc.vec.Vec.new eval.query.table.IdSet) s
    (by simp; omega)
  rw [hpl, bind_ok]
  refine spec_bind (with_call new_spec) ?_
  rintro kt ⟨ktCall,hkt, hwk⟩
  have hA0 : QueryTop.CallerAsk w π₀ T0 π₀ := ⟨.entry,fun _ => .entryAt⟩
  refine spec_bind (with_call (QueryTop.starts_prefix (Ask := QueryTop.CallerAsk w π₀) E hGM hg0 hF0 hk hwe (hEns π₀) hW0 hq hA0)) ?_
  rintro ⟨b, W1, heap1⟩ ⟨startCall,ps1, T1, hst1, keep1, hb, paid, start⟩
  dsimp only at hst1 hb
  simp only [Std.uncurry_apply_pair]
  have hcsv' : cs.val =
      [{ entry := none, base := 0#usize, base_len := 0#usize,
         definition := W0.ctx.program.root, rows := 0#usize }] := by simpa using hcsv
  have hplv' : pl.val = [s] := by simpa using hplv
  have hMi := machRep_init (vals := ctx.request.values.val) (ps := ps1) hst1.state.wf hk hkt hwk hs
    hcsv' rfl rfl rfl hplv'
  have hIi := closeInvL_init (π₀ := π₀) hst1.stateL hk hMi
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    refine spec_bind (with_call (close_loop_specL E hwe hsite rfl hca ho hGM hTC hGL ann counts hAO hEns hUC
      hg0 hF0 hZ0 hIi (paid ∅ prior) (closeOrd_init (fun hf => by simpa using hb.mpr hf))
      (fun W heap ps T M a h1 h2 => hroomS W heap ps T M a (hst1.trans h1) h2))) ?_
    rintro r ⟨loopCall,W3,heap3,ps3,T3,M3,a3,rfl,hst3,hI3,hO3,hwk3,visitHistory⟩
    show (ok (M3.out, W3, heap3) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨ps3, T3, M3, a3, hst1.trans hst3, hI3, hO3, rfl, hwk3, start.extend hst3.pre hst3.tpre,
      QueryTop.VisitInputBalance.ofLoop ⟨cs,s,pl,kt,false,W1,heap1,hcs,idsCall,hpl,ktCall,startCall,keep1,PrivateKeep.refl W1 heap1,rfl,rfl,rfl⟩
        loopCall hst1.state.rep hst3.state.rep hst3.pre hst3.tpre (fun _ => rfl) visitHistory paid⟩
  | true =>
    simp only [↓reduceIte, Std.bind_assoc]
    refine spec_bind (with_call (route_specL E hwe hsite hGM hTC hst1.stateL hMi
      (fun n π _ he => by simp [aInit] at he) hIi.fx (by simp [aInit]) (Or.inr rfl)
      (placeRep_mono (nodesMono_refl _) hst1.ext hq) (by simp [aInit]) (hEns π₀)
      ⟨.entry,fun _ => .entryAt⟩ (fun Tf _ hf _ _ => (hU0.mono (hst1.tpre.trans hf)))
      (by simp [aInit]; omega) (by simp [hkt]; omega)
      (by simp [hkt]; omega) (by simp; omega) (by simp; omega))) ?_
    rintro ⟨M2, W2, heap2⟩ ⟨routeCall,ps2, T2, π', a2, hst2, keep2, hd2, -, hfin2, hM2, hE2, hFx2, hRS, -, hWM,
      hAE, hcl2, hgv2, _, _, _, _, routeWork, id, produced⟩
    dsimp only at hst2 hd2 hfin2 hM2 hE2 hFx2 hRS hWM hAE hcl2 hgv2
    simp only [Std.uncurry_apply_pair, bind_ok]
    have hI2 := closeInvL_route hIi hst2 hd2 hfin2 hM2 hE2 hFx2 hP0 hRS hWM hAE hcl2 hgv2 rfl
    have hst12 := hst1.trans hst2
    have hO2 : CloseOrd w π₀ kind a2 (fun _ _ => 0) (fun _ => 0) 0 := by
      rw [(routeStep_entry hP0 hRS).2]
      exact closeOrd_entry (hb.mp rfl)
    refine spec_bind (with_call (close_loop_specL E hwe hsite rfl hca ho hGM hTC hGL ann counts hAO hEns hUC
      hg0 hF0 hZ0 hI2 ((paid ∅ prior).ensure (hst1.state.hctx ▸ produced) .entryAt hst2.tpre
        hst1.state.run hst2.pre E hGM hg0 hF0) hO2
      (fun W heap ps T M a h1 h2 => hroomS W heap ps T M a (hst12.trans h1) h2))) ?_
    rintro r ⟨loopCall,W3,heap3,ps3,T3,M3,a3,rfl,hst3,hI3,hO3,hwk3,visitHistory⟩
    show (ok (M3.out, W3, heap3) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨ps3, T3, M3, a3, hst12.trans hst3, hI3, hO3, rfl, hwk3, start.extend (hst2.pre.trans hst3.pre) (hst2.tpre.trans hst3.tpre),
      QueryTop.VisitInputBalance.ofLoop ⟨cs,s,pl,kt,true,W1,heap1,hcs,idsCall,hpl,ktCall,startCall,keep1,keep2,routeCall,routeWork⟩
        loopCall hst2.state.rep hst3.state.rep hst3.pre hst3.tpre (fun skip => (skip (hb.mp rfl)).elim) visitHistory
        (fun debt prior => (paid debt prior).ensure (hst1.state.hctx ▸ produced) .entryAt hst2.tpre
          hst1.state.run hst2.pre E hGM hg0 hF0)⟩

end Lemma.Link.QueryClose
