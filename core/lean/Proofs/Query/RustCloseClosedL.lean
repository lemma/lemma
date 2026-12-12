module
public import Proofs.Query.RustCloseClosed
public import Proofs.Query.RustCloseMainL

/-! Route B, layer 6 (rd-run-20): **`close` establishes `ClosedSem`, in the ledger**
(`close_closedL`): `close_specL`, then `closed_sem` of the state of the loop, which forgets the
ledger (`CloseInvL.toCloseInv`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Ir.FramesSitedProof Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {L : Limits} {wid : Bool}

/-- The state of the loop in the ledger is a state of the loop. -/
theorem CloseInvL.toCloseInv {π₀ : Place} {vals : List eval.request.ReqVal} {kind : ClosureKind}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} {a : AClosed}
    (h : CloseInvL nodes Λ ctx w wid π₀ vals kind W heap ps T M a) :
    CloseInv nodes ctx w wid π₀ vals kind W heap ps T M a :=
  ⟨h.world.toMWorld, h.krep, h.mach, h.eb, h.fx, h.clean, h.ein, h.met, h.todo, h.givens⟩

/-- **`close` of the entry `π₀` in the ledger** for the closure `k` of the kind `kind`: in a step of
the world of the run, the heap returned is well formed, the closure returned stands for a closure
`a` (`ClosedRep`), and `a` is `ClosedSem` of the kind `kind` from `π₀`. -/
theorem close_closedL (E : Demand.Env w A L) (hwe : WfExprs nodes)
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
    (hTab : ∀ T ρ σ, GR w π₀ T → Asked w T π₀ ρ → Done w T ρ σ →
      (∀ k, ¬ RootAt (Place.path σ) k) → oP (fun _ => True) σ)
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
    eval.query.machine.close W0 heap0 q k ⦃ r => ∃ ps T a,
      MStepL nodes Λ ctx w wid (GR w π₀) W0 heap0 ps0 T0 r.2.1 r.2.2 ps T .physical ∧
      WfHeap nodes r.2.2 ∧ ClosedRep ctx.request.values.val r.2.2 ps r.1 a ∧
      ClosedSem w a π₀ kind ∧
      QueryTop.StartsPrefix ctx w wid π₀ (GR w π₀) W0 heap0 q k ps0 T0 ps T ∧
      QueryTop.VisitInputBalance ctx w wid π₀ kind (GR w π₀) ps0 T0 W0 heap0 q k r.2.1 r.2.2 r.1 ps T ∧
      ∃ M, CloseInvL nodes Λ ctx w wid π₀ ctx.request.values.val kind r.2.1 r.2.2 ps T M a ⦄ := by
  refine spec_mono (close_specL E hwe hsite hN hca ho hGM hTC hGL ann counts hAO hEns hUC hg0 hF0 hZ0 hP0
    hk hW0 hU0 hq prior hroomS) ?_
  rintro r ⟨ps, T, M, a, hst, hI, ⟨tm, et, clk, hO⟩, hr1, hwk, start, visitInput⟩
  refine ⟨ps, T, a, hst, hI.world.wf, by rw [hr1]; exact hI.mach.out, ⟨tm, et, ?_⟩, start, visitInput, M, hI⟩
  exact closed_sem E hGM hg0 hF0 hZ0 hTab hI.toCloseInv hO hwk

end Lemma.Link.QueryClose
