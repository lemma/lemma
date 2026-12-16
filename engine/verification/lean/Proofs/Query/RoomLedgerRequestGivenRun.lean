module
public import Proofs.Query.RoomLedgerRequestRuns
public import Proofs.Room.IsolatedHeap
public import Proofs.Query.SearchRangeIsolated
public import Proofs.Query.RoomLedgerAStep
public import Proofs.Query.RoomLedgerStepSearch

/-! Running a given with the records collected by its previous attempts. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes Lemma.eval.query.astep

namespace Lemma.Link.QueryTop

open HeapSpec QueryAStep QueryWorld QuerySearch Lemma.Ir.AbsStep Lemma.Ir.Demand
  Lemma.Ir.OutcomeReach Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

variable {w : World} {A : Annotations} {L : Limits} {Φ : Ir.Frame} {l : Nat}
  {fb : Option Expr} {cells base : Nat} {π : Place} {gs : List Place}

/-- Every suspended search extends its own set by the missing places
reported by the translated loop, including the tail of the miss vector. -/
def GivenNext (w : World) (π : Place) (gs : List Place) (nodes : List ir.program.Node) :
    (core.result.Result Gathered eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place → Prop
  | (.Ok _,_,_,_) => True
  | (.Err q,h,_,more) => ∃ σ ms, PlaceRep nodes h q σ ∧
      List.Forall₂ (PlaceRep nodes h) more.val ms ∧
      (∀ ρ ∈ σ :: ms, MayReadOwn w π ρ) ∧ otherAsked w π (gs ++ σ :: ms) = otherAsked w π gs

/-- An unseeded concrete search with the physical budget for this launch. -/
theorem requestSearchAt {Cr Cost : Nat} {look : Look} {heap : eval.heap.Heap} {p dt mode}
    {R : Place → ARec} {Ob : List RoomLedger.SObj}
    (F : FamWorld w A L) (reach : Reached w A π)
    (budget : base * bCell ≤ AddressWidth.w32.roomLimit)
    (buffers : StepBuffers w.ctx.prog A L.rows cells)
    (request : w.ctx.RequestCostWithin cells) (word : Usize.max = 2^32 - 1)
    (context : CtxRep look.ctx heap w.ctx) (valid : WfCtx look.ctx heap)
    (input : StepInput w.ctx) (delta : w.ctx.δ = δRust)
    (wf : WfHeap look.ctx.program.exprs.nodes.val heap) (small : CellsSmall heap)
    (start : HeapRanges heap) (depth : DepthRep look.ctx.program.exprs.nodes.val heap dt)
    (rep : PlaceRep look.ctx.program.exprs.nodes.val heap p π)
    (reps : ReadRepsRep look.ctx.program.exprs.nodes.val heap look.reps gs R)
    (records : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ))
    (dem : ∀ ρ ∈ gs, Demands w π ρ)
    (md : modeOf' mode = modeOf π.expr)
    (limit : look.limit.val = w.depthLimit)
    (objects : ∀ x ∈ givenOg w π, x ∈ Ob)
    (ne : ¬ π.IsElement) (searched : Searched π.expr) (direct : ConcreteVisit π.expr)
    (static : SearchStatic w π Cr Cost)
    (physical : let S := searchEnv look.ctx heap w R gs π Cr Cost Ob
                let cap := heap.cells.val.length + S.T * (Cost + 5) + unheld S.nodes heap Ob
                LoopRoom S cap look.reps ∧ cap ≤ base) :
    let S := searchEnv look.ctx heap w R gs π Cr Cost Ob
    eval.query.astep.search heap dt look p mode noFixed (alloc.vec.Vec.new _)
      ⦃ r => SearchPost S (alloc.vec.Vec.new _) r ∧ SearchRun look p mode heap dt r ⦄ := by
  intro S
  let cap := heap.cells.val.length + S.T * (Cost + 5) + unheld S.nodes heap Ob
  obtain ⟨room,bound⟩ := physical
  have good := reached_good reach
  have sites := fun ρ h => reached_good (reached_demand reach (dem ρ h))
  have search := searchStep_searched (π := π) searched
  obtain ⟨_,_,_,world⟩ := QueryAStep.reached_hyp reach
  have total := searchTotal_searched F.hyp (qWorld_rowsFixed world) records sites good ne searched
  have side := static.hcost R gs records dem
  have loop : LoopFacts S cap look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      mode look.reps look.limit := {
    nodes := rfl
    wfe := valid.1.1
    raise := ⟨context.1,valid.1,delta,valid.2.2.2.2⟩
    modeEq := md.symm
    values := fun h => (modeOf_ne_values π.expr (md.symm.trans (congrArg modeOf' h))).elim
    repsRep := reps
    lim := limit
    wit := wit_of_ps witB_le
    reads := static.hCr R gs records dem
    room := room }
  have node : ∀ h, HeapStepRoom h → NodeOkAt S look.ctx p cap h := fun _ hroom =>
    nodeOkAt_searchG (π := π) stepAtAll StepRefinesGrow.given_proof stepGrow_project stepGrow_nameBinder
      F.hyp (reached_ann reach) rfl rfl rfl rfl rep trivial static.hfits static.hx total
      context valid input delta hroom records sites good search side
      (static.hCost R gs records dem) static.hCostN
      (fun fs hr x hx => objects x (searchStatic_hOb reach ne R gs records dem fs hr x hx))
  have charged := (Nat.mul_le_mul_right _ bound).trans budget
  exact search_run_at (L := S) (look := look) (π := π) start F.hyp (reached_ann reach) rfl rfl context valid
    input delta records sites good rep search side loop node (uniform_searchCharge S look.ctx p)
    charged (buffers.searchWrites request F.hyp records sites good search charged) rfl direct word rfl wf small depth

/-- The ordinary single-site charge funds all visits, including the initial
read representatives and the final miss vector. -/
theorem requestSearchRun {Cr Cost : Nat} {look : Look} {heap : eval.heap.Heap} {p dt mode}
    {R : Place → ARec} {Ob : List RoomLedger.SObj}
    (F : FamWorld w A L) (reach : Reached w A π)
    (budget : base * bCell ≤ AddressWidth.w32.roomLimit)
    (buffers : StepBuffers w.ctx.prog A L.rows cells)
    (request : w.ctx.RequestCostWithin cells) (word : Usize.max = 2^32 - 1)
    (context : CtxRep look.ctx heap w.ctx) (valid : WfCtx look.ctx heap)
    (input : StepInput w.ctx) (delta : w.ctx.δ = δRust)
    (wf : WfHeap look.ctx.program.exprs.nodes.val heap) (small : CellsSmall heap)
    (start : HeapRanges heap) (depth : DepthRep look.ctx.program.exprs.nodes.val heap dt)
    (rep : PlaceRep look.ctx.program.exprs.nodes.val heap p π)
    (reps : ReadRepsRep look.ctx.program.exprs.nodes.val heap look.reps gs R)
    (records : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ))
    (dem : ∀ ρ ∈ gs, Demands w π ρ)
    (md : modeOf' mode = modeOf π.expr)
    (limit : look.limit.val = w.depthLimit)
    (objects : ∀ x ∈ givenOg w π, x ∈ Ob)
    (ne : ¬ π.IsElement) (searched : Searched π.expr) (direct : ConcreteVisit π.expr)
    (static : SearchStatic w π Cr Cost)
    (site : heap.cells.val.length + searchDr w π (modeOf π.expr) Cr Cost +
      unheld look.ctx.program.exprs.nodes.val heap Ob ≤ base) :
    let S := searchEnv look.ctx heap w R gs π Cr Cost Ob
    eval.query.astep.search heap dt look p mode noFixed (alloc.vec.Vec.new _)
      ⦃ r => SearchPost S (alloc.vec.Vec.new _) r ∧ SearchRun look p mode heap dt r ⦄ := by
  obtain ⟨_,_,env,_⟩ := QueryAStep.reached_hyp reach
  exact requestSearchAt F reach budget buffers request word context valid input delta
    wf small start depth rep reps records dem md limit objects ne searched direct static
    (searchRoom_at budget wf reps records (demands_finite env (reached_good reach)) dem site)

/-- Physical read slots pay for the initial memo. Only actual misses of the
selected given grow that memo and consume its retry allowance. -/
theorem requestGivenRun {look : Look} {heap : eval.heap.Heap} {p dt mode}
    {R : Place → ARec} {Ob : List RoomLedger.SObj}
    (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.given l fb⟩)
    (budget : base * bCell ≤ AddressWidth.w32.roomLimit)
    (buffers : StepBuffers w.ctx.prog A L.rows cells)
    (request : w.ctx.RequestCostWithin cells) (word : Usize.max = 2^32 - 1)
    (context : CtxRep look.ctx heap w.ctx) (valid : WfCtx look.ctx heap)
    (input : StepInput w.ctx) (delta : w.ctx.δ = δRust)
    (wf : WfHeap look.ctx.program.exprs.nodes.val heap) (small : CellsSmall heap)
    (start : HeapRanges heap) (depth : DepthRep look.ctx.program.exprs.nodes.val heap dt)
    (rep : PlaceRep look.ctx.program.exprs.nodes.val heap p ⟨Φ,.given l fb⟩)
    (reps : ReadRepsRep look.ctx.program.exprs.nodes.val heap look.reps gs R)
    (records : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ))
    (dem : ∀ ρ ∈ gs, Demands w ⟨Φ,.given l fb⟩ ρ)
    (slots : gs.length ≤ AddressWidth.w32.roomLimit)
    (md : modeOf' mode = modeOf (.given l fb))
    (limit : look.limit.val = w.depthLimit)
    (objects : ∀ x ∈ givenOg w ⟨Φ,.given l fb⟩, x ∈ Ob)
    (site : heap.cells.val.length + requestGivenStep w Φ l fb +
      unheld look.ctx.program.exprs.nodes.val heap Ob ≤ base) :
    let S := searchEnv look.ctx heap w R gs ⟨Φ,.given l fb⟩ (requestGivenReads w Φ l fb) 7 Ob
    eval.query.astep.search heap dt look p mode noFixed (alloc.vec.Vec.new _)
      ⦃ r => SearchPost S (alloc.vec.Vec.new _) r ∧ SearchRun look p mode heap dt r ∧
        GivenNext w ⟨Φ,.given l fb⟩ gs S.nodes r ⦄ := by
  intro S
  let π : Place := ⟨Φ,.given l fb⟩
  have good := reached_good reach
  have sites := fun ρ h => reached_good (reached_demand reach (dem ρ h))
  have ne : ¬ π.IsElement := by rintro ⟨_,h,_⟩; cases h
  have searched : Searched π.expr := trivial
  obtain ⟨_,_,_,world⟩ := QueryAStep.reached_hyp reach
  have total := searchTotal_searched F.hyp (qWorld_rowsFixed world) records sites good ne searched
  have static := requestGivenSearch F reach
  refine spec_mono (requestSearchAt F reach budget buffers request word context valid input delta
    wf small start depth rep reps records dem md limit objects ne searched trivial static
    (requestGivenRoomAt reach budget wf reps records dem slots site)) ?_
  rintro ⟨result,h,depths,more⟩ ⟨post,history⟩
  refine ⟨post,history,?_⟩
  cases result with
  | Ok => trivial
  | Err q =>
    obtain ⟨_,_,_,_,_,σ,ms,tl,hq,_,miss,append,repr,_⟩ := post
    have next : ∀ ρ ∈ σ :: ms, MayReadOwn w π ρ := by
      intro ρ mem
      have read := missed_errRead_searched F.hyp searched records total ((miss ρ).mp mem)
      exact readsAfter_own reach (read.readsAfter ne (by simp [π,Expr.bodyOp?]))
    exact ⟨σ,ms,hq,by rw [append]; exact repr,next,otherAsked_append gs next⟩

/-- The global run state supplies an actual finished slot for each input
record. Distinct slots are counted together with inherited records. -/
theorem requestGivenRunState {nodes P N U heapB wid T Da SD rs₀ gs₀ W₀ W heap ps reps Av K pid}
    (reach : Reached w A ⟨Φ,.given l fb⟩)
    (offset : otherAsked w ⟨Φ,.given l fb⟩ gs = otherAsked w ⟨Φ,.given l fb⟩ gs₀)
    (nd : gs.Nodup)
    (state : RunStateL nodes P A N U heapB w wid T Da K SD rs₀ gs₀ ⟨Φ,.given l fb⟩
      W₀ W heap ps reps gs Av none none)
    (mult : U.mult ⟨Φ,.given l fb⟩ = retryMult w ⟨Φ,.given l fb⟩)
    (card : retryMult w ⟨Φ,.given l fb⟩ + otherAsked w ⟨Φ,.given l fb⟩ gs₀ = K + 1)
    (places : ps.length ≤ pid) (slots : pid * bRecord ≤ AddressWidth.w32.roomLimit) :
    gs.length ≤ AddressWidth.w32.roomLimit ∧
    ∃ rs, WL nodes P A N U heapB w wid T rs W heap ps ∧
      QueryWorld.cnt ⟨Φ,.given l fb⟩ rs < retryMult w ⟨Φ,.given l fb⟩ := by
  obtain ⟨_,_,E,_⟩ := QueryAStep.reached_hyp reach
  obtain ⟨s,stops,size⟩ := retryCover E (reached_good reach)
  have bound := ownAsked_bound (gs := gs) (eg := []) (by simpa using nd)
    (by simp) (fun σ => (stops σ).mp)
  have split := asked_split w ⟨Φ,.given l fb⟩ gs
  obtain ⟨_,_,fin,rs,ledger,_,budget,_⟩ := state
  refine ⟨?_,rs,ledger,?_⟩
  · have counted : gs.length ≤ ps.length :=
      List.Nodup.length_le_of_subset nd (fun ρ h => finRec_mem (fin ρ h).choose_spec)
    exact (counted.trans places).trans ((Nat.le_mul_of_pos_right _ (show 0 < bRecord by decide)).trans slots)
  · unfold QueryWorld.cnt
    rw [mult] at budget
    omega


open RoomLedger in
/-- Open one attempt against the selected site's share. The other active
sites, earlier memo entries and outstanding objects retain their charges. -/
theorem launchRoom {nodes P N U heapB wid T rs W heap ps charge}
    {Ob : List SObj}
    (ledger : WL nodes P A N U heapB w wid T rs W heap ps)
    (wf : WfHeap nodes heap)
    (active : π ∈ U.activeRuns T) (remaining : QueryWorld.cnt π rs < U.mult π)
    (bill : charge ≤ U.dr π)
    (nd : Ob.Nodup) (objects : ∀ o ∈ Ob, o ∈ U.obj ∨ o ∈ U.paidObjs T)
    (budget : heapB.cells.val.length +
      (∑ q ∈ U.activeRuns T, U.mult q * U.dr q) +
      (U.memoAt T).card * Bren P A N + U.obj.card + (U.paidObjs T).card ≤ base) :
    heap.cells.val.length + charge + unheld nodes heap Ob ≤ base := by
  obtain ⟨G,world⟩ := wl_open ledger active remaining
  have hl : LedgerInv nodes P A N U heapB W heap ps T (rs ++ [(π, 0)]) G := world.ledger
  have bumped := ledger_bump hl (heapExtends_refl heap) (Nat.le_add_right _ charge)
    ((Nat.zero_add charge).le.trans bill)
  have spent := runs_le (Dr := U.dr) bumped.runs bumped.runCount (fun _ _ => le_rfl)
  have used := hl.cells
  have memo := Nat.mul_le_mul_right (Bren P A N) (ledger_memo_card hl wf)
  have held := objs_req_unheld_le (nodes := nodes) (heap := heap) hl.objNodup hl.obj hl.objHeld
    hl.reqSub nd objects
  simp only [runCells, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil] at used spent
  omega


open RoomQ RoomLedger

/-- The measured heap, direct step buffers and physical slots use the same request. -/
theorem requestGivenAdmission {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {rows : Usize} {initial cost : U64} {room : U128}
    (inputs : BudgetInputs rp ra w.ctx.prog A) (rowsEq : rows.val = L.rows)
    (rowsFit : rows.val < nameLimit)
    (call : plan.query_room_for rp ra rows initial cost true = ok room)
    (admit : room.val ≤ AddressWidth.w32.roomLimit) :
    StepBuffers w.ctx.prog A L.rows cost.val ∧
    ∃ sh sup rho folds reg bound kept measured,
      RequestWalk rp ra sh rows sup folds reg rho ∧
      RequestCharges w.ctx.prog A L.rows cost.val folds reg ∧
      RequestRegions w.ctx.prog A L.rows cost.val reg ∧
      plan.room.total_and_explanation rp ra (alloc.vec.Vec.deref sh.occs) bound initial cost kept =
        ok measured ∧
      isolatedPid w.ctx.prog A L.rows cost.val folds * bRecord ≤ AddressWidth.w32.roomLimit ∧
      (measured.val + 2 * (w.ctx.prog.bound A L.rows * w.ctx.prog.bound A L.rows) +
        (walkHeap w.ctx.prog A L.rows folds reg + Hsup w.ctx.prog cost.val +
          Hureq w.ctx.prog A L.rows (cost.val / 24))) * bCell ≤ AddressWidth.w32.roomLimit := by
  obtain ⟨sh,sup,rho,folds,reg,bound,kept,measured,hsh,_,hsup,walk,hrho,_,_,_,_,measure,_,_,_,slots,cap⟩ :=
    admittedIsolatedPlaces (c := w.ctx) inputs rowsEq rowsFit call admit
  have buffers := StepBuffers.isolated (c := w.ctx) inputs rowsEq rowsFit call admit
  rw [← rowsEq] at hsup hrho cap slots buffers ⊢
  obtain ⟨fields,regions⟩ := walk.fieldsRegions inputs hsh rowsFit hsup
  exact ⟨buffers,sh,sup,rho,folds,reg,bound,kept,measured,walk,
    fields.exactCharges slots cap,regions hrho,measure,slots,cap⟩

/-- The world loop's running branch with no result and no pending dependency.
The ledger reserves this family once for the full retry history. -/
theorem requestGivenLaunch {look : Look} {heap : eval.heap.Heap} {p dt mode}
    {U heapB wid T Da SD rs₀ gs₀ W₀ W ps Av K pid}
    {M : Memo}
    (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.given l fb⟩)
    (budget : base * bCell ≤ AddressWidth.w32.roomLimit)
    (buffers : StepBuffers w.ctx.prog A L.rows cells)
    (request : w.ctx.RequestCostWithin cells) (word : Usize.max = 2^32 - 1)
    (context : CtxRep look.ctx heap w.ctx) (valid : WfCtx look.ctx heap)
    (input : StepInput w.ctx) (delta : w.ctx.δ = δRust)
    (wf : WfHeap look.ctx.program.exprs.nodes.val heap) (small : CellsSmall heap)
    (start : HeapRanges heap) (depth : DepthRep look.ctx.program.exprs.nodes.val heap dt)
    (rep : PlaceRep look.ctx.program.exprs.nodes.val heap p ⟨Φ,.given l fb⟩)
    (md : modeOf' mode = modeOf (.given l fb)) (limit : look.limit.val = w.depthLimit)
    (dem : ∀ ρ ∈ gs, Demands w ⟨Φ,.given l fb⟩ ρ)
    (offset : otherAsked w ⟨Φ,.given l fb⟩ gs = otherAsked w ⟨Φ,.given l fb⟩ gs₀)
    (state : RunStateL look.ctx.program.exprs.nodes.val w.ctx.prog A L.rows U heapB w wid T Da K SD
      rs₀ gs₀ ⟨Φ,.given l fb⟩ W₀ W heap ps look.reps gs Av none none)
    (mult : U.mult ⟨Φ,.given l fb⟩ = retryMult w ⟨Φ,.given l fb⟩)
    (card : retryMult w ⟨Φ,.given l fb⟩ + otherAsked w ⟨Φ,.given l fb⟩ gs₀ = K + 1)
    (places : ps.length ≤ pid) (slots : pid * bRecord ≤ AddressWidth.w32.roomLimit)
    (active : (⟨Φ,.given l fb⟩ : Place) ∈ U.activeRuns T)
    (objects : ∀ x ∈ givenOg w ⟨Φ,.given l fb⟩, x ∈ U.obj)
    (rate : U.dr ⟨Φ,.given l fb⟩ = isolatedDr w M ⟨Φ,.given l fb⟩)
    (aggregate : heapB.cells.val.length +
      (∑ q ∈ U.activeRuns T, U.mult q * U.dr q) +
      (U.memoAt T).card * Bren w.ctx.prog A L.rows + U.obj.card + (U.paidObjs T).card ≤ base) :
    let S := searchEnv look.ctx heap w (recOf look.ctx.program.exprs.nodes.val W heap ps) gs
      ⟨Φ,.given l fb⟩ (requestGivenReads w Φ l fb) 7 (univObjs U T)
    eval.query.astep.search heap dt look p mode noFixed (alloc.vec.Vec.new _)
      ⦃ r => SearchPost S (alloc.vec.Vec.new _) r ∧ SearchRun look p mode heap dt r ∧
        GivenNext w ⟨Φ,.given l fb⟩ gs S.nodes r ⦄ := by
  have reps := state.2.1
  have finished := state.2.2.1
  obtain ⟨reads,rs,ledger,left⟩ :=
    requestGivenRunState reach offset reps.1.2.1 state mult card places slots
  have bill : requestGivenStep w Φ l fb ≤ U.dr ⟨Φ,.given l fb⟩ := by
    rw [rate]
    exact Nat.le_add_right _ _
  have site := launchRoom ledger wf active (mult.symm ▸ left) bill (univObjs_nodup U T)
    (fun x hx => (mem_univObjs.mp hx).imp_right (Finset.mem_union_left _)) aggregate
  refine requestGivenRun F reach budget buffers request word context valid input delta
    wf small start depth rep reps ?_ dem reads md limit
    (fun x hx => mem_univObjs.mpr (Or.inl (objects x hx))) site
  intro ρ hρ
  obtain ⟨i,hi,hf⟩ := finRec_fin (finished ρ hρ).choose_spec
  exact (finRec_of ledger.choose_spec.rep hi hf).2

end Lemma.Link.QueryTop
