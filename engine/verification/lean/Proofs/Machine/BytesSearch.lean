module
public import Proofs.Machine.BytesSearchState
public import Proofs.Query.QueryAStepOther
public import Proofs.Query.QueryAStepPair
public import Proofs.Query.QueryAStepUnit
public import Proofs.Query.QueryAStepEw
public import Proofs.Machine.Top
public import Proofs.Query.RoomLedgerAStep

/-! Storage of a search, including nonuniform charges and backtracking.
The cumulative charge bounds heaps. The real tree, rather than its exponential
completion, bounds the pool, including all the siblings still to be visited. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Lemma.Link Lemma.Ir Lemma.Ir.Room Lemma.Ir.AbsStep
open Lemma.Link.QuerySearch Lemma.Link.RoomLedger Lemma.Link.QueryWorld Lemma.Link.QueryAStep

namespace Lemma.Machine

variable {P : Program} {A : Annotations} {N : Nat} {L : LoopEnv} {paid : Nat → Nat}

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Demand

/-- The different charges used by the callers of searchEnv. The map root
is a lookup. The pair pays for materialization at its last visit. -/
def SearchBill (w : World) (π : Place) (Cr Cost d : Nat) (loop : LoopEnv)
    (pay : Nat → Nat) : Prop :=
  (pay = uniformCharge loop ∧ searchDr w π (modeOf π.expr) Cr Cost ≤ d) ∨
  (pay = uniformCharge loop ∧ modeOf π.expr = .pass ∧ endDr w π Cr Cost ≤ d) ∨
  (pay = afterRootCharge loop ∧ asT w π (modeOf π.expr) ≤ 2 ∧ mapDr w π Cr Cost ≤ d) ∨
  (pay = unaryPaid loop.T (Cost - 16) ∧ pairDr w π Cr Cost ≤ d)

theorem searchBill_bound {w π Cr Cost d} (bill : SearchBill w π Cr Cost d L paid)
    (cost : L.Cost = Cost) (tree : L.T ≤ asT w π (modeOf π.expr)) :
    SearchSchedule L paid ∧ paid L.T ≤ d := by
  have n := Nat.mul_le_mul_right (Cost + 5) tree
  rcases bill with ⟨rfl,h⟩ | ⟨rfl,mode,h⟩ | ⟨rfl,two,h⟩ | ⟨rfl,h⟩
  · refine ⟨Or.inl rfl,?_⟩
    unfold searchDr at h
    rw [uniformCharge,cost]
    omega
  · refine ⟨Or.inl rfl,?_⟩
    rw [mode] at n
    unfold endDr at h
    rw [uniformCharge,cost]
    omega
  · refine ⟨Or.inr (Or.inl rfl),?_⟩
    have := Nat.mul_le_mul_right Cost (show L.T - 1 ≤ 1 by omega)
    unfold mapDr at h
    rw [afterRootCharge,cost]
    omega
  · refine ⟨Or.inr (Or.inr ⟨_,rfl⟩),?_⟩
    simp only [pairDr,unaryPaid,le_refl,↓reduceIte] at h ⊢
    omega

open Lemma.Link.QueryLists Lemma.Link.HeapSpec

/-- Production environments and their costs. In the elementwise case the
scan has already extended the heap when search starts. -/
inductive Billed (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (w : World)
    (R : Place → ARec) (gs : List Place) (U : Univ) (T : List Key) :
    Place → LoopEnv → (Nat → Nat) → Prop where
  | rule {π Cr Cost Ob pay} (objects : Ob = univObjs U T ∨ Ob = [])
      (bill : SearchBill w π Cr Cost (U.dr π) (searchEnv ctx heap w R gs π Cr Cost Ob) pay) :
      Billed ctx heap w R gs U T π (searchEnv ctx heap w R gs π Cr Cost Ob) pay
  | unit {π Cr Cost Ob} (mode : modeOf π.expr = .pass)
      (objs : List.length Ob ≤ (shapeCost π + 7) * passLeafMax w π)
      (charge : unitDr w π Cr Cost ≤ U.dr π) :
      Billed ctx heap w R gs U T π (searchEnv ctx heap w R gs π Cr 0 Ob)
        (uniformCharge (searchEnv ctx heap w R gs π Cr 0 Ob))
  | fold {π parts Cr Cost} (fo : foldOperands w.ctx π = some parts)
      (gate : FoldGate R π parts) (charge : foldDr w π Cr Cost ≤ U.dr π) :
      Billed ctx heap w R gs U T π (foldEnv ctx heap w R gs π parts Cost)
        (uniformCharge (foldEnv ctx heap w R gs π parts Cost))
  | lookup {Φ t ks} (gate : LookGate w gs R Φ t ks)
      (charge : lookupBill ks ≤ U.dr ⟨Φ,.lookup t ks⟩) :
      Billed ctx heap w R gs U T ⟨Φ,.lookup t ks⟩ (lookupEnv ctx heap w R gs Φ t ks)
        (ewPaid (lookupEnv ctx heap w R gs Φ t ks).T ks.length)
  | elements {Φ x l e v ts ρ vI scan Cr Cost} (hx : EwX x l e)
      (pin : ∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
      (run : EwRuns gs R (elementPlaces x Φ ts e)) (ext : HeapExtends heap scan)
      (len : scan.cells.val.length ≤ heap.cells.val.length + 3 * ts.length)
      (charge : dxOf w Cr Cost (ewDb w) ⟨Φ,x⟩ ≤ U.dr ⟨Φ,x⟩) :
      Billed ctx heap w R gs U T ⟨Φ,x⟩ (ewEnv ctx scan w R gs Φ x l ρ vI v ts.length)
        (ewPaid (ewEnv ctx scan w R gs Φ x l ρ vI v ts.length).T ts.length)

def NodeMemo (w : World) (loop : LoopEnv) : Prop :=
  ∀ fs, Reach loop.K fs → ((nodeEntries loop.fixedL fs).map (·.place)).Nodup →
    MemoOk w.ctx (nodeEntries loop.fixedL fs)

theorem noFixedMemo {w : World} {R : Place → ARec} {gs : List Place}
    (exactR : ∀ r ∈ gs, ARec.Rep w r (R r)) (hc : L.c = w.ctx) (hr : L.R = R)
    (hp : L.ps = gs) (fixed : L.fixedL = []) : NodeMemo w L := by
  intro fs reach nd
  unfold LoopEnv.K at reach
  rw [hc,hr,hp,fixed] at reach
  rw [fixed] at nd ⊢
  obtain ⟨wit,dom⟩ := node_wit reach
  exact TS.memoOk_witnesses nd wit dom exactR

theorem Billed.bounds {ctx heap w R gs U T π LL depths limit rr}
    (b : Billed ctx heap w R gs U T π L paid) (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (fin : {ρ | Demands w π ρ}.Finite) (dem : ∀ ρ ∈ gs, Demands w π ρ) (good : GoodP w A π) :
    L.nodes = ctx.program.exprs.nodes.val ∧ L.ps = gs ∧ HeapExtends heap L.heap0 ∧
    L.fixedR.length ≤ 1 ∧ L.fixedL.length ≤ 1 ∧ DoneDom L ∧ NodeMemo w L ∧ WitBound L ∧
    SearchSchedule L paid ∧ L.heap0.cells.val.length + paid L.T + unheld L.nodes L.heap0 L.Ob ≤
      heap.cells.val.length + U.dr π + unheld ctx.program.exprs.nodes.val heap (univObjs U T) := by
  cases b with
  | @rule π Cr Cost Ob pay objects bill =>
    obtain ⟨schedule,charge⟩ := searchBill_bound bill rfl
      (searchEnv_T_le_asT Cr Cost E.hw E.hrr E.hA fin dem)
    refine ⟨rfl,rfl,heapExtends_refl _,Nat.zero_le _,Nat.zero_le _,doneDom_stepRes rfl,
      noFixedMemo E.hA rfl rfl rfl rfl,wit_of_ps witB_le,schedule,Nat.add_le_add
        (Nat.add_le_add_left charge _) ?_⟩
    change unheld ctx.program.exprs.nodes.val heap Ob ≤ _
    rcases objects with rfl | rfl
    · exact le_rfl
    · rw [unheld_nil]; exact Nat.zero_le _
  | @unit π Cr Cost Ob mode objs charge =>
    let loop := searchEnv ctx heap w R gs π Cr 0 Ob
    have visits : loop.T ≤ asT w π .pass := mode ▸ searchEnv_T_le_asT Cr 0 E.hw E.hrr E.hA fin dem
    refine ⟨rfl,rfl,heapExtends_refl _,Nat.zero_le _,Nat.zero_le _,doneDom_stepRes rfl,
      noFixedMemo E.hA rfl rfl rfl rfl,wit_of_ps witB_le,Or.inl rfl,?_⟩
    have := unheld_le_length ctx.program.exprs.nodes.val heap Ob
    unfold unitDr searchDr at charge
    change heap.cells.val.length + loop.T * 5 + unheld ctx.program.exprs.nodes.val heap Ob ≤ _
    omega
  | @fold π parts Cr Cost fo gate charge =>
    refine ⟨rfl,rfl,heapExtends_refl _,Nat.zero_le _,Nat.zero_le _,doneDom_stepRes rfl,
      noFixedMemo E.hA rfl rfl rfl rfl,wit_of_ps witB_le,Or.inl rfl,?_⟩
    have := Nat.mul_le_mul_right (Cost+5) (fold_nodes_le (Cost := Cost) E fin dem fo gate)
    unfold foldDr at charge
    change heap.cells.val.length + (foldEnv ctx heap w R gs π parts Cost).T * (Cost+5) +
      unheld ctx.program.exprs.nodes.val heap [] ≤ _
    rw [unheld_nil]
    omega
  | @lookup Φ t ks gate charge =>
    let loop := lookupEnv ctx heap w R gs Φ t ks
    have total : SearchTotal loop.c ⟨Φ,.lookup t ks⟩ loop.K loop.fixedL := by
      rw [loopKF_eq (L := loop) rfl]
      exact searchTotal_witnesses E.H (qWorld_rowsFixed E.hW) E.hA E.hg good lookup_notElement
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨t,ks,rfl⟩)))) (fun h => by cases h)
        (fun _ _ h => by cases h)
    have wit : WitBound loop := lookup_witBound E.hW E.hA E.hg (fun ρ hρ => by
      obtain ⟨r,-,rep⟩ := QueryLists.forall₂_mem_right E.hrr.2 hρ
      exact repRep_parts_nodup E.hw rep) total gate
    refine ⟨rfl,rfl,heapExtends_refl _,Nat.zero_le _,Nat.zero_le _,doneDom_stepRes rfl,
      noFixedMemo E.hA rfl rfl rfl rfl,wit,Or.inr (Or.inr ⟨_,rfl⟩),?_⟩
    have tree : loop.TB = gs.length + 1 := lookupEnv_TB ..
    have := LoopEnv.T_le_TB wit
    have len := lookup_given E.hA E.hrr.1.2.1 dem gate
    change heap.cells.val.length + ewPaid loop.T ks.length loop.T +
      unheld ctx.program.exprs.nodes.val heap [] ≤ _
    simp only [unheld_nil,ewPaid,unaryPaid,lookupBill,le_refl,↓reduceIte] at charge ⊢
    omega
  | @elements Φ x l e v ts ρ vI scan Cr Cost hx pin hv run ext len charge =>
    let loop := ewEnv ctx scan w R gs Φ x l ρ vI v ts.length
    have total := searchTotal_ew E.H (m := .values) (by decide) hx ((pin _).mpr rfl) hv E.hA E.hg good
    have tree : loop.T ≤ ts.length + 1 := ew_nodes E hx hv total run
    have wit : WitBound loop := fun _ _ _ hr k => ew_unary E hx hv total run hr k
    refine ⟨rfl,rfl,ext,le_rfl,le_rfl,doneDom_stepRes rfl,
      fun _ hr nd => ew_memo (x := x) pin E.hA hr nd,wit,Or.inr (Or.inr ⟨_,rfl⟩),?_⟩
    have := le_pinLen pin hv
    rw [ew_dx hx] at charge
    change scan.cells.val.length + ewPaid loop.T ts.length loop.T +
      unheld ctx.program.exprs.nodes.val scan [] ≤ _
    simp only [unheld_nil,ewPaid,unaryPaid,le_refl,↓reduceIte]
    omega

/-- The state at the opening of a run in World.astep_loop1, on either world.
The only charge compared with dr is the one the rule already uses. -/
def SearchCalls (P : Program) (A : Annotations) (N : Nat) (w : World) : Prop :=
  ∀ {LL ctx heap depths limit rr gs R U base Dr wid T rs π W ps loop pay},
    AStepEnv w A LL ctx heap depths limit rr gs R →
    WL ctx.program.exprs.nodes.val P A N U base w wid T (rs ++ [(π, 0)]) W heap ps →
    UnivFits P A N U Dr base →
    (∀ ρ ∈ gs, ∃ a, FinRec ctx.program.exprs.nodes.val W heap ps ρ a) →
    {ρ | Demands w π ρ}.Finite → (∀ ρ ∈ gs, Demands w π ρ) → GoodP w A π →
    Billed ctx heap w R gs U T π loop pay →
    ReadBuffers rr ∧ ∀ st, LoopInvAt loop pay st → SearchBuffers loop st ∧
      (st.2.2.2.2.2.2.2 = true → StepStatesFit ctx st.1 w.ctx ∧
        ∃ es, StepEnv ctx st.1 w.ctx LL st.2.2.1 es)

theorem searchCalls (plan : P.queryRoom A N ≤ roomCap) (w : World) : SearchCalls P A N w := by
  intro LL ctx heap depths limit rr gs R U base Dr wid T rs π W ps loop pay E run fits
    finRec fin dem good bill
  obtain ⟨nodes,places,extended,fr,fl,dom,valid,wit,schedule,charge⟩ := bill.bounds E fin dem good
  have funds := wl_room_cellsG run E.hw fits (show 0 + U.dr π ≤ U.dr π by omega)
    (univObjs_nodup U T) fun _ => mem_univObjs.mp
  have length := (RoomLedger.length_le_card run.choose_spec.ledger.psNodup (wl_places run)).trans fits.places
  have count := (E.hrr.1.2.1.length_le_of_subset
    (show gs ⊆ ps from fun {ρ} h => finRec_mem (finRec ρ h).choose_spec)).trans length
  refine ⟨readBuffers E.hrr plan count (by omega),?_⟩
  rintro ⟨h,dt,memo,choices,g,missing,seen,running⟩ inv
  have buffers := searchBuffers plan _ inv schedule wit dom fr fl
    (by rw [places]; exact count) (charge.trans funds)
  refine ⟨buffers,?_⟩
  intro live
  obtain ⟨ext,wf,small,-,current,-⟩ := inv
  obtain ⟨frames,fs,rep,-⟩ := current live
  obtain ⟨-,-,me,nd,-⟩ := live_facts wit rep
  have grew := heapExtends_trans extended ext
  have margin : HeapRoom h := by
    have size : h.cells.val.length ≤ 2 ^ 56 := cells_le_of_bytes buffers.heap.heap
    unfold HeapRoom
    rw [usizeMax_of E.hR]
    omega
  have env : StepEnv ctx h w.ctx LL memo (nodeEntries loop.fixedL fs) :=
    ⟨ctxRep_mono grew E.hWf E.hC,wfCtx_mono grew (nodes ▸ wf) E.hWf,.of_representable E.hR,E.hδ,
      E.hann ▸ E.H.setup,nodes ▸ me,valid fs rep.2.2.2.1 nd,Or.inl margin,small⟩
  exact ⟨stepStatesBytes ctx h w.ctx LL memo _ env buffers.heap.heap,_,env⟩

end Lemma.Machine
