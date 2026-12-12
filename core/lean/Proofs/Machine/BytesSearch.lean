module
public import Proofs.Machine.BytesWorld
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

def SeenRoom (v : alloc.vec.Vec eval.outcome.Place) (t : eval.table.KeyTable) : Prop :=
  VecFits v.val.length placeBytes ∧ IndexRoom t

theorem seenRoom {nodes heap v t ps} (h : QuerySearch.SeenRep nodes heap v.val t ps)
    (len : ps.length ≤ 2 ^ 56) : SeenRoom v t := by
  refine ⟨?_, indexRoom_of_count ((seenRep_entries h).trans len)⟩
  rw [h.1.length_eq]
  unfold VecFits placeBytes isizeMax
  omega

/-- The full copies of the given records have 224 bytes each. A witness
vector contains at most the three sets of ids and three extra outcomes. -/
def ReadBuffers (rr : eval.query.astep.ReadReps) : Prop :=
  SeenRoom rr.places rr.index ∧ VecFits rr.reps.val.length 224 ∧
  ∀ r ∈ rr.reps.val, RepRoom r ∧ VecFits (3 + repLen r) outcomeBytes

theorem readBuffers {nodes heap rr gs R} (rep : ReadRepsRep nodes heap rr gs R)
    {P : Program} {A : Annotations} {N : Nat} (plan : P.queryRoom A N ≤ roomCap)
    (places : gs.length ≤ Pid P A N) (cells : heap.cells.val.length ≤ Hcells P A N) :
    ReadBuffers rr := by
  obtain ⟨hc,-,hp,-⟩ := RoomCount.queryRoom_terms P A N
  have bytes := recordVecFits ((Nat.mul_le_mul_right _ places).trans (hp.trans plan))
  simp only [bCell,bRecord,roomCap] at hc hp plan
  refine ⟨seenRoom rep.1 (by omega),VecFits.mono bytes rep.2.length_eq.le (by decide),?_⟩
  intro r mem
  obtain ⟨ρ,-,hr⟩ := QuerySearch.forall₂_mem_left rep.2 mem
  have := repLen_le hr
  refine ⟨repRoom_of_rep hr (by omega),?_⟩
  unfold VecFits outcomeBytes isizeMax
  omega

theorem pool_le_tree {L : LoopEnv} {fs : List LFrame}
    (reach : Reach L.K fs) (len : fs.length ≤ L.D) :
    (fs.map (·.ws.length)).sum ≤ L.T := by
  rcases List.eq_nil_or_concat fs with empty | ⟨pre,f,last⟩
  · simp [empty]
  rw [List.concat_eq_append] at last
  subst fs
  obtain ⟨hr,branch,-⟩ := reachFrom_snoc_inv reach
  simp only [List.length_append,List.length_singleton] at len
  have := path_ws_le_tsize hr (h := L.D) (by omega) branch
  simp only [LoopEnv.T,List.map_append,List.map_cons,List.map_nil,List.sum_append,
    List.sum_cons,List.sum_nil]
  exact (Nat.le_succ _).trans this

structure ChoiceBuffers (c : eval.query.astep.Choices) : Prop where
  places : VecFits c.places.val.length placeBytes
  starts : VecFits c.starts.val.length idBytes
  ends : VecFits c.ends.val.length idBytes
  taken : VecFits c.taken.val.length idBytes
  pool : VecFits c.pool.val.length outcomeBytes

/-- The two marks survive pops. The accumulator, the memo and the heap
are bounded even at the last, non-searching iteration. -/
structure SearchBuffers (L : LoopEnv) (st : LState) : Prop where
  heap : PrefixBytes st.1
  entries : VecFits st.2.2.1.entries.val.length entryBytes
  slots : VecFits st.2.2.1.slots.val.length slotBytes
  entryMark : VecFits (L.fixedR.length + L.D) entryBytes
  slotMark : VecFits (max 16 (4 * (L.fixedR.length + L.D))) slotBytes
  frameMark : VecFits L.D placeBytes
  poolMark : VecFits L.T outcomeBytes
  choices : st.2.2.2.2.2.2.2 = true → ChoiceBuffers st.2.2.2.1
  gathered : RepRoom st.2.2.2.2.1.rep
  reads : SeenRoom st.2.2.2.2.1.reads st.2.2.2.2.1.seen
  missing : SeenRoom st.2.2.2.2.2.1 st.2.2.2.2.2.2.1

theorem searchAccBytes {L : LoopEnv} {heap n V g missing seen}
    (h : AccAt L.nodes heap L.K L.lim L.Cr n V g missing seen)
    (reach : ∀ fs, V fs → Reach L.K fs) (dom : DoneDom L)
    (fixed : L.fixedL.length + L.D ≤ 2 ^ 56)
    (cells : heap.cells.val.length ≤ 2 ^ 56) (visits : n ≤ 2 ^ 56) :
    RepRoom g.rep ∧ SeenRoom g.reads g.seen ∧ SeenRoom missing seen := by
  obtain ⟨a,rs,any,ms,hg,-,read,-,hm,-,-,-,count⟩ := h
  have sub : rs ⊆ L.fixedL.map (·.place) ++ L.ps := by
    intro ρ mem
    obtain ⟨fs,qs,o,hv,hk,-,hq⟩ := (read ρ).mp mem
    exact dom fs qs o (reach fs hv) hk ρ hq
  have len := hg.2.1.2.1.length_le_of_subset sub
  simp only [List.length_append,List.length_map] at len
  exact ⟨repRoom_of_rep hg.1 cells,seenRoom hg.2.1 (len.trans fixed),seenRoom hm (count.trans visits)⟩

/-- Uniform, deferred root and unary charges all pay for every visit.
The caller can use the tighter cumulative cost even if the temporary
uniform limit in LoopHyp would be too large for a physical allocation. -/
def SearchSchedule (L : LoopEnv) (paid : Nat → Nat) : Prop :=
  paid = uniformCharge L ∨ paid = afterRootCharge L ∨ ∃ extra, paid = unaryPaid L.T extra

theorem SearchSchedule.bounds {L : LoopEnv} {paid : Nat → Nat} (schedule : SearchSchedule L paid) :
    Monotone paid ∧ L.T ≤ paid L.T := by
  rcases schedule with rfl | rfl | ⟨k,rfl⟩
  · exact ⟨fun _ _ h => Nat.mul_le_mul_right _ h, Nat.le_mul_of_pos_right _ (by omega)⟩
  · unfold afterRootCharge
    exact ⟨fun i j h => Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ h),by omega⟩
  · unfold unaryPaid
    exact ⟨fun i j h => by dsimp only; split_ifs <;> omega,by omega⟩

variable {P : Program} {A : Annotations} {N : Nat} {L : LoopEnv} {paid : Nat → Nat}

theorem searchBuffers (plan : P.queryRoom A N ≤ roomCap)
    (state : LState) (inv : LoopInvAt L paid state) (schedule : SearchSchedule L paid)
    (wit : WitBound L) (dom : DoneDom L)
    (fixed : L.fixedR.length ≤ 1) (fixed' : L.fixedL.length ≤ 1)
    (places : L.ps.length ≤ Pid P A N)
    (budget : L.heap0.cells.val.length + paid L.T + unheld L.nodes L.heap0 L.Ob ≤ Hcells P A N) :
    SearchBuffers L state := by
  obtain ⟨heap,depths,memo,choices,g,missing,seen,searching⟩ := state
  obtain ⟨-,wf,small,-,live,final,mark⟩ := inv
  obtain ⟨mono,visits⟩ := schedule.bounds
  have limit (i : Nat) (hi : i ≤ L.T) (grow : Grow L.nodes L.Ob (paid i) L.heap0 heap) :
      heap.cells.val.length ≤ Hcells P A N :=
    (grow_len_unheld (grow_mono_c grow (mono hi))).trans budget
  have size : heap.cells.val.length ≤ Hcells P A N := by
    cases searching with
    | false => exact limit _ le_rfl (final rfl).2
    | true =>
      obtain ⟨fs,gs,h,-,grow⟩ := live rfl
      exact limit _ (live_facts wit h).2.2.2.2.1.2.1.le grow
  have bytes := prefixBytes wf small (VecFits.mono (ledgerIndexFits plan) size le_rfl)
  obtain ⟨hc,-,hp,-⟩ := RoomCount.queryRoom_terms P A N
  have hd : L.D = L.ps.length := rfl
  simp only [bCell,bRecord,roomCap] at hc hp plan
  have count : L.fixedR.length + L.D ≤ 2 ^ 56 := by omega
  have count' : L.fixedL.length + L.D ≤ 2 ^ 56 := by omega
  have tree : L.T ≤ 2 ^ 56 := by omega
  have acc : RepRoom g.rep ∧ SeenRoom g.reads g.seen ∧ SeenRoom missing seen := by
    cases searching with
    | false =>
      exact searchAccBytes (L := L) (final rfl).1 (fun _ h => h.1) dom count'
        (cells_le_of_bytes bytes.heap) tree
    | true =>
      obtain ⟨fs,gs,h,acc,-⟩ := live rfl
      exact searchAccBytes (L := L) acc (fun _ h => h.1) dom count' (cells_le_of_bytes bytes.heap)
        ((live_facts wit h).2.2.2.2.1.2.1.le.trans tree)
  obtain ⟨high,entries,slots⟩ := mark.bytes count
  have frames : VecFits L.D placeBytes := VecFits.mono high (by omega) (by decide)
  have pool : VecFits L.T outcomeBytes := by unfold VecFits outcomeBytes isizeMax; omega
  refine ⟨bytes,entries,slots,high,Lemma.Bytes.vecFits_slots le_rfl count,frames,pool,?_,
    acc.1,acc.2.1,acc.2.2⟩
  intro running
  obtain ⟨fs,gs,h,-,-⟩ := live running
  have len := (live_facts wit h).1.1
  obtain ⟨⟨pl,cf,s,e,t,-⟩,-,fr,reach,-⟩ := h
  refine ⟨VecFits.mono frames (by rw [pl,List.length_map]; exact len) le_rfl,
    VecFits.mono frames (s.le.trans len) (by decide),VecFits.mono frames (e.le.trans len) (by decide),
    VecFits.mono frames (t.le.trans len) (by decide),VecFits.mono pool ?_ le_rfl⟩
  rw [cf,flatten_len_eq fr]
  exact pool_le_tree reach (fr.length_eq.symm.le.trans len)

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
      (objs : List.length Ob ≤ (shapeCost π + 4) * passLeafMax w π)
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
    ⟨ctxRep_mono grew E.hWf E.hC,wfCtx_mono grew (nodes ▸ wf) E.hWf,E.hR,E.hδ,
      E.hann ▸ E.H.setup,nodes ▸ me,valid fs rep.2.2.2.1 nd,margin,small⟩
  exact ⟨stepStatesBytes ctx h w.ctx LL memo _ env buffers.heap.heap,_,env⟩

end Lemma.Machine
