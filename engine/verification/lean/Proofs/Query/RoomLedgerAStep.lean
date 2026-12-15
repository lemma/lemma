module
public import Proofs.Query.ComputeReads
public import Proofs.Query.RoomLedgerTail
public import Proofs.Query.RoomLedgerGhost
public import Proofs.Query.RustWorldRulesComputeSpec
public import Proofs.Query.RoomLedgerStepOwn

/-! The room of `compute`, route B, layer 4 (rd-run-14): **`World::astep` and `compute_loop` in
the ledger** (`astep_L`, `compute_loop_L`).

`astep` gives the sets of the places earlier runs asked for (loop 0, `rep`: no cell of a run, the
renamer's cells are counted by its memo), then runs `abstract_step` until it gives a result or
needs a place not finished (loop 1). Each run of `abstract_step` opens a run of the ledger at `π`
(`wl_open`, `ledger_open`) and is charged its growth `Da π` plus the objects of the universe it
newly holds (`AbstractStepSpecG` against `univObjs`, `Grow`, `wl_bumpG`); the places it needed are recalled (`rep_LF`, the runs kept). The runs `astep` opens
are at most one more than the places `π` demands that are not asked for yet (each run that ends
`Err` asks for at least one more, distinct), so the ledger needs room for that many runs at `π`
(`RunsLeft`: the run count of the ledger plus that number within `U.mult π`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Ir in
structure AskedStep (P : Program) (A : Annotations) (N : Nat)
    (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key) (id : Nat)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (V : eval.query.world.World) (hv : eval.heap.Heap) (out : List Place) : Prop
    extends AStpF nodes w wid T id W heap ps V hv out where
  reads : RecallChain P A N (indices W) (indices V)

section Reads
open Lemma.Link Lemma.Ir
variable {P : Program} {A : Annotations} {N : Nat} {nodes : List ir.program.Node}
  {w : World} {wid : Bool} {T : List Key} {id : Nat} {W V X : eval.query.world.World}
  {h hv hx : eval.heap.Heap} {ps mid out : List Place}

theorem AskedStep.refl (hw : WfHeap nodes h) (rep : WorldRep nodes h W w wid ps T) :
    AskedStep P A N nodes w wid T id W h ps W h ps := ⟨.refl hw rep,.refl⟩

theorem AskedStep.of_stpF (step : ReadStep P A N nodes w wid T W h ps V hv out) :
    AskedStep P A N nodes w wid T id W h ps V hv out := ⟨.of_stpF step.toStpF,step.reads⟩

theorem AskedStep.trans (a : AskedStep P A N nodes w wid T id W h ps V hv mid)
    (b : AskedStep P A N nodes w wid T id V hv mid X hx out) :
    AskedStep P A N nodes w wid T id W h ps X hx out :=
  ⟨a.toAStpF.trans b.toAStpF,a.reads.trans b.reads⟩

end Reads

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool}

/-! ## The growth of a run relative to objects (rd-run-26, `AbstractStepSpecG`) -/

theorem held_eq_card {nodes : List ir.program.Node} {heap : eval.heap.Heap} {L : List SObj}
    (hn : L.Nodup) :
    held nodes heap L = (L.toFinset.filter fun x => ∃ j, ObjRep nodes heap j x).card := by
  unfold held
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hn.filter _),
    List.toFinset_filter]
  simp

theorem unheld_eq_card {nodes : List ir.program.Node} {heap : eval.heap.Heap} {L : List SObj}
    (hn : L.Nodup) :
    unheld nodes heap L = (L.toFinset.filter fun x => ¬ ∃ j, ObjRep nodes heap j x).card := by
  unfold unheld
  rw [held_eq_card hn, ← List.toFinset_card_of_nodup hn]
  have := Finset.card_filter_add_card_filter_not (s := L.toFinset)
    (p := fun x => ∃ j, ObjRep nodes heap j x)
  omega

/-- **`G`, the held objects of the request not in `G` and the objects of `S` not held are at most
the objects of the universe and those charged against the table** (`X`): all are of them, and no
object is in two of them (`G` is held). -/
theorem objs_req_unheld_le {nodes : List ir.program.Node} {heap : eval.heap.Heap} {U : Univ}
    {G S : List SObj} {X : Finset SObj} (hn : G.Nodup) (hG : ∀ o ∈ G, o ∈ U.obj ∨ o ∈ X)
    (hGh : ∀ o ∈ G, ∃ i, ObjRep nodes heap i o) (hR : ∀ o ∈ U.req, o ∈ U.obj)
    (hS : S.Nodup) (hSU : ∀ o ∈ S, o ∈ U.obj ∨ o ∈ X) :
    G.length + held nodes heap (reqOut U G) + unheld nodes heap S ≤ U.obj.card + X.card := by
  have hrn : (reqOut U G).Nodup := (Finset.nodup_toList U.req).filter _
  rw [held_eq_card hrn, unheld_eq_card hS, ← List.toFinset_card_of_nodup hn]
  set p : SObj → Prop := fun x => ∃ j, ObjRep nodes heap j x
  set B := (reqOut U G).toFinset.filter p
  set C := S.toFinset.filter fun x => ¬ p x
  have hAB : Disjoint G.toFinset B := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have := (List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1)).2
    simp only [decide_eq_true_eq] at this
    exact this (List.mem_toFinset.mp ha)
  have hABC : Disjoint (G.toFinset ∪ B) C := by
    rw [Finset.disjoint_left]
    intro a ha hc
    have hnp := (Finset.mem_filter.mp hc).2
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hnp (hGh a (List.mem_toFinset.mp ha))
    · exact hnp (Finset.mem_filter.mp ha).2
  have hsub : G.toFinset ∪ B ∪ C ⊆ U.obj ∪ X := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp ha with ha | ha
      · exact Finset.mem_union.mpr (hG a (List.mem_toFinset.mp ha))
      · have h1 := (List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)).1
        exact Finset.mem_union_left _ (hR a (Finset.mem_toList.mp h1))
    · exact Finset.mem_union.mpr (hSU a (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1))
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB] at h3
  exact h3

/-- The objects of `S` that `heap'` holds and `heap` does not: what a growth relative to `S` may add
besides its charge. -/
noncomputable def newHeld (nodes : List ir.program.Node) (heap heap' : eval.heap.Heap)
    (S : List SObj) : List SObj :=
  S.filter fun x => decide ((∃ j, ObjRep nodes heap' j x) ∧ ¬ ∃ j, ObjRep nodes heap j x)

theorem held_newHeld {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap') {S : List SObj} :
    held nodes heap' S = held nodes heap S + (newHeld nodes heap heap' S).length := by
  unfold held newHeld
  rw [← List.countP_eq_length_filter]
  induction S with
  | nil => simp
  | cons x S ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    by_cases h0 : ∃ j, ObjRep nodes heap j x
    · have h1 : ∃ j, ObjRep nodes heap' j x := by
        obtain ⟨j, hj⟩ := h0; exact ⟨j, objRep_mono he hj⟩
      simp only [h0, h1, not_true_eq_false, and_false, decide_false, decide_true]
      simp
      omega
    · by_cases h1 : ∃ j, ObjRep nodes heap' j x
      · simp only [h0, h1, not_false_eq_true, and_self, decide_false, decide_true]
        simp
        omega
      · simp only [h0, h1, false_and, decide_false]
        simp

/-- **The cells of the open run, relative to objects** (rd-run-26, the Grow form): a heap grown by
at most `c` cells besides the objects of `S` it newly holds (`Grow`), charged to the run at `π` that
made `u` cells so far, keeps the ledger with those objects added to `G`, while the run stays within
`U.dr π` and every object of `S` is of the universe or charged against the table. -/
theorem ledger_bumpG {W : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps : List Place}
    {T : List Key} {rs : Runs} {G : List SObj} {π : Place} {u c : Nat}
    (hl : LedgerInv nodes P A N U heapB W heap ps T (rs ++ [(π, u)]) G)
    (he : HeapExtends heap heap') {S : List SObj} (hS : S.Nodup)
    (hSU : ∀ o ∈ S, o ∈ U.obj ∨ o ∈ U.robj T) (hg : Grow nodes S c heap heap')
    (hu : u + c ≤ U.dr π) :
    LedgerInv nodes P A N U heapB W heap' ps T (rs ++ [(π, u + c)])
      (G ++ newHeld nodes heap heap' S) := by
  have hmem : ∀ o ∈ newHeld nodes heap heap' S,
      o ∈ S ∧ (∃ j, ObjRep nodes heap' j o) ∧ ¬ ∃ j, ObjRep nodes heap j o := by
    intro o ho
    have := List.mem_filter.mp ho
    simp only [decide_eq_true_eq] at this
    exact ⟨this.1, this.2⟩
  have hnew : ∀ o ∈ newHeld nodes heap heap' S, ∀ i, ¬ ObjRep nodes heap i o :=
    fun o ho i hi => (hmem o ho).2.2 ⟨i, hi⟩
  have hc : heap'.cells.val.length ≤ heap.cells.val.length + c +
      (newHeld nodes heap heap' S).length := by
    have := held_newHeld (nodes := nodes) he (S := S)
    unfold Grow at hg
    omega
  exact
  { cells := by
      have h1 := hl.cells
      have := held_reqOut_grow (U := U) (G := G) he hnew
      simp only [runCells, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_append] at h1 ⊢
      omega
    reqSub := hl.reqSub
    obj := fun o ho => (List.mem_append.mp ho).elim (hl.obj o)
      (fun ho => (hSU o (hmem o ho).1).imp_right (Finset.mem_union_left _))
    robj := hl.robj
    objNodup := List.nodup_append.mpr ⟨hl.objNodup, hS.filter _, fun x hx y hy hxy => by
      obtain ⟨i, hi⟩ := hl.objHeld x hx
      exact hnew y hy i (hxy ▸ hi)⟩
    objHeld := fun o ho => (List.mem_append.mp ho).elim
      (fun ho => by obtain ⟨i, hi⟩ := hl.objHeld o ho; exact ⟨i, objRep_mono he hi⟩)
      (fun ho => (hmem o ho).2.1)
    runs := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hl.runs x (List.mem_append_left _ hx)
      · simp only [List.mem_singleton] at hx; subst hx
        exact ⟨(hl.runs (π, u) (by simp)).1, hu⟩
    runCount := fun σ => by
      have := hl.runCount σ
      simpa only [List.map_append, List.map_cons, List.map_nil] using this
    memo := fun x hx => by
      obtain ⟨o, ho, hr⟩ := hl.memo x hx
      exact ⟨o, ho, memoRel_mono he hr⟩
    memoNodup := hl.memoNodup, places := hl.places, psNodup := hl.psNodup, roots := hl.roots
    reached := fun x hx => by
      obtain ⟨R, hR, hr⟩ := hl.reached x hx
      exact ⟨R, hR, reachRel_mono he hr⟩
    reachedNodup := hl.reachedNodup
    reachedCard := hl.reachedCard }

/-- `ledger_bumpG` in the world ledger. -/
theorem wl_bumpG {T : List Key} {rs : Runs} {W : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {ps : List Place} {π : Place} {u c : Nat}
    (h : WL nodes P A N U heapB w wid T (rs ++ [(π, u)]) W heap ps) (he : HeapExtends heap heap')
    {S : List SObj} (hS : S.Nodup) (hSU : ∀ o ∈ S, o ∈ U.obj ∨ o ∈ U.robj T)
    (hg : Grow nodes S c heap heap') (hu : u + c ≤ U.dr π) :
    WL nodes P A N U heapB w wid T (rs ++ [(π, u + c)]) W heap' ps := by
  obtain ⟨ob, h⟩ := h
  exact ⟨ob ++ newHeld nodes heap heap' S, worldRep_mono he h.rep,
    ledger_bumpG h.ledger he hS hSU hg hu,
    decCover_grown h.mat he (List.prefix_refl _) (grown_refl W),
    famInv_mono h.fams h.rep.finishedLen he (List.prefix_refl _)⟩

/-- **The room of a run relative to objects**: `wl_room_cells` with the objects of `S` the heap
does not hold yet (`unheld`), for `S` a list of distinct objects of the universe or charged
against the table. -/
theorem wl_room_cellsG {Dr : Place → Nat} {T : List Key} {rs : Runs} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {π : Place} {u c : Nat}
    (h : WL nodes P A N U heapB w wid T (rs ++ [(π, u)]) W heap ps) (hw : WfHeap nodes heap)
    (hf : UnivFits P A N U Dr heapB) (hu : u + c ≤ U.dr π) {S : List SObj} (hS : S.Nodup)
    (hSU : ∀ o ∈ S, o ∈ U.obj ∨ o ∈ U.robj T) :
    heap.cells.val.length + c + unheld nodes heap S ≤ Hcells P A N := by
  obtain ⟨ob, h⟩ := h
  have hl : LedgerInv nodes P A N U heapB W heap ps T (rs ++ [(π,u)]) ob := h.ledger
  have hl' := ledger_bump hl (heapExtends_refl heap) (Nat.le_add_right _ c) hu
  have h1 := hl.cells
  have h2 := (Nat.add_le_add_right (runs_le hl'.runs hl'.runCount hf.step) _).trans (hf.runs T)
  have h3 := Nat.mul_le_mul_right (Bren P A N) (ledger_memo hl hw hf.toStaticFits)
  have h4 := objs_req_unheld_le (nodes := nodes) (heap := heap) hl.objNodup hl.obj hl.objHeld
    hl.reqSub hS (fun o ho => (hSU o ho).imp_right (Finset.mem_union_left _))
  have h4' := hf.obj
  have h4'' := hl.robj
  have h5 := hf.base
  simp only [runCells, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil] at h1 h2
  have union : (U.paidObjs T).card ≤ (U.robj T).card + (normObjs (U.activeRuns T)).card :=
    Finset.card_union_le _ _
  unfold objectRoom at h4''
  unfold Hcells
  omega

/-- The objects of the universe and those charged against the table, as a list. -/
noncomputable def univObjs (U : Univ) (T : List Key) : List SObj := (U.obj ∪ U.robj T).toList

theorem univObjs_nodup (U : Univ) (T : List Key) : (univObjs U T).Nodup :=
  Finset.nodup_toList _

theorem mem_univObjs {U : Univ} {T : List Key} {o : SObj} :
    o ∈ univObjs U T ↔ o ∈ U.obj ∨ o ∈ U.robj T := by
  unfold univObjs
  rw [Finset.mem_toList, Finset.mem_union]

/-! ## The world ledger under fields the ledger does not read -/

/-- The world ledger of a world whose renamer, table `reached`, canonical places and swaps are
those of a world with the ledger, and which is a world of the model. -/
theorem wl_world {T : List Key} {rs : Runs} {W W' : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place}
    (h : WL nodes P A N U heapB w wid T rs W heap ps) (hr : WorldRep nodes heap W' w wid ps T)
    (e1 : W'.renamer = W.renamer) (e2 : W'.reached = W.reached) (e3 : W'.canon = W.canon)
    (e4 : W'.swaps = W.swaps) (e5 : W'.finished = W.finished)
    (e6 : W'.table.records = W.table.records) : WL nodes P A N U heapB w wid T rs W' heap ps := by
  obtain ⟨ob, h⟩ := h
  refine ⟨ob, hr, ledger_world h.ledger e1 e2 h.ledger.places h.ledger.psNodup, ?_,
    famInv_same h.fams e5 e3 e6⟩
  have hm := h.mat
  unfold DecCover at hm ⊢
  rw [e3, e4]
  exact hm

/-- The places of a world with the ledger are places of the universe. -/
theorem wl_places {T : List Key} {rs : Runs} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place}
    (h : WL nodes P A N U heapB w wid T rs W heap ps) : ∀ π ∈ ps, π ∈ U.places :=
  h.choose_spec.ledger.places

/-- **A run opens** in the world ledger (`ledger_open`). -/
theorem wl_open {T : List Key} {rs : Runs} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place}
    (h : WL nodes P A N U heapB w wid T rs W heap ps) {π : Place} (hπ : π ∈ U.activeRuns T)
    (hm : (rs.map Prod.fst).count π < U.mult π) :
    WL nodes P A N U heapB w wid T (rs ++ [(π, 0)]) W heap ps := by
  obtain ⟨ob, h⟩ := h
  exact ⟨ob, h.rep, ledger_open h.ledger hπ hm, h.mat, h.fams⟩

/-- `ledger_room` within the cells of the plan (`Hcells`). -/
theorem wl_room_cells {Dr : Place → Nat} {T : List Key} {rs : Runs} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {π : Place} {u c : Nat}
    (h : WL nodes P A N U heapB w wid T (rs ++ [(π, u)]) W heap ps) (hw : WfHeap nodes heap)
    (hf : UnivFits P A N U Dr heapB) (hu : u + c ≤ U.dr π) :
    heap.cells.val.length + c ≤ Hcells P A N := by
  obtain ⟨ob, h⟩ := h
  have hl : LedgerInv nodes P A N U heapB W heap ps T (rs ++ [(π,u)]) ob := h.ledger
  have hl' := ledger_bump hl (heapExtends_refl heap) (Nat.le_add_right _ c) hu
  have h1 := hl.cells
  have h2 := (Nat.add_le_add_right (runs_le hl'.runs hl'.runCount hf.step) _).trans (hf.runs T)
  have h3 := Nat.mul_le_mul_right (Bren P A N) (ledger_memo hl hw hf.toStaticFits)
  have h4 := objs_req_le (nodes := nodes) (heap := heap) hl.objNodup hl.obj hl.reqSub
  have h4' := hf.obj
  have h4'' := hl.robj
  have h5 := hf.base
  simp only [runCells, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil] at h1 h2
  have union : (U.paidObjs T).card ≤ (U.robj T).card + (normObjs (U.activeRuns T)).card :=
    Finset.card_union_le _ _
  unfold objectRoom at h4''
  unfold Hcells
  omega

/-- The cells of the plan are the ledger bound of the abstract step. -/
theorem hcells_eq_ledgerB (hP : w.ctx.prog = P) : Hcells P A N = QueryAStep.ledgerB w A N := by
  subst hP
  unfold Hcells QueryAStep.ledgerB Room.Hq routeRoom Bren Kq
  ring

/-! ## Loop 0 in the ledger -/

/-- The state of loop 0 of `astep` in the ledger: `Ask0Inv` with the world ledger at the runs
`rs` (loop 0 opens no run) for the bound on the load. -/
abbrev Ask0InvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (gs : List Place) (asked : ReadVec) (first : eval.query.astep.ReadReps)
    (x : WTup (eval.heap.Heap × eval.query.astep.ReadReps × Usize)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (reps : eval.query.astep.ReadReps) (i : Usize),
    x = tup W (heap, reps, i) ∧ i.val ≤ gs.length ∧
    FundReads P A N (fun C => ReplayReads C W0 heap0 asked first i.val W heap reps ∧ C.table reps) ∧
    ReadStep P A N nodes w wid T W0 heap0 ps0 W heap ps ∧ ps = ps0 ∧ CellsSmall heap ∧
    WL nodes P A N U heapB w wid T rs W heap ps ∧
    QuerySearch.ReadRepsRep nodes heap reps (gs.take i.val) (recOf nodes W heap ps) ∧
    (∀ ρ ∈ gs.take i.val, ∃ a, FinRec nodes W heap ps ρ a) ∧
    (∀ j : Nat, W0.finished.val[j]? = some false → W.finished.val[j]? = some false)

/-- What loop 0 of `astep` gives in the ledger. -/
abbrev Ask0PostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (gs : List Place) (asked : ReadVec) (first : eval.query.astep.ReadReps)
    (x : WTup (eval.heap.Heap × eval.query.astep.ReadReps)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (reps : eval.query.astep.ReadReps),
    x = tup W (heap, reps) ∧
    FundReads P A N (fun C => ReplayReads C W0 heap0 asked first asked.val.length W heap reps ∧ C.table reps) ∧
    ReadStep P A N nodes w wid T W0 heap0 ps0 W heap ps ∧ ps = ps0 ∧ CellsSmall heap ∧
    WL nodes P A N U heapB w wid T rs W heap ps ∧
    QuerySearch.ReadRepsRep nodes heap reps gs (recOf nodes W heap ps) ∧
    (∀ ρ ∈ gs, ∃ a, FinRec nodes W heap ps ρ a) ∧
    (∀ j : Nat, W0.finished.val[j]? = some false → W.finished.val[j]? = some false)

/-- **Loop 0 of `World::astep` in the ledger**: every place asked for, each finished, has its set
given; the runs are kept. -/
theorem astep_loop0_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {T : List Key} {rs : Runs} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place}
    (hw0 : WfHeap nodes heap0) (h0 : WL nodes P A N U heapB w wid T rs W0 heap0 ps0)
    (hcs0 : CellsSmall heap0)
    {asked : alloc.vec.Vec eval.outcome.Place} {gs : List Place}
    (hgs : List.Forall₂ (PlaceRep nodes heap0) asked.val gs) (hnd : gs.Nodup)
    (hfin : AllFin nodes heap0 W0 ps0 asked.val)
    {reps0 : eval.query.astep.ReadReps}
    (fresh : eval.query.astep.ReadReps.new = ok reps0)
    (hr0 : QuerySearch.ReadRepsRep nodes heap0 reps0 [] (recOf nodes W0 heap0 ps0))
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.astep_loop0 W0.ctx.program W0.ctx.annotations W0.ctx.tables
      W0.ctx.request W0.kind W0.rows_limit W0.depth_limit W0.table W0.canon W0.swaps W0.finished
      W0.waiting W0.asked W0.wanted W0.runs W0.gives W0.classes W0.reached W0.renamer W0.depths
      W0.globals W0.global_sets heap0 reps0 asked 0#usize
      ⦃ Ask0PostL nodes P A N U heapB w wid T rs W0 heap0 ps0 gs asked reps0 ⦄ := by
  have hlen : asked.val.length = gs.length := hgs.length_eq
  have cap : gs.length ≤ Pid P A N := by
    have h1 : gs.length ≤ ps0.length := by
      have hsub : gs ⊆ ps0 := fun σ hσ => by
        obtain ⟨k, hk⟩ := List.getElem?_of_mem hσ
        obtain ⟨q, hq, hqσ⟩ := Lists.forall₂_getElem?_right hgs hk
        obtain ⟨σ', k', hq', hk', -⟩ := hfin q (List.mem_of_getElem? hq)
        rw [placeRep_eq hqσ hq']
        exact List.mem_of_getElem? hk'
      exact List.Nodup.length_le_of_subset hnd hsub
    have led := h0.choose_spec.ledger
    exact h1.trans ((length_le_card led.psNodup led.places).trans hf.places)
  have hgsS : gs.length ≤ S P A N := by
    unfold S; omega
  unfold eval.query.world.World.astep_loop0
  apply loop.spec_decr_nat
    (measure := fun q => gs.length + 1 - (wx q).2.2.val)
    (inv := Ask0InvL nodes P A N U heapB w wid T rs W0 heap0 ps0 gs asked reps0)
  · rintro x ⟨W1, heap1, ps1, reps1, i, rfl, hi, replay, hS1, empty, hcs1, hl1, hrr1, hfin1, hff1⟩
    dsimp only [tup]
    unfold eval.query.world.World.astep_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len asked
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < gs.length := by
        have : i.val < asked.val.length := by simpa using hlt
        omega
      obtain ⟨p, ρ, hpa, hρ, hpρ⟩ := forall₂_getElem?_both hgs (i := i.val) (by omega)
      rw [alloc.vec.Vec.index_slice_index, (vec_index_usize_eq_ok_iff _ _ _).mpr hpa, bind_ok]
      have hp1 : PlaceRep nodes heap1 p ρ := placeRep_mono (nodesMono_refl nodes) hS1.1.ext hpρ
      -- the place is finished from the start
      obtain ⟨ρ', j, hp', hj, hfj⟩ := hfin p (List.mem_of_getElem? hpa)
      have hρρ : ρ' = ρ := placeRep_eq hp' hpρ
      subst hρρ
      have slot := getElem?_of_prefix hS1.1.pre hj
      step with with_call (rep_source_L E h64 hf hwe hS1.1.wf hcs1 hl1 hp1 (wl_places hl1 _ (List.mem_of_getElem? slot)) hroom) as
        ⟨r2, W2, heap2, repCall, source, hcs2, ps2, slots, hS2, hmem2, hl2, hok, herr, hfo⟩
      have hS12 := hS1.trans hS2
      have hfj2 : W2.finished.val[j]? = some true := hS12.keepsR.1.1.1 j hfj
      have hj2 : ps2[j]? = some ρ' := getElem?_of_prefix hS12.1.pre hj
      cases r2 with
      | Err x =>
        exact absurd ((herr x rfl).2) (not_unfin hj2 hfj2)
      | Ok r3 =>
        obtain ⟨a, hra, haF⟩ := hok r3 rfl
        simp only
        have hext : HeapExtends heap1 heap2 := hS2.1.ext
        have hnd1 : ps1.Nodup := hS1.1.rep.table.2.1
        have hnd2 : ps2.Nodup := hS2.1.rep.table.2.1
        have hagree : ∀ σ ∈ gs.take i.val, recOf nodes W2 heap2 ps2 σ = recOf nodes W1 heap1 ps1 σ := by
          intro σ hσ
          obtain ⟨b, hb⟩ := hfin1 σ hσ
          exact (recOf_stable hS2.keepsR hext hS2.1.pre hnd1 hnd2 hb).2
        have hrr2 : QuerySearch.ReadRepsRep nodes heap2 reps1 (gs.take i.val)
            (recOf nodes W2 heap2 ps2) :=
          readRepsRep_congr (QuerySearch.readRepsRep_mono hext hrr1) hagree
        have hra' : RepRep nodes heap2 r3 (recOf nodes W2 heap2 ps2 ρ').rep := by
          rw [recOf_eq hnd2 haF]; exact hra
        have hp2 : PlaceRep nodes heap2 p ρ' := placeRep_mono (nodesMono_refl nodes) hext hp1
        have hglen : (gs.take i.val).length + 2 ≤ Usize.max := by
          have : (gs.take i.val).length ≤ gs.length := by simp
          omega
        step with with_call (readReps_give_spec hwe hS2.1.wf hrr2 hp2 (nodup_not_mem_take hnd hρ) hra' hglen)
          as ⟨reps2, give, hrr3⟩
        simp only [lift, bind_ok]
        obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
        rw [hi2, bind_ok, spec_ok]
        have htake := take_succ_of hρ
        refine ⟨⟨{ W2 with gives := core.num.Usize.saturating_add W2.gives 1#usize }, heap2, ps2,
          reps2, i2, rfl, by simp at hi2v; omega, ?_, ⟨stpF_gives hS12.toStpF _,hS12.reads⟩, (slots.1 j slot (hS1.keepsR.1.1.1 j hfj)).trans empty, hcs2,
          wl_world hl2 (worldRep_gives hS2.1.rep _) rfl rfl rfl rfl rfl rfl, ?_, ?_, ?_⟩, ?_⟩
        · intro C fund
          obtain ⟨path,prior⟩ := replay C fund
          obtain ⟨rc,call,same,child⟩ := source r3 rfl
          subst r3
          have size : (gs.take i.val ++ [ρ']).length ≤ Pid P A N := by
            simp only [List.length_append,List.length_take,List.length_singleton]; omega
          obtain ⟨copy,next⟩ := fund.give prior (child fund.plan) give hrr3 size
          simp at hi2v
          rw [hi2v]
          exact ⟨.next path hpa ⟨rc,repCall,call,copy,give,next⟩,next⟩
        · simp at hi2v; rw [recOf_gives, hi2v, htake]; exact hrr3
        · simp at hi2v
          rw [hi2v, htake]
          intro σ hσ
          rcases List.mem_append.mp hσ with hσ | hσ
          · obtain ⟨b, hb⟩ := hfin1 σ hσ
            exact ⟨b, (recOf_stable hS2.keepsR hext hS2.1.pre hnd1 hnd2 hb).1⟩
          · simp only [List.mem_singleton] at hσ; subst hσ; exact ⟨a, haF⟩
        · intro k hk
          have hk1 := hff1 k hk
          have hkl : k < W2.finished.val.length := by
            have a1 := (List.getElem?_eq_some_iff.mp hk1).1
            have a2 := hS1.1.rep.finishedLen
            have a3 := hS2.1.rep.finishedLen
            have a4 := hS2.1.pre.length_le
            omega
          obtain ⟨b, e⟩ : ∃ b, W2.finished.val[k]? = some b := ⟨_, List.getElem?_eq_getElem hkl⟩
          show W2.finished.val[k]? = some false
          cases b with
          | false => exact e
          | true =>
            have hps := hfo k hk1 e
            have hkj : k = j := by
              have hkl' : k < ps2.length := (List.getElem?_eq_some_iff.mp hps).1
              exact (List.Nodup.getElem?_inj hkl' hnd2).mp (hps.trans hj2.symm)
            subst hkj
            rw [hfj] at hk
            cases hk
        · show gs.length + 1 - i2.val < gs.length + 1 - i.val
          simp at hi2v
          omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : i.val = gs.length := by
        have : ¬ i.val < asked.val.length := by simpa using hlt
        omega
      rw [hie, List.take_length] at hrr1 hfin1
      exact ⟨W1, heap1, ps1, reps1, rfl, by rwa [hlen,← hie], hS1, empty, hcs1, hl1, hrr1, hfin1, hff1⟩
  · refine ⟨W0, heap0, ps0, reps0, 0#usize, rfl, by simp, fun C f => ⟨.start (f.fresh fresh),f.fresh fresh⟩, ReadStep.refl hw0 h0.rep, rfl, hcs0, h0,
      by simpa using hr0, by simp, fun j h => h⟩

/-! ## The inner loop of loop 1 in the ledger -/

/-- The state of the inner loop in the ledger: `NeedInv` with the world ledger at the runs `rs`
(the inner loop opens no run). -/
abbrev NeedInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (id : Usize) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (ps0 : List Place) (A0 : alloc.vec.Vec eval.outcome.Place) (gs : List Place)
    (needed : alloc.vec.Vec eval.outcome.Place) (ns : List Place) (first : eval.query.astep.ReadReps)
    (x : WTup (eval.heap.Heap × eval.query.astep.ReadReps × alloc.vec.Vec eval.outcome.Place ×
      Usize)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (reps : eval.query.astep.ReadReps) (missing : alloc.vec.Vec eval.outcome.Place) (j : Usize)
    (oks : List Place),
    x = tup W (heap, reps, missing, j) ∧ j.val ≤ ns.length ∧
    FundReads P A N (fun C => BatchReads C id needed W0 heap0 first j.val W heap reps missing ∧ C.table reps) ∧
    AskedStep P A N nodes w wid T id.val W0 heap0 ps0 W heap ps ∧
    ReadSlots nodes W0.ctx w wid T (· ∈ ns.take j.val) ps0 ps ∧ CellsSmall heap ∧
    WL nodes P A N U heapB w wid T rs W heap ps ∧
    (∃ v : alloc.vec.Vec eval.outcome.Place, W.asked.val[id.val]? = some v ∧
      v.val = A0.val ++ needed.val.take j.val) ∧
    oks.Sublist (ns.take j.val) ∧
    QuerySearch.ReadRepsRep nodes heap reps (gs ++ oks) (recOf nodes W heap ps) ∧
    (∀ ρ ∈ gs ++ oks, ∃ a, FinRec nodes W heap ps ρ a) ∧
    (∀ (k : Nat) (p : eval.outcome.Place) (σ : Place), k < j.val → needed.val[k]? = some p →
      ns[k]? = some σ → p ∈ missing.val ∨ σ ∈ oks) ∧
    (∀ p ∈ missing.val, ∃ σ ∈ ns.take j.val, PlaceRep nodes heap p σ ∧
      ∃ k : Nat, ps[k]? = some σ ∧ W.finished.val[k]? = some false) ∧
    missing.val.length ≤ j.val

/-- What the inner loop gives in the ledger. -/
abbrev NeedPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (id : Usize) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (ps0 : List Place) (A0 : alloc.vec.Vec eval.outcome.Place) (gs : List Place)
    (needed : alloc.vec.Vec eval.outcome.Place) (ns : List Place) (first : eval.query.astep.ReadReps)
    (x : WTup (eval.heap.Heap × eval.query.astep.ReadReps × alloc.vec.Vec eval.outcome.Place)) :
    Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (reps : eval.query.astep.ReadReps) (missing : alloc.vec.Vec eval.outcome.Place)
    (oks : List Place),
    x = tup W (heap, reps, missing) ∧
    FundReads P A N (fun C => BatchReads C id needed W0 heap0 first needed.val.length W heap reps missing ∧ C.table reps) ∧
    AskedStep P A N nodes w wid T id.val W0 heap0 ps0 W heap ps ∧
    ReadSlots nodes W0.ctx w wid T (· ∈ ns) ps0 ps ∧ CellsSmall heap ∧
    WL nodes P A N U heapB w wid T rs W heap ps ∧
    (∃ v : alloc.vec.Vec eval.outcome.Place, W.asked.val[id.val]? = some v ∧
      v.val = A0.val ++ needed.val) ∧
    oks.Sublist ns ∧
    QuerySearch.ReadRepsRep nodes heap reps (gs ++ oks) (recOf nodes W heap ps) ∧
    (∀ ρ ∈ gs ++ oks, ∃ a, FinRec nodes W heap ps ρ a) ∧
    (∀ (k : Nat) (p : eval.outcome.Place) (σ : Place), needed.val[k]? = some p →
      ns[k]? = some σ → p ∈ missing.val ∨ σ ∈ oks) ∧
    (∀ p ∈ missing.val, ∃ σ ∈ ns, PlaceRep nodes heap p σ ∧
      ∃ k : Nat, ps[k]? = some σ ∧ W.finished.val[k]? = some false) ∧
    missing.val.length ≤ ns.length

/-- **The inner loop of loop 1 of `World::astep` in the ledger**: `astep_need_spec` with the world
ledger for the load; the runs are kept. -/
theorem astep_need_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {T : List Key} {rs : Runs} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place}
    (hw0 : WfHeap nodes heap0) (h0 : WL nodes P A N U heapB w wid T rs W0 heap0 ps0)
    (hcs0 : CellsSmall heap0) {id : Usize} {π : Place} (hid : ps0[id.val]? = some π)
    (hwt : W0.waiting.val[id.val]? = some true)
    {A0 : alloc.vec.Vec eval.outcome.Place} (hA : W0.asked.val[id.val]? = some A0)
    {gs : List Place}
    (hgs : List.Forall₂ (PlaceRep nodes heap0) A0.val gs)
    (hgf : ∀ ρ ∈ gs, ∃ a, FinRec nodes W0 heap0 ps0 ρ a)
    {reps0 : eval.query.astep.ReadReps}
    (hr0 : QuerySearch.ReadRepsRep nodes heap0 reps0 gs (recOf nodes W0 heap0 ps0))
    {needed : alloc.vec.Vec eval.outcome.Place} {ns : List Place}
    (hns : List.Forall₂ (PlaceRep nodes heap0) needed.val ns) (hnnd : ns.Nodup)
    (hnot : ∀ σ ∈ ns, σ ∉ gs) (hdem : ∀ σ ∈ ns, Demands w π σ)
    (hU : ∀ σ ∈ ns, σ ∈ U.places)
    (table : FundReads P A N (fun C => C.table reps0))
    (cap : (gs ++ ns).length ≤ Pid P A N)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.astep_loop1_loop0 W0.ctx.program W0.ctx.annotations W0.ctx.tables
      W0.ctx.request W0.kind W0.rows_limit W0.depth_limit W0.table W0.canon W0.swaps W0.finished
      W0.waiting W0.asked W0.wanted W0.runs W0.gives W0.classes W0.reached W0.renamer W0.depths
      W0.globals W0.global_sets heap0 id reps0 needed (alloc.vec.Vec.new _) 0#usize
      ⦃ NeedPostL nodes P A N U heapB w wid T rs id W0 heap0 ps0 A0 gs needed ns reps0 ⦄ := by
  have hlen : needed.val.length = ns.length := hns.length_eq
  have hgnd : gs.Nodup := hr0.1.2.1
  unfold eval.query.world.World.astep_loop1_loop0
  apply loop.spec_decr_nat
    (measure := fun q => ns.length + 1 - (wx q).2.2.2.val)
    (inv := NeedInvL nodes P A N U heapB w wid T rs id W0 heap0 ps0 A0 gs needed ns reps0)
  · rintro x ⟨W1, heap1, ps1, reps1, miss1, j, oks, rfl, hj, path, hS1, prior, hcs1, hl1, ⟨v, hv, hvv⟩,
      hsub1, hrr1, hfin1, hcov1, hmiss1, hml1⟩
    dsimp only [tup]
    unfold eval.query.world.World.astep_loop1_loop0.body
    have hlS := wl_load hl1 hS1.wf hf
    unfold wlR at hlS
    have hnd1 : ps1.Nodup := hS1.rep.table.2.1
    have hnlen := alloc.vec.Vec.len_ineq needed
    by_cases hlt : j < alloc.vec.Vec.len needed
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < ns.length := by
        have : j.val < needed.val.length := by simpa using hlt
        omega
      obtain ⟨p, σ, hpn, hσ, hpσ⟩ := forall₂_getElem?_both hns (i := j.val) (by omega)
      have hid1 : ps1[id.val]? = some π := getElem?_of_prefix hS1.pre hid
      have hwt1 : W1.waiting.val[id.val]? = some true := by
        obtain ⟨k, hk⟩ := hS1.keeps.2.2.1
        rw [hk]; exact getElem?_append_of hwt
      have hpσ1 : PlaceRep nodes heap1 p σ := placeRep_mono (nodesMono_refl nodes) hS1.ext hpσ
      have hσns : σ ∈ ns := List.mem_of_getElem? hσ
      have hσgs : σ ∉ gs := hnot σ hσns
      have hσtake : σ ∉ ns.take j.val := nodup_not_mem_take hnnd hσ
      have hof : ∀ k p' τ, k < j.val → needed.val[k]? = some p' → ns[k]? = some τ →
          PlaceRep nodes heap1 p' τ := fun k p' τ _ hk hτ => by
        obtain ⟨τ', hτ', hr⟩ := Lists.forall₂_getElem?_left hns hk
        rw [hτ] at hτ'; cases hτ'
        exact placeRep_mono (nodesMono_refl nodes) hS1.ext hr
      have hpv : p ∉ v.val := by
        rw [hvv]
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
          obtain ⟨τ, hτ, hr⟩ := Lists.forall₂_getElem?_left hgs hk
          have e : τ = σ := placeRep_eq hr hpσ
          subst e
          exact hσgs (List.mem_of_getElem? hτ)
        · obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
          have hkj : k < j.val := by
            have := (List.getElem?_eq_some_iff.mp hk).1
            simp at this; omega
          rw [List.getElem?_take] at hk; simp only [hkj, ↓reduceIte] at hk
          obtain ⟨τ, hτ, hr⟩ := Lists.forall₂_getElem?_left hns hk
          have e : τ = σ := placeRep_eq hr hpσ
          subst e
          have hl : j.val < ns.length := hlt'
          have := (List.Nodup.getElem?_inj (by omega) hnnd).mp (hτ.trans hσ.symm)
          omega
      have hcov : ∀ τ ∈ gs ++ ns.take j.val, τ ∈ ps1 := by
        intro τ hτ
        rcases List.mem_append.mp hτ with hτ | hτ
        · obtain ⟨a, ha⟩ := hfin1 τ (List.mem_append_left _ hτ)
          exact finRec_mem ha
        · obtain ⟨k, hk⟩ := List.getElem?_of_mem hτ
          have hkj : k < j.val := by
            have := (List.getElem?_eq_some_iff.mp hk).1
            simp at this; omega
          rw [List.getElem?_take] at hk; simp only [hkj, ↓reduceIte] at hk
          obtain ⟨p', hp', hr⟩ := Lists.forall₂_getElem?_right hns hk
          rcases hcov1 k p' τ hkj hp' hk with hm | hm
          · obtain ⟨τ', -, hr', k', hk', -⟩ := hmiss1 p' hm
            have e : τ' = τ := placeRep_eq hr' (hof k p' τ hkj hp' hk)
            subst e
            exact List.mem_of_getElem? hk'
          · obtain ⟨a, ha⟩ := hfin1 τ (List.mem_append_right _ hm)
            exact finRec_mem ha
      have hgtnd : (gs ++ ns.take j.val).Nodup :=
        List.nodup_append.mpr ⟨hgnd, List.Nodup.sublist (List.take_sublist _ _) hnnd,
          fun a ha b hb e => by subst e; exact hnot a (List.mem_of_mem_take hb) ha⟩
      have hvl : v.val.length < Usize.max := by
        have h1 := List.Nodup.length_le_of_subset hgtnd hcov
        have h2 : v.val.length = gs.length + (ns.take j.val).length := by
          rw [hvv, List.length_append, List.length_take, List.length_take, hgs.length_eq, hlen]
        simp only [List.length_append] at h1
        omega
      obtain ⟨v8, hv8, hv8v⟩ := vpush_ok v p hvl
      simp only [HeapSpec.vec_index_mut_ok hv, vec_index_ok hpn, bind_ok]
      show (do
        let v8 ← alloc.vec.Vec.push v p
        _) ⦃ _ ⦄
      simp only [hv8, bind_ok]
      have hW' := worldRep_askPush hS1.rep hid1 hwt1 hv hpσ1 (hdem σ hσns) hpv hv8v
      have hA' := aStpF_askPush hS1.wf hW'
      have hl1' := wl_world hl1 hW' rfl rfl rfl rfl rfl rfl
      step with with_call (rep_source_L E h64 hf hwe hS1.wf hcs1 hl1' hpσ1 (hU σ hσns) hroom)
        as ⟨r2, W2, heap2, repCall, source, hcs2, ps2, slots, hS2, hmem2, hl2, hok, herr, hfo⟩
      have hS12 := (hS1.trans ⟨hA',.refl⟩).trans (AskedStep.of_stpF hS2)
      have hext : HeapExtends heap1 heap2 := hS2.1.ext
      have hnd2 : ps2.Nodup := hS2.1.rep.table.2.1
      have hidl : id.val < W1.asked.val.length := (List.getElem?_eq_some_iff.mp hv).1
      have hask2 : W2.asked.val[id.val]? = some v8 := by
        refine hS2.1.keeps.1.2 id.val v8 trivial ?_
        show (alloc.vec.Vec.set W1.asked id v8).val[id.val]? = some v8
        simp [alloc.vec.Vec.set_val_eq, hidl]
      have hagree : ∀ ρ ∈ gs ++ oks, recOf nodes W2 heap2 ps2 ρ = recOf nodes W1 heap1 ps1 ρ := by
        intro ρ hρ
        obtain ⟨b, hb⟩ := hfin1 ρ hρ
        exact (recOf_stable hS2.keepsR hext hS2.1.pre hnd1 hnd2 hb).2
      have hfin2 : ∀ ρ ∈ gs ++ oks, ∃ a, FinRec nodes W2 heap2 ps2 ρ a := by
        intro ρ hρ
        obtain ⟨b, hb⟩ := hfin1 ρ hρ
        exact ⟨b, (recOf_stable hS2.keepsR hext hS2.1.pre hnd1 hnd2 hb).1⟩
      have hrr2 : QuerySearch.ReadRepsRep nodes heap2 reps1 (gs ++ oks)
          (recOf nodes W2 heap2 ps2) :=
        readRepsRep_congr (QuerySearch.readRepsRep_mono hext hrr1) hagree
      have htakeN := take_succ_of hpn
      have htakeS := take_succ_of hσ
      have hmissK : ∀ p' ∈ miss1.val, ∃ τ ∈ ns.take (j.val + 1), PlaceRep nodes heap2 p' τ ∧
          ∃ k : Nat, ps2[k]? = some τ ∧ W2.finished.val[k]? = some false := by
        intro p' hp'
        obtain ⟨τ, hτ, hr, k, hk, hfk⟩ := hmiss1 p' hp'
        have hne : τ ≠ σ := fun e => hσtake (e ▸ hτ)
        obtain ⟨hk2, hf2⟩ := unfin_keep (W := { W1 with asked := alloc.vec.Vec.set W1.asked id v8 })
          hS2.1.pre hS2.1.rep.finishedLen hne hfo hk hfk
        exact ⟨τ, by rw [htakeS]; exact List.mem_append_left _ hτ,
          placeRep_mono (nodesMono_refl nodes) hext hr, k, hk2, hf2⟩
      obtain ⟨j2, hj2, hj2v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
      have hj2' : j2.val = j.val + 1 := by simpa using hj2v
      have paid : ReadSlots nodes W0.ctx w wid T (· ∈ ns.take j2.val) ps0 ps2 := by
        intro q mem
        rw [hj2',htakeS]
        rcases slots.2 q mem with before | same | ⟨a,allocated,record,image⟩
        · rcases prior q before with inherited | ⟨src,atSrc,dest⟩
          · exact .inl inherited
          · exact .inr ⟨src,List.mem_append_left _ atSrc,dest⟩
        · exact .inr ⟨σ,by simp,.inl ⟨same.1,hS1.ctx ▸ same.2⟩⟩
        · obtain ⟨ob,ledger⟩ := hl2
          exact .inr ⟨σ,by simp,.inr ⟨W2,heap2,ps2,a,hS2.1.ctx.trans hS1.ctx,
            hS2.1.wf,ledger.rep,ledger.fams,allocated,record,image⟩⟩
      have size : v8.val.length ≤ Pid P A N := by
        rw [hv8v,hvv,List.length_append,List.length_singleton,List.length_append,
          hgs.length_eq,List.length_take,hlen]
        rw [List.length_append] at cap
        omega
      cases r2 with
      | Ok r3 =>
        obtain ⟨a, hra, haF⟩ := hok r3 rfl
        simp only
        have hra' : RepRep nodes heap2 r3 (recOf nodes W2 heap2 ps2 σ).rep := by
          rw [recOf_eq hnd2 haF]; exact hra
        have hp2 : PlaceRep nodes heap2 p σ := placeRep_mono (nodesMono_refl nodes) hext hpσ1
        have hσo : σ ∉ gs ++ oks := by
          intro hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hσgs hm
          · exact hσtake (hsub1.subset hm)
        have hgonnd : (gs ++ oks).Nodup :=
          List.Nodup.sublist (List.Sublist.append_left hsub1 gs) (List.Nodup.sublist
            (List.Sublist.append (List.Sublist.refl _) (List.Sublist.refl _)) hgtnd)
        have hglen : (gs ++ oks).length + 2 ≤ Usize.max := by
          have h1 := List.Nodup.length_le_of_subset hgonnd
            (fun ρ hρ => finRec_mem (hfin2 ρ hρ).choose_spec)
          have h2 := wl_load hl2 hS2.1.wf hf
          unfold wlR at h2
          omega
        step with with_call (readReps_give_spec hwe hS2.1.wf hrr2 hp2 hσo hra' hglen) as ⟨reps2, give, hrr3⟩
        simp only [lift, bind_ok, hj2]
        rw [spec_ok]
        refine ⟨⟨{ W2 with gives := core.num.Usize.saturating_add W2.gives 1#usize }, heap2, ps2,
          reps2, miss1, j2, oks ++ [σ], rfl, by omega, ?_, ⟨aStpF_gives hS12.toAStpF _,hS12.reads⟩, paid, hcs2,
          wl_world hl2 (worldRep_gives hS2.1.rep _) rfl rfl rfl rfl rfl rfl,
          ⟨v8, hask2, by rw [hj2', hv8v, hvv, htakeN]; simp⟩,
          by rw [hj2', htakeS]; exact hsub1.append (List.Sublist.refl _),
          by rw [recOf_gives, ← List.append_assoc]; exact hrr3, ?_, ?_, ?_, by omega⟩, ?_⟩
        · intro C fund
          obtain ⟨prev,paidTable⟩ := path C fund
          obtain ⟨rc,call,same,child⟩ := source r3 rfl
          subst r3
          have count : (gs ++ oks ++ [σ]).length ≤ Pid P A N := by
            have len := hsub1.length_le
            simp only [List.length_append,List.length_take,List.length_singleton] at len cap ⊢
            omega
          obtain ⟨copy,next⟩ := fund.give paidTable (child fund.plan) give hrr3 count
          rw [hj2']
          exact ⟨.hit prev hpn hv hv8 (fund.places size) ⟨rc,repCall,call,copy,give,next⟩,next⟩
        · intro ρ hρ
          rw [← List.append_assoc] at hρ
          rcases List.mem_append.mp hρ with hρ | hρ
          · exact hfin2 ρ hρ
          · simp only [List.mem_singleton] at hρ; subst hρ; exact ⟨a, haF⟩
        · intro k p' τ hk hp' hτ
          rw [hj2'] at hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
          · rcases hcov1 k p' τ hk hp' hτ with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_append_left _ h)
          · rw [hσ] at hτ; cases hτ
            exact Or.inr (List.mem_append_right _ (List.mem_singleton_self _))
        · intro p' hp'
          rw [hj2']
          exact hmissK p' hp'
        · show ns.length + 1 - j2.val < ns.length + 1 - j.val
          omega
      | Err x =>
        obtain ⟨rfl, hu⟩ := herr x rfl
        simp only
        have hml : miss1.val.length < Usize.max := by omega
        obtain ⟨m2, hm2, hm2v⟩ := vpush_ok miss1 x hml
        simp only [hm2, bind_ok, hj2]
        show (ok (cont (tup W2 (heap2, reps1, m2, j2))) : Result _) ⦃ _ ⦄
        rw [spec_ok]
        refine ⟨⟨W2, heap2, ps2, reps1, m2, j2, oks, rfl, by omega, ?_, hS12, paid, hcs2, hl2,
          ⟨v8, hask2, by rw [hj2', hv8v, hvv, htakeN]; simp⟩,
          by rw [hj2', htakeS]; exact hsub1.trans (List.sublist_append_left _ _),
          hrr2, hfin2, ?_, ?_, by rw [hm2v, hj2']; simp; omega⟩, ?_⟩
        · intro C fund
          obtain ⟨prev,paidTable⟩ := path C fund
          have count : m2.val.length ≤ Pid P A N := by
            rw [hm2v,List.length_append,List.length_singleton]
            rw [List.length_append] at cap
            omega
          rw [hj2']
          exact ⟨.miss prev hpn hv hv8 (fund.places size) repCall hm2 (fund.places count),paidTable⟩
        · intro k p' τ hk hp' hτ
          rw [hj2'] at hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
          · rcases hcov1 k p' τ hk hp' hτ with h | h
            · exact Or.inl (by rw [hm2v]; exact List.mem_append_left _ h)
            · exact Or.inr h
          · rw [hpn] at hp'; cases hp'
            exact Or.inl (by rw [hm2v]; exact List.mem_append_right _ (List.mem_singleton_self _))
        · intro p' hp'
          rw [hm2v] at hp'
          rw [hj2']
          rcases List.mem_append.mp hp' with hp' | hp'
          · exact hmissK p' hp'
          · simp only [List.mem_singleton] at hp'
            subst hp'
            obtain ⟨k, hk⟩ := List.getElem?_of_mem hmem2
            exact ⟨σ, by rw [htakeS]; exact List.mem_append_right _ (List.mem_singleton_self _),
              placeRep_mono (nodesMono_refl nodes) hext hpσ1, k, hk, hu k hk⟩
        · show ns.length + 1 - j2.val < ns.length + 1 - j.val
          omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : j.val = ns.length := by
        have : ¬ j.val < needed.val.length := by simpa using hlt
        omega
      have hie' : j.val = needed.val.length := by omega
      refine ⟨W1, heap1, ps1, reps1, miss1, oks, rfl, by rwa [← hie'], hS1, by simpa [hie] using prior, hcs1, hl1,
        ⟨v, hv, by rw [hvv, hie', List.take_length]⟩, by rw [hie, List.take_length] at hsub1; exact hsub1,
        hrr1, hfin1, fun k p' τ hp' hτ => hcov1 k p' τ ?_ hp' hτ, ?_, by omega⟩
      · have := (List.getElem?_eq_some_iff.mp hp').1; omega
      · intro p' hp'
        obtain ⟨τ, hτ, h⟩ := hmiss1 p' hp'
        exact ⟨τ, List.mem_of_mem_take hτ, h⟩
  · refine ⟨W0, heap0, ps0, reps0, alloc.vec.Vec.new _, 0#usize, [], rfl, by simp,
      fun C f => ⟨.start (table C f) (f.places (Nat.zero_le _)),table C f⟩, AskedStep.refl hw0 h0.rep, (fun _ h => .inl h), hcs0,
      h0, ⟨A0, hA, by simp⟩, by simp, by simpa using hr0, by simpa using hgf, ?_, ?_, ?_⟩
    · intro k p σ hk; simp at hk
    · intro p hp; cases hp
    · exact Nat.zero_le _

/-! ## Loop 1 in the ledger: the runs of the abstract step -/

/-- The runs of a call of `astep` that ends `Ok`, from the runs `rs0` and the places asked `gs0`
before it to the runs `rs` and the places asked `gs` after it: at most one more run than places
asked, the last run at `gs` ended `Ok`, and with `SD π gs0` no place was asked. -/
def AStepRunsOk (SD : Place → List Place → Prop) (π : Place) (rs0 : Runs) (gs0 gs : List Place)
    (rs : Runs) : Prop :=
  RunsFrom π rs0 rs (gs.length - gs0.length + 1) ∧ SD π gs ∧ (SD π gs0 → gs = gs0)

/-- The runs of a call of `astep` that ends `Err`: at most as many as the places asked, and no run
at `gs0` ended `Ok` (`¬ SD π gs0`). -/
def AStepRunsErr (SD : Place → List Place → Prop) (π : Place) (rs0 : Runs) (gs0 gs : List Place)
    (rs : Runs) : Prop :=
  RunsFrom π rs0 rs (gs.length - gs0.length) ∧ ¬ SD π gs0

/-- **What a state of loop 1 holds in the ledger**, by whether the run gave a result (`out`) or
needs a place that is not finished (`need`): `RunState` with the world ledger for the load. While
it runs, the runs at `π` of the ledger and the runs left (one more than the places `π` demands, in
`F`, not given yet) are within `U.mult π`; after a result, the last run of the ledger is at `π` and
made at most `Da π` cells. -/
def RunStateL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (Da : Place → Nat) (K : Nat)
    (SD : Place → List Place → Prop) (rs0 : Runs) (gs0 : List Place)
    (π : Place) (W0 : eval.query.world.World) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (reps : eval.query.astep.ReadReps) (gs : List Place)
    (Av : alloc.vec.Vec eval.outcome.Place) :
    Option eval.query.astep.AResult → Option eval.outcome.Place → Prop
  | none, none => W.wanted = W0.wanted ∧
      QuerySearch.ReadRepsRep nodes heap reps gs (recOf nodes W heap ps) ∧
      (∀ ρ ∈ gs, ∃ a, FinRec nodes W heap ps ρ a) ∧
      ∃ rs, WL nodes P A N U heapB w wid T rs W heap ps ∧
        RunsFrom π rs0 rs (gs.length - gs0.length) ∧
        ((rs.map Prod.fst).count π + (K + 1 - gs.length) ≤ U.mult π ∨
          (SD π gs0 ∧ (rs.map Prod.fst).count π + 1 ≤ U.mult π)) ∧
        (SD π gs0 → gs = gs0)
  | some r, none => W.wanted = W0.wanted ∧ QueryAStep.AStepOk nodes w π heap r ∧
      (∀ ρ ∈ gs, ∃ a, FinRec nodes W heap ps ρ a) ∧
      ∃ rs u, u ≤ Da π ∧ WL nodes P A N U heapB w wid T (rs ++ [(π, u)]) W heap ps ∧
        AStepRunsOk SD π rs0 gs0 gs (rs ++ [(π, u)])
  | _, some x => (∃ σ, PlaceRep nodes heap x σ ∧ MayReadOwn w π σ ∧ Unfin W ps σ) ∧
      (∀ y ∈ W.wanted.val, ∃ σ', PlaceRep nodes heap y σ' ∧ MayReadOwn w π σ' ∧ σ' ∈ ps) ∧
      W.wanted.val.length ≤ Av.val.length ∧ FinOr nodes heap W ps Av.val (x :: W.wanted.val) ∧
      ∃ rs, WL nodes P A N U heapB w wid T rs W heap ps ∧ AStepRunsErr SD π rs0 gs0 gs rs

/-- The state of loop 1 of `astep` in the ledger. -/
abbrev Run1InvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key)
    (Da : Place → Nat) (K : Nat) (SD : Place → List Place → Prop) (rs0 : Runs) (gs0 : List Place)
    (id : Usize) (π : Place) (W0 : eval.query.world.World)
    (heap0 : eval.heap.Heap) (ps0 : List Place) (raw : eval.outcome.Place) (first : eval.query.astep.ReadReps)
    (x : WTup (eval.heap.Heap × eval.query.astep.ReadReps ×
      Option eval.query.astep.AResult × Option eval.outcome.Place)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (reps : eval.query.astep.ReadReps) (out : Option eval.query.astep.AResult)
    (need : Option eval.outcome.Place) (gs : List Place) (Av : alloc.vec.Vec eval.outcome.Place),
    x = tup W (heap, reps, out, need) ∧
    AskedStep P A N nodes w wid T id.val W0 heap0 ps0 { W with wanted := W0.wanted } heap ps ∧
    CellsSmall heap ∧ W.asked.val[id.val]? = some Av ∧
    List.Forall₂ (PlaceRep nodes heap) Av.val gs ∧ gs.Nodup ∧ (∀ ρ ∈ gs, Demands w π ρ) ∧
    gs0 <+: gs ∧ otherAsked w π gs = otherAsked w π gs0 ∧
    ReadSlots nodes W0.ctx w wid T (MayReadOwn w π) ps0 ps ∧
    (LeafW w π → ps = ps0) ∧
    FundReads P A N (fun C => RunReads C id raw W0 heap0 first W heap reps out need ∧ C.table reps) ∧
    RunStateL nodes P A N U heapB w wid T Da K SD rs0 gs0 π W0 W heap ps reps gs Av out need

/-- What loop 1 gives in the ledger. -/
abbrev Run1PostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key)
    (Da : Place → Nat) (K : Nat) (SD : Place → List Place → Prop) (rs0 : Runs) (gs0 : List Place)
    (id : Usize) (π : Place) (W0 : eval.query.world.World)
    (heap0 : eval.heap.Heap) (ps0 : List Place) (raw : eval.outcome.Place) (first : eval.query.astep.ReadReps)
    (x : WTup (eval.heap.Heap × Option eval.query.astep.AResult × Option eval.outcome.Place)) :
    Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (reps : eval.query.astep.ReadReps) (out : Option eval.query.astep.AResult)
    (need : Option eval.outcome.Place) (gs : List Place) (Av : alloc.vec.Vec eval.outcome.Place),
    x = tup W (heap, out, need) ∧ (out.isSome ∨ need.isSome) ∧
    AskedStep P A N nodes w wid T id.val W0 heap0 ps0 { W with wanted := W0.wanted } heap ps ∧
    CellsSmall heap ∧ W.asked.val[id.val]? = some Av ∧
    List.Forall₂ (PlaceRep nodes heap) Av.val gs ∧ gs.Nodup ∧ (∀ ρ ∈ gs, Demands w π ρ) ∧
    gs0 <+: gs ∧ otherAsked w π gs = otherAsked w π gs0 ∧
    ReadSlots nodes W0.ctx w wid T (MayReadOwn w π) ps0 ps ∧
    (LeafW w π → ps = ps0) ∧
    FundReads P A N (fun C => RunReads C id raw W0 heap0 first W heap reps out need ∧ C.table reps) ∧
    RunStateL nodes P A N U heapB w wid T Da K SD rs0 gs0 π W0 W heap ps reps gs Av out need

theorem count_append_self (rs : Runs) (π : Place) (u : Nat) :
    ((rs ++ [(π, u)]).map Prod.fst).count π = (rs.map Prod.fst).count π + 1 := by
  simp [List.count_append]

/-- **Loop 1 of `World::astep` in the ledger**: each run of `abstract_step` opens a run of the
ledger at `π` and is charged its growth `Da π` and the objects it newly holds
(`AbstractStepSpecG`, `wl_bumpG`); the places it needed are
recalled with the runs kept. The runs at `π` stay within `U.mult π`: a run that ends `Err` asks for
at least one more place that `π` demands, no two equal, so the runs left drop by one. -/
theorem astep_loop1_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    (hP : w.ctx.prog = P) {Da : Place → Nat} {T : List Key}
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place}
    {Og : Place → List SObj} (hAS : QueryAStep.OwnStepSpecG nodes W0.ctx w A N Da Og)
    (hord : ReqOrdered W0.ctx)
    (hw0 : WfHeap nodes heap0) (hcs0 : CellsSmall heap0)
    (hreq : RequestRep heap0 W0.ctx.request w.ctx.req)
    {id : Usize} {π : Place} {p : eval.outcome.Place} (hid : ps0[id.val]? = some π)
    (hp : PlaceRep nodes heap0 p π) (hwt : W0.waiting.val[id.val]? = some true)
    (hreach : OutcomeReach.Reached w A π)
    {F : Finset Place} (hF : ∀ σ, RetryStop w π σ → σ ∈ F)
    (hUd : ∀ σ, MayReadOwn w π σ → σ ∈ U.places) (hπU : π ∈ U.activeRuns T) (hda : Da π ≤ U.dr π)
    (hOg : ∀ x ∈ Og π, x ∈ U.obj) {A0 : alloc.vec.Vec eval.outcome.Place} (hA0 : W0.asked.val[id.val]? = some A0)
    {gs0 : List Place} (hgs0 : List.Forall₂ (PlaceRep nodes heap0) A0.val gs0)
    (hgd0 : ∀ ρ ∈ gs0, Demands w π ρ) {reps0 : eval.query.astep.ReadReps}
    (hr0 : QuerySearch.ReadRepsRep nodes heap0 reps0 gs0 (recOf nodes W0 heap0 ps0))
    (hfin0 : ∀ ρ ∈ gs0, ∃ a, FinRec nodes W0 heap0 ps0 ρ a) {rs0 : Runs}
    (hl0 : WL nodes P A N U heapB w wid T rs0 W0 heap0 ps0)
    (initial : FundReads P A N (fun C => C.table reps0))
    (hcnt0 : (rs0.map Prod.fst).count π + ((F.card + otherAsked w π gs0) + 1 - gs0.length) ≤ U.mult π ∨
      ((QueryAStep.StepDone w) π gs0 ∧ (rs0.map Prod.fst).count π + 1 ≤ U.mult π))
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.astep_loop1 W0.ctx.program W0.ctx.annotations W0.ctx.tables
      W0.ctx.request W0.kind W0.rows_limit W0.depth_limit W0.table W0.canon W0.swaps W0.finished
      W0.waiting W0.asked W0.wanted W0.runs W0.gives W0.classes W0.reached W0.renamer W0.depths
      W0.globals W0.global_sets heap0 p id reps0 none none
      ⦃ Run1PostL nodes P A N U heapB w wid T Da (F.card + otherAsked w π gs0) (QueryAStep.StepDone w) rs0 gs0 id π W0 heap0 ps0 p reps0 ⦄ := by
  have hSle := Hcells_le_S (P := P) (A := A) (N := N)
  unfold eval.query.world.World.astep_loop1
  apply loop.spec_decr_nat
    (measure := runMeasure (F.card + otherAsked w π gs0) id)
    (inv := Run1InvL nodes P A N U heapB w wid T Da (F.card + otherAsked w π gs0) (QueryAStep.StepDone w) rs0 gs0 id π W0 heap0 ps0 p reps0)
  · rintro x ⟨W, heap, ps, reps, out, need, gs, Av, rfl, hS, hcs, hAv, hgs, hgnd, hgd, hpre, offset, origins, leafSlots, history, hst⟩
    dsimp only [tup]
    unfold eval.query.world.World.astep_loop1.body
    cases out with
    | some r =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨W, heap, ps, reps, some r, need, gs, Av, rfl, Or.inl rfl, hS, hcs, hAv, hgs, hgnd,
        hgd, hpre, offset, origins, leafSlots, history, hst⟩
    | none =>
    cases need with
    | some x =>
      simp only [core.option.Option.is_none, Option.isNone_some, Option.isNone_none, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨W, heap, ps, reps, none, some x, gs, Av, rfl, Or.inr rfl, hS, hcs, hAv, hgs, hgnd,
        hgd, hpre, offset, origins, leafSlots, history, hst⟩
    | none =>
    obtain ⟨hwW, hrr, hfin, rs, hl, hrf, hcnt, hsd⟩ := hst
    rw [with_wanted_self hwW] at hS
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, lift, bind_ok]
    have hnd : ps.Nodup := hS.rep.table.2.1
    have hgsK : gs.length ≤ F.card + otherAsked w π gs0 := by
      have count := ownAsked_bound (gs := gs) (eg := []) (by simpa using hgnd)
        (fun _ h => absurd h List.not_mem_nil) hF
      have split := asked_split w π gs
      omega
    have hid1 : ps[id.val]? = some π := getElem?_of_prefix hS.pre hid
    have hwt1 : W.waiting.val[id.val]? = some true := by
      obtain ⟨k, hk⟩ := hS.keeps.2.2.1
      rw [hk]; exact getElem?_append_of hwt
    have hp1 : PlaceRep nodes heap p π := placeRep_mono (nodesMono_refl nodes) hS.ext hp
    have hreq1 : RequestRep heap W.ctx.request w.ctx.req := by
      rw [hS.ctx]; exact gv_requestRep_ext hS.ext hreq
    have hord1 : ReqOrdered W.ctx := by rw [hS.ctx]; exact hord
    have hrep : ∀ ρ ∈ gs, ARec.Rep w ρ (recOf nodes W heap ps ρ) := by
      intro ρ hρ
      obtain ⟨a, ha⟩ := hfin ρ hρ
      obtain ⟨i, hi, hf⟩ := finRec_fin ha
      exact (finRec_of hS.rep hi hf).2
    -- a run opens at `π`
    have hlo := wl_open hl hπU (by rcases hcnt with h | h <;> omega)
    have hcells := wl_room_cellsG hlo hS.wf hf (show 0 + Da π ≤ U.dr π by omega)
      (univObjs_nodup U T) fun _ => mem_univObjs.mp
    rw [hcells_eq_ledgerB (A := A) (N := N) hP] at hcells
    have hBS : QueryAStep.ledgerB w A N ≤ S P A N := by
      rw [← hcells_eq_ledgerB hP]; exact hSle
    have hroomA : QueryAStep.ledgerB w A N + (alloc.vec.Vec.new eval.outcome.Place).val.length +
        Da π + 2 ≤ Usize.max := by
      have h0 : (alloc.vec.Vec.new eval.outcome.Place).val.length = 0 := rfl
      omega
    have hAS' : QueryAStep.OwnStepSpecG nodes W.ctx w A N Da Og := by
      rw [hS.ctx]; exact hAS
    step with with_call (hAS' heap W.depths W.depth_limit reps gs (recOf nodes W heap ps) p π
      (alloc.vec.Vec.new _) (univObjs U T) (fun x hx => mem_univObjs.mpr (Or.inl (hOg x hx))) hreq1 (wfRequest_of hord1 hreq1) hS.wf hcs hS.rep.depths
      hS.rep.depthLimit hrr hrep hgd hp1 hreach (by omega) hroomA)
      as ⟨r2, heap1, dt1, more, stepCall, dispatch, hP2, hG2, hEP, hDok, hDerr⟩
    rw [← hcells_eq_ledgerB hP] at dispatch
    have readsCap : gs.length ≤ Pid P A N :=
      (length_le_card hgnd (fun ρ mem => wl_places hl ρ (finRec_mem (hfin ρ mem).choose_spec))).trans hf.places
    obtain ⟨hcl, hml⟩ := hG2
    obtain ⟨hext, hwf1, hcs1, hdr1, hErr, hOk⟩ := hP2
    generalize runEq : core.num.Usize.saturating_add W.runs 1#usize = s1
    have hS1 := hS.trans ⟨aStpF_run hwf1 hext hS.rep s1 hdr1,.refl⟩
    have hgs1 : List.Forall₂ (PlaceRep nodes heap1) Av.val gs :=
      hgs.imp fun _ _ h => placeRep_mono (nodesMono_refl nodes) hext h
    -- the run is charged its growth
    have hl1 : WL nodes P A N U heapB w wid T (rs ++ [(π, 0 + Da π)])
        { W with runs := s1, depths := dt1 } heap1 ps :=
      wl_world (wl_bumpG hlo hext (univObjs_nodup U T) (fun _ => mem_univObjs.mp) hcl (by omega)) (worldRep_run (worldRep_mono hext hS.rep) s1 hdr1)
        rfl rfl rfl rfl rfl rfl
    have hmeas0 := runMeasure_run (F.card + otherAsked w π gs0) id (heap := heap) (reps := reps) hAv
    cases r2 with
    | Ok r3 =>
      obtain ⟨noMore, hok⟩ := hOk r3 rfl
      simp only
      rw [spec_ok]
      refine ⟨⟨{ W with runs := s1, depths := dt1 },
        heap1, ps, reps, some r3, none, gs, Av, rfl, ?_, hcs1, hAv, hgs1, hgnd, hgd, hpre, offset, origins, leafSlots, ?_, hwW, hok,
        fun ρ hρ => ?_, rs, 0 + Da π, by omega, hl1, runsFrom_open hrf _, hDok r3 rfl, hsd⟩, ?_⟩
      · exact ⟨aStpF_wanted hS1.toAStpF hwW,hS1.reads⟩
      · intro C fund
        obtain ⟨path,table⟩ := history C fund
        rw [← runEq]
        exact ⟨.finish path stepCall (fund.operator table dispatch readsCap stepCall (ledgerBytes hf hl1 hwf1 hcs1 fund.plan)) noMore (fund.places (by rw [noMore]; exact Nat.zero_le _)),table⟩
      · obtain ⟨a, i, rr, hi, hf, hr, hra⟩ := hfin ρ hρ
        exact ⟨a, i, rr, hi, hf, hr, recordRep_mono hext hra⟩
      · show runMeasure (F.card + otherAsked w π gs0) id (tup { W with runs := s1, depths := dt1 } (heap1, reps, some r3, none)) <
          runMeasure (F.card + otherAsked w π gs0) id (tup W (heap, reps, none, none))
        rw [runMeasure_out, hmeas0]
        omega
    | Err q =>
      obtain ⟨σ, σs, hqσ, hσs, own⟩ := hEP q rfl
      obtain ⟨σ', tl, σs', hqσ', hσ'gs, hmore, htl, hσs'gs, hnn⟩ := hErr q rfl
      have nonleaf : ¬ LeafW w π := fun leaf => leaf_noRead leaf (Record.mayReadOwn_mayRead (own _ List.mem_cons_self))
      have hnsd0 : ¬ (QueryAStep.StepDone w) π gs0 := fun h => hDerr q rfl (by rw [hsd h]; exact h)
      have hcnt' := hcnt.resolve_right fun h => hnsd0 h.1
      have hnew : (alloc.vec.Vec.new eval.outcome.Place).val = [] := rfl
      rw [hnew, List.nil_append] at hmore
      rw [hnew, List.length_nil, List.drop_zero, hmore] at hσs
      rw [hnew, List.length_nil] at hml
      have e1 : σ' = σ := placeRep_eq hqσ' hqσ
      subst e1
      have e2 : σs' = σs := forall₂_placeRep_fun htl hσs
      subst e2
      obtain ⟨n1, hn1, hn1v⟩ := vpush_ok (alloc.vec.Vec.new eval.outcome.Place) q (by
        rw [hnew]; simp only [List.length_nil]; omega)
      simp only [hn1, bind_ok]
      have hderef : more.deref.val = more.val := by simp [alloc.vec.Vec.deref]
      have hxroom : n1.val.length + more.deref.val.length ≤ Usize.max := by
        rw [hderef, hn1v, hnew]
        simp only [List.nil_append, List.length_singleton]
        have hml' : more.val.length ≤ 0 + Da π := hml
        omega
      step with with_call (extend_places_spec n1 more.deref hxroom) as ⟨needed1, extendCall, hneed1⟩
      rw [hderef, hn1v, hnew, List.nil_append] at hneed1
      have hns : List.Forall₂ (PlaceRep nodes heap1) needed1.val (σ' :: σs') := by
        rw [hneed1, hmore]; exact .cons hqσ htl
      have hnot : ∀ τ ∈ σ' :: σs', τ ∉ gs := by
        intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ
        · exact hσ'gs
        · exact hσs'gs τ hτ
      have hdem : ∀ τ ∈ σ' :: σs', Demands w π τ := fun τ mem =>
        .read (Record.mayReadOwn_mayRead (own τ mem))
      have hgnn : (gs ++ σ' :: σs').Nodup :=
        List.nodup_append.mpr ⟨hgnd, hnn, fun a ha b hb e => by subst e; exact hnot a hb ha⟩
      have offset' := (otherAsked_append gs own).trans offset
      have hgn : (gs ++ σ' :: σs').length ≤ F.card + otherAsked w π gs0 := by
        have count := ownAsked_bound (gs := gs ++ σ' :: σs') (eg := []) (by simpa using hgnn)
          (fun _ h => absurd h List.not_mem_nil) hF
        have split := asked_split w π (gs ++ σ' :: σs')
        omega
      have hfin1 : ∀ ρ ∈ gs, ∃ a, FinRec nodes { W with runs := s1, depths := dt1 } heap1 ps ρ a := by
        intro ρ hρ
        obtain ⟨a, ha⟩ := hfin ρ hρ
        exact ⟨a, (recOf_stable (keepsR_refl W) hext (List.prefix_refl _) hnd hnd ha).1⟩
      have hr1 : QuerySearch.ReadRepsRep nodes heap1 reps gs
          (recOf nodes { W with runs := s1, depths := dt1 } heap1 ps) :=
        readRepsRep_congr (QuerySearch.readRepsRep_mono hext hrr) fun ρ hρ => by
          obtain ⟨a, ha⟩ := hfin ρ hρ
          exact (recOf_stable (keepsR_refl W) hext (List.prefix_refl _) hnd hnd ha).2
      have cap : (gs ++ σ' :: σs').length ≤ Pid P A N := by
        refine (length_le_card hgnn ?_).trans hf.places
        intro ρ mem
        rcases List.mem_append.mp mem with old | new
        · exact wl_places hl ρ (finRec_mem (hfin ρ old).choose_spec)
        exact hUd ρ (own ρ new)
      refine spec_bind (astep_need_L E h64 hf hwe hwf1 hl1 hcs1 hid1 hwt1 hAv hgs1 hfin1 hr1 hns
        hnn hnot hdem (fun τ hτ => hUd τ (own τ hτ)) (fun C f => (history C f).2) cap hroom) ?_
      rintro _ ⟨W3, heap3, ps3, reps3, miss, oks, rfl, trace, hN, batch, hcs3, hl3, ⟨v, hv, hvv⟩, hsub, hrr3,
        hfin3, hcov, hmiss, hmlen⟩
      show (do
        let b2 ← alloc.vec.Vec.is_empty miss
        if b2 = true then
          ok (cont (tup W3 (heap3, reps3, (none : Option eval.query.astep.AResult),
            (none : Option eval.outcome.Place))))
        else _) ⦃ _ ⦄
      simp only [alloc.vec.Vec.is_empty, bind_ok]
      have hS3 := hS1.trans hN
      have hwant3 : W3.wanted = W0.wanted := hS3.keeps.2.2.2
      have hext3 : HeapExtends heap heap3 := heapExtends_trans hext hN.ext
      have hnd3 : ps3.Nodup := hN.rep.table.2.1
      have hlen1 : needed1.val.length = (σ' :: σs').length := hns.length_eq
      have hgs3 : List.Forall₂ (PlaceRep nodes heap3) v.val (gs ++ σ' :: σs') := by
        rw [hvv]
        exact List.rel_append (hgs.imp fun _ _ h => placeRep_mono (nodesMono_refl nodes) hext3 h)
          (hns.imp fun _ _ h => placeRep_mono (nodesMono_refl nodes) hN.ext h)
      have hgd3 : ∀ ρ ∈ gs ++ σ' :: σs', Demands w π ρ := by
        intro τ hτ
        rcases List.mem_append.mp hτ with hτ | hτ
        · exact hgd τ hτ
        · exact hdem τ hτ
      have origins3 : ReadSlots nodes W0.ctx w wid T (MayReadOwn w π) ps0 ps3 := by
        intro p mem
        rcases batch p mem with before | ⟨src,atSrc,dest⟩
        · exact origins p before
        · exact .inr ⟨src,own src atSrc,hS.ctx ▸ dest⟩
      have hvlen : v.val.length = gs.length + (σ' :: σs').length := by
        rw [hvv, List.length_append, hgs.length_eq, hlen1]
      have paidBatch : FundReads P A N (fun C => NeedBatch C id p W heap reps W3 heap3 reps3 miss) := by
        intro C fund
        have len : needed1.val.length ≤ Pid P A N := by rw [List.length_append] at cap; omega
        have eq : needed1.val = q :: more.val := hneed1
        refine ⟨q,heap1,dt1,more,n1,needed1,stepCall,
          fund.operator (history C fund).2 dispatch readsCap stepCall (ledgerBytes hf hl1 hwf1 hcs1 fund.plan),fund.places ?_,hn1,fund.places ?_,
          extendCall,eq,fund.places len,?_⟩
        · rw [eq,List.length_cons] at len; omega
        · rw [hn1v,hnew,List.nil_append,List.length_singleton]
          rw [eq,List.length_cons] at len; omega
        · unfold afterRun
          rw [runEq]
          exact (trace C fund).1
      by_cases hme : miss.val = []
      · have hz : alloc.vec.Vec.length miss = 0 := by simp [alloc.vec.Vec.length, hme]
        simp only [hz, decide_true, ↓reduceIte, spec_ok]
        have hoks : oks = σ' :: σs' := oks_eq hlen1 hnn hsub (by
          intro k p' τ hp' hτ; rw [← hme]; exact hcov k p' τ hp' hτ)
        subst hoks
        refine ⟨⟨W3, heap3, ps3, reps3, none, none, gs ++ σ' :: σs', v, rfl, ⟨aStpF_wanted hS3.toAStpF hwant3,hS3.reads⟩,
          hcs3, hv, hgs3, hgnn, hgd3, hpre.trans (List.prefix_append _ _), offset', origins3, (fun leaf => (nonleaf leaf).elim),
          (fun C f => ⟨.again (history C f).1 (paidBatch C f) hme,(trace C f).2⟩), hwant3, hrr3, hfin3,
          rs ++ [(π, 0 + Da π)], hl3,
          runsFrom_mono (runsFrom_open hrf _) (by
            have := hpre.length_le
            simp only [List.length_append, List.length_cons]; omega),
          Or.inl ?_, fun h => absurd h hnsd0⟩, ?_⟩
        · rw [count_append_self]
          simp only [List.length_append, List.length_cons] at hgn ⊢
          omega
        · show runMeasure (F.card + otherAsked w π gs0) id (tup W3 (heap3, reps3, none, none)) <
            runMeasure (F.card + otherAsked w π gs0) id (tup W (heap, reps, none, none))
          rw [runMeasure_run (F.card + otherAsked w π gs0) id hv, hmeas0, hvlen]
          have := hgs.length_eq
          simp only [List.length_append, List.length_cons] at hgn ⊢
          omega
      · obtain ⟨x0, rest, hxr⟩ : ∃ x0 rest, miss.val = x0 :: rest := by
          cases h : miss.val with
          | nil => exact absurd h hme
          | cons a l => exact ⟨a, l, rfl⟩
        have hnz : ¬ alloc.vec.Vec.length miss = 0 := by simp [alloc.vec.Vec.length, hxr]
        simp only [hnz, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [(vec_index_usize_eq_ok_iff _ _ _).mpr (show miss.val[(0#usize).val]? = some x0 by
          simp [hxr]), bind_ok]
        have hix : alloc.vec.Vec.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice eval.outcome.Place) miss
            { start := 1#usize } = ok (Slice.drop miss.slice 1#usize) := by
          simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
          split
          · rfl
          · rename_i hb
            exfalso
            apply hb
            show (1#usize).val ≤ miss.val.length
            simp [hxr]
        rw [hix, bind_ok]
        refine spec_bind (with_call (alloc.slice.Slice.to_vec_spec _ _ (fun x _ => rfl))) ?_
        intro v14 pair
        obtain ⟨tailCall,hv14⟩ := pair
        have hv14v : v14.val = rest := by
          have := congrArg Slice.val hv14
          show v14.slice.val = _
          rw [← this]
          simp
          show miss.val.tail = rest
          rw [hxr]; rfl
        rw [spec_ok]
        have hx0 : x0 ∈ miss.val := by rw [hxr]; exact List.mem_cons_self
        obtain ⟨τ0, hτ0, hr0', k0, hk0, hf0⟩ := hmiss x0 hx0
        refine ⟨⟨{ W3 with wanted := v14 }, heap3, ps3, reps3, none, some x0, gs ++ σ' :: σs', v,
          rfl, ⟨aStpF_rewanted hS3.toAStpF hwant3 v14,hS3.reads⟩, hcs3, hv, hgs3, hgnn, hgd3,
          hpre.trans (List.prefix_append _ _), offset', origins3, (fun leaf => (nonleaf leaf).elim), ?_,
          ⟨τ0, hr0', own τ0 hτ0, unfin_of hnd3 hk0 hf0⟩, ?_, ?_, ?_,
          rs ++ [(π, 0 + Da π)], wl_world hl3 (worldRep_wanted hN.rep v14) rfl rfl rfl rfl rfl rfl,
          runsFrom_mono (runsFrom_open hrf _) (by
            have := hpre.length_le
            simp only [List.length_append, List.length_cons]; omega), hnsd0⟩, ?_⟩
        · intro C fund
          have size : v14.val.length ≤ Pid P A N := by
            rw [hv14v]
            rw [hxr,List.length_cons] at hmlen
            rw [List.length_append] at cap
            omega
          exact ⟨.wait (history C fund).1 (paidBatch C fund) tailCall (by rw [hv14v,hxr])
            (fund.places size),(trace C fund).2⟩
        · intro y hy
          rw [hv14v] at hy
          obtain ⟨τ, hτ, hr, j, get, -⟩ := hmiss y (by rw [hxr]; exact List.mem_cons_of_mem _ hy)
          exact ⟨τ, hr, own τ hτ, List.mem_of_getElem? get⟩
        · change v14.val.length ≤ v.val.length
          rw [hv14v,hgs3.length_eq,List.length_append]
          rw [hxr,List.length_cons] at hmlen
          omega
        · intro p' hp'
          rw [hvv] at hp'
          rcases List.mem_append.mp hp' with hp' | hp'
          · obtain ⟨k, hk⟩ := List.getElem?_of_mem hp'
            obtain ⟨ρ, hρ, hr⟩ := Lists.forall₂_getElem?_left hgs hk
            obtain ⟨a, ha⟩ := hfin3 ρ (List.mem_append_left _ (List.mem_of_getElem? hρ))
            obtain ⟨i, hi, hfi⟩ := finRec_fin ha
            exact Or.inr ⟨ρ, i, placeRep_mono (nodesMono_refl nodes) hext3 hr, hi, hfi⟩
          · obtain ⟨k, hk⟩ := List.getElem?_of_mem hp'
            obtain ⟨τ, hτ, hr⟩ := Lists.forall₂_getElem?_left hns hk
            rcases hcov k p' τ hk hτ with hm | hm
            · left
              rw [hxr] at hm
              rw [hv14v]; exact hm
            · obtain ⟨a, ha⟩ := hfin3 τ (List.mem_append_right _ hm)
              obtain ⟨i, hi, hfi⟩ := finRec_fin ha
              exact Or.inr ⟨τ, i, placeRep_mono (nodesMono_refl nodes) hN.ext hr, hi, hfi⟩
        · show runMeasure (F.card + otherAsked w π gs0) id (tup { W3 with wanted := v14 } (heap3, reps3, none, some x0)) <
            runMeasure (F.card + otherAsked w π gs0) id (tup W (heap, reps, none, none))
          rw [runMeasure_need, hmeas0]
          omega
  · refine ⟨W0, heap0, ps0, reps0, none, none, gs0, A0, rfl, ?_, hcs0, hA0, hgs0,
      hr0.1.2.1, hgd0, List.prefix_refl _, rfl, (fun _ h => .inl h), (fun _ => rfl), (fun C f => ⟨.start (initial C f),initial C f⟩), rfl, hr0, hfin0, rs0, hl0,
      runsFrom_mono (runsFrom_refl π rs0 0) (Nat.zero_le _), hcnt0, fun _ => rfl⟩
    rw [with_wanted_self rfl]
    exact AskedStep.refl hw0 hl0.rep

/-! ## `World::astep` in the ledger -/

/-- **The places asked by `id` before and after a call**: for the places `gs0` asked in `W`, the
places `gs` asked in `W'` extend them and `Q gs0 gs` holds. -/
def AskedRuns (w : World) (π : Place) (nodes : List ir.program.Node) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (id : Nat) (W' : eval.query.world.World) (heap' : eval.heap.Heap)
    (Q : List Place → List Place → Prop) : Prop :=
  ∀ (v0 : alloc.vec.Vec eval.outcome.Place) (gs0 : List Place), W.asked.val[id]? = some v0 →
    List.Forall₂ (PlaceRep nodes heap) v0.val gs0 →
    ∃ (v : alloc.vec.Vec eval.outcome.Place) (gs : List Place), W'.asked.val[id]? = some v ∧
      List.Forall₂ (PlaceRep nodes heap') v.val gs ∧ gs0 <+: gs ∧
      otherAsked w π gs = otherAsked w π gs0 ∧ Q gs0 gs

/-- What `World::astep` gives in the ledger: `AStepWPost` with the world ledger for the bound on
the load; after a result, the last run of the ledger is at `π` and made at most `Da π` cells. -/
abbrev AStepWPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key)
    (Da : Place → Nat) (SD : Place → List Place → Prop) (rs0 : Runs) (π : Place)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (raw : eval.outcome.Place) (r : core.result.Result eval.query.astep.AResult eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap) : Prop :=
  ∃ (id : Nat) (ps' : List Place), ps'[id]? = some π ∧
    FundReads P A N (fun C => StepReads C W heap raw r) ∧ ReadSlots nodes W.ctx w wid T (MayReadOwn w π) ps ps' ∧ (LeafW w π → ps' = ps) ∧
    AskedStep P A N nodes w wid T id W heap ps { r.2.1 with wanted := W.wanted } r.2.2 ps' ∧
    CellsSmall r.2.2 ∧
    match r.1 with
    | .Ok res => r.2.1.wanted = W.wanted ∧ QueryAStep.AStepOk nodes w π r.2.2 res ∧
        (∀ v : alloc.vec.Vec eval.outcome.Place, r.2.1.asked.val[id]? = some v →
          AllFin nodes r.2.2 r.2.1 ps' v.val) ∧
        ∃ rs u, u ≤ Da π ∧ WL nodes P A N U heapB w wid T (rs ++ [(π, u)]) r.2.1 r.2.2 ps' ∧
          AskedRuns w π nodes W heap id r.2.1 r.2.2 fun gs0 gs => AStepRunsOk SD π rs0 gs0 gs (rs ++ [(π, u)])
    | .Err x => (∃ σ, PlaceRep nodes r.2.2 x σ ∧ MayReadOwn w π σ ∧ Unfin r.2.1 ps' σ) ∧
        (∀ y ∈ r.2.1.wanted.val, ∃ σ', PlaceRep nodes r.2.2 y σ' ∧ MayReadOwn w π σ' ∧ σ' ∈ ps') ∧
        (∀ v : alloc.vec.Vec eval.outcome.Place, r.2.1.asked.val[id]? = some v →
          r.2.1.wanted.val.length ≤ v.val.length ∧ FinOr nodes r.2.2 r.2.1 ps' v.val (x :: r.2.1.wanted.val)) ∧
        ∃ rs, WL nodes P A N U heapB w wid T rs r.2.1 r.2.2 ps' ∧
          AskedRuns w π nodes W heap id r.2.1 r.2.2 fun gs0 gs => AStepRunsErr SD π rs0 gs0 gs rs

/-- **`World::astep` in the ledger** (`astep_spec` with the world ledger): the sets of the places
earlier runs needed, then runs of `abstract_step`, each a run of the ledger at `π` charged `Da π`
(`AbstractStepSpecG`), as many as `RunsLeft` allows. -/
theorem astep_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    (hP : w.ctx.prog = P) {Da : Place → Nat} {T : List Key} {rs : Runs}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {Og : Place → List SObj} (hAS : QueryAStep.OwnStepSpecG nodes W.ctx w A N Da Og)
    (hord : ReqOrdered W.ctx)
    (hw : WfHeap nodes heap) (h : WL nodes P A N U heapB w wid T rs W heap ps)
    (hcs : CellsSmall heap) (hreq : RequestRep heap W.ctx.request w.ctx.req)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hπ : π ∈ ps)
    (hwt : ∀ i : Nat, ps[i]? = some π → W.waiting.val[i]? = some true)
    (hfa : ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), ps[i]? = some π →
      W.asked.val[i]? = some v → AllFin nodes heap W ps v.val)
    (hreach : OutcomeReach.Reached w A π)
    {F : Finset Place} (hF : ∀ σ, RetryStop w π σ → σ ∈ F)
    (hUd : ∀ σ, MayReadOwn w π σ → σ ∈ U.places) (hπU : π ∈ U.activeRuns T) (hda : Da π ≤ U.dr π)
    (hOg : ∀ x ∈ Og π, x ∈ U.obj) (hrun : RunsLeftD w nodes U F (QueryAStep.StepDone w) π W heap ps rs) (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.astep W heap p
      ⦃ AStepWPostL nodes P A N U heapB w wid T Da (QueryAStep.StepDone w) rs π W heap ps p ⦄ := by
  have hnd : ps.Nodup := h.rep.table.2.1
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hπ
  have hjl : j < ps.length := (List.getElem?_eq_some_iff.mp hj).1
  unfold eval.query.world.World.astep
  step with with_call (id_hit_L hf hwe hw h hp (wl_places h π hπ) (by omega)) as ⟨id, W1, lookup, ps1, hit, hS1, hid1, hl1⟩
  have hA1 : AskedStep P A N nodes w wid T id.val W heap ps W1 heap ps1 := AskedStep.of_stpF hS1
  have hnd1 : ps1.Nodup := hA1.rep.table.2.1
  have hj1 : ps1[j]? = some π := getElem?_of_prefix hA1.pre hj
  have hidj : id.val = j := by
    have hl : id.val < ps1.length := (List.getElem?_eq_some_iff.mp hid1).1
    exact (List.Nodup.getElem?_inj hl hnd1).mp (hid1.trans hj1.symm)
  subst hidj
  have hwt1 : W1.waiting.val[id.val]? = some true := by
    obtain ⟨k, hk⟩ := hA1.keeps.2.2.1
    rw [hk]; exact getElem?_append_of (hwt _ hj)
  obtain ⟨A0, hA⟩ : ∃ A0, W.asked.val[id.val]? = some A0 :=
    ⟨_, List.getElem?_eq_getElem (by rw [h.rep.askedLen]; exact hjl)⟩
  have hA' : W1.asked.val[id.val]? = some A0 := hS1.1.keeps.1.2 id.val A0 trivial hA
  have hfin1 : AllFin nodes heap W1 ps1 A0.val :=
    allFin_mono (heapExtends_refl _) hA1.pre hA1.keeps.1 (hfa _ A0 hj hA)
  obtain ⟨gs, hgs, hgd⟩ := exists_forall₂_placeRep (Q := Demands w π)
    (hA1.rep.askedDem id.val π A0 hid1 hA')
  have hgnd : gs.Nodup := forall₂_placeRep_nodup hwe hw hgs (hA1.rep.askedNodup _ _ hA')
  have hcnt := hrun _ A0 gs hj hA hgs
  step with with_call (readReps_new_spec (nodes := nodes) (heap := heap) (recOf nodes W1 heap ps1))
    as ⟨reps, fresh, hr⟩
  rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hA', bind_ok]
  refine spec_bind (with_call (alloc.slice.Slice.to_vec_spec _ _ (fun x _ => rfl))) ?_
  rintro asked ⟨copy,hasked⟩
  have haskv : asked.val = A0.val := by
    have := congrArg Slice.val hasked
    show asked.slice.val = _
    rw [← this]
    simp [alloc.vec.Vec.deref]
  have hgsA : List.Forall₂ (PlaceRep nodes heap) asked.val gs := by rw [haskv]; exact hgs
  refine spec_bind (astep_loop0_L E h64 hf hwe hA1.wf hl1 hcs hgsA hgnd
    (by rw [haskv]; exact hfin1) fresh hr hroom) ?_
  rintro _ ⟨W2, heap2, ps2, reps2, rfl, replay, hS2, empty, hcs2, hl2, hrr2, hfin2, -⟩
  have hA2 : AskedStep P A N nodes w wid T id.val W1 heap ps1 W2 heap2 ps2 := AskedStep.of_stpF hS2
  have hctx2 : W2.ctx = W.ctx := hA2.ctx.trans hA1.ctx
  have hAS2 : QueryAStep.OwnStepSpecG nodes W2.ctx w A N Da Og := by rw [hctx2]; exact hAS
  have hord2 : ReqOrdered W2.ctx := by rw [hctx2]; exact hord
  have hreq2 : RequestRep heap2 W2.ctx.request w.ctx.req := by
    rw [hctx2]; exact gv_requestRep_ext hA2.ext hreq
  have hwt2 : W2.waiting.val[id.val]? = some true := by
    obtain ⟨k, hk⟩ := hA2.keeps.2.2.1
    rw [hk]; exact getElem?_append_of hwt1
  have hask2 : W2.asked.val[id.val]? = some A0 := hS2.1.keeps.1.2 id.val A0 trivial hA'
  refine spec_bind (astep_loop1_L E h64 hf hwe hP hAS2 hord2 hA2.wf hcs2 hreq2
    (getElem?_of_prefix hA2.pre hid1) (placeRep_mono (nodesMono_refl nodes) hA2.ext hp) hwt2 hreach
    hF hUd hπU hda hOg hask2 (hgs.imp fun _ _ h => placeRep_mono (nodesMono_refl nodes) hA2.ext h) hgd
    hrr2 hfin2 hl2 (fun C f => (replay C f).2) hcnt hroom) ?_
  rintro _ ⟨W3, heap3, ps3, reps3, out, need, gs3, Av, rfl, hdone, hA3, hcs3, hAv, hgs3, hgnd3,
    hgd3, hpre3, offset, readSlots, lastSlots, trace, hst⟩
  have cap : asked.val.length ≤ Pid P A N := by
    rw [hgsA.length_eq]
    exact (length_le_card hgnd (fun ρ mem => wl_places hl2 ρ
      (finRec_mem (hfin2 ρ mem).choose_spec))).trans hf.places
  have same := empty.trans (hit hπ)
  have origins : ReadSlots nodes W.ctx w wid T (MayReadOwn w π) ps ps3 := by
    rwa [same,hctx2] at readSlots
  have leafSlots (leaf : LeafW w π) : ps3 = ps := (lastSlots leaf).trans same
  have hAR : ∀ Q : List Place → List Place → Prop, Q gs gs3 →
      AskedRuns w π nodes W heap id.val W3 heap3 Q := by
    intro Q hQ v0 gs0 hv0 hg0
    rw [hA] at hv0
    cases hv0
    have e := forall₂_placeRep_fun hgs hg0
    subst e
    exact ⟨Av, gs3, hAv, hgs3, hpre3, offset, hQ⟩
  have hc := (hA1.trans hA2).trans hA3
  have hw2 : W2.wanted = W.wanted := (hA1.trans hA2).keeps.2.2.2
  rw [hw2] at hc
  have hpid : ps3[id.val]? = some π :=
    getElem?_of_prefix hA3.pre (getElem?_of_prefix hA2.pre hid1)
  have herr : ∀ x : eval.outcome.Place, need = some x →
      RunStateL nodes P A N U heapB w wid T Da (F.card + otherAsked w π gs) (QueryAStep.StepDone w) rs gs π W2 W3 heap3 ps3 reps3 gs3 Av none
        (some x) →
      (ok (core.result.Result.Err x, W3, heap3) : Result _)
        ⦃ AStepWPostL nodes P A N U heapB w wid T Da (QueryAStep.StepDone w) rs π W heap ps p ⦄ := by
    intro x eq hst
    obtain ⟨hσ, hwd, size, hfo, rs', hl, hre⟩ := hst
    rw [spec_ok]
    refine ⟨id.val, ps3, hpid, ?_, origins, leafSlots, hc, hcs3, hσ, hwd, fun v hv => ?_, rs', hl, hAR _ hre⟩
    · intro C fund
      exact ⟨id,W1,reps,A0,asked,W2,heap2,reps2,reps3,out,need,lookup,fresh,hA',copy,haskv,
        fund.places cap,(replay C fund).1,(trace C fund).1,eq⟩
    rw [hAv] at hv
    cases hv
    exact ⟨size,hfo⟩
  cases need with
  | none =>
    cases out with
    | none => simp at hdone
    | some r =>
      obtain ⟨hwant, hok, hfin3, rs', u', hu', hl, hro⟩ := hst
      show (ok (core.result.Result.Ok r, W3, heap3) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      refine ⟨id.val, ps3, hpid, ?_, origins, leafSlots, hc, hcs3, hwant.trans hw2, hok, fun v hv => ?_, rs', u', hu', hl,
        hAR _ hro⟩
      · intro C fund
        exact ⟨id,W1,reps,A0,asked,W2,heap2,reps2,reps3,some r,none,lookup,fresh,hA',copy,haskv,
          fund.places cap,(replay C fund).1,(trace C fund).1,rfl,rfl⟩
      rw [hAv] at hv
      cases hv
      intro q hq
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hq
      obtain ⟨ρ, hρ, hr⟩ := Lists.forall₂_getElem?_left hgs3 hk
      obtain ⟨a, ha⟩ := hfin3 ρ (List.mem_of_getElem? hρ)
      obtain ⟨i, hi, hfi⟩ := finRec_fin ha
      exact ⟨ρ, i, hr, hi, hfi⟩
  | some x =>
    show (ok (core.result.Result.Err x, W3, heap3) : Result _) ⦃ _ ⦄
    cases out with
    | none => exact herr x rfl hst
    | some r => exact herr x rfl hst

/-! ## `compute_loop` in the ledger -/

/-- The invariant of `compute_loop` in the ledger: `CLoopInv` with the world ledger at the runs
`rs` (`World::id` interns no cell). -/
def CLoopInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (rds : List Place) (v : ReadVec) (first : eval.query.table.IdSet)
    (x : eval.query.world.World × eval.query.table.IdSet × Usize) : Prop :=
  x.2.2.val ≤ rds.length ∧
    FundReads P A N (fun C => ComputeIds C W v first x.2.2.val x.1 x.2.1 ∧ C.ids x.2.1) ∧
    ∃ ps', (∀ p ∈ ps', p ∈ ps ∨ (p ∈ rds ∧ InternAt nodes W.ctx w wid T p)) ∧ (rds = [] → ps' = ps) ∧ ReadStep P A N nodes w wid T W heap ps x.1 heap ps' ∧
    PlacesOf ps' x.2.1 (· ∈ rds.take x.2.2.val) ∧ WL nodes P A N U heapB w wid T rs x.1 heap ps'

/-- The post of `compute_loop` in the ledger. -/
def CLoopPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (rds : List Place) (v : ReadVec) (first : eval.query.table.IdSet)
    (r : ir.program.Program × ir.annotations.Annotations × eval.context.Tables ×
      eval.request.Request × eval.query.world.Kind × Usize × Usize ×
      eval.query.table.PlaceTable × alloc.vec.Vec (Option Usize) ×
      alloc.vec.Vec (alloc.vec.Vec eval.query.canon.Swap) × alloc.vec.Vec Bool ×
      alloc.vec.Vec Bool × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      alloc.vec.Vec eval.outcome.Place × Usize × Usize × eval.table.KeyTable ×
      eval.table.KeyTable × eval.query.canon.Renamer × eval.query.table.DepthTable ×
      eval.table.KeyTable × alloc.vec.Vec eval.query.world.Globals × eval.query.table.IdSet) :
    Prop :=
  ∃ W' reads', r = worldFields W' reads' ∧
    FundReads P A N (fun C => ComputeIds C W v first v.val.length W' reads') ∧
    ∃ ps', (∀ p ∈ ps', p ∈ ps ∨ (p ∈ rds ∧ InternAt nodes W.ctx w wid T p)) ∧ (rds = [] → ps' = ps) ∧ ReadStep P A N nodes w wid T W heap ps W' heap ps' ∧
    PlacesOf ps' reads' (· ∈ rds) ∧ WL nodes P A N U heapB w wid T rs W' heap ps'

/-- **`compute_loop` in the ledger**: the id of each read of the abstract step inserted into the
set of reads; the runs are kept. -/
theorem compute_loop_L {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {T : List Key} {rs : Runs} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hw : WfHeap nodes heap)
    (h : WL nodes P A N U heapB w wid T rs W heap ps) {v : alloc.vec.Vec eval.outcome.Place}
    {rds : List Place} (hv : List.Forall₂ (PlaceRep nodes heap) v.val rds)
    (hU : ∀ σ ∈ rds, σ ∈ U.places) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    {reads : eval.query.table.IdSet} (new : eval.query.table.IdSet.new = ok reads) (hr : IdSetRep reads []) :
    eval.query.world.World.compute_loop W v reads 0#usize
      ⦃ CLoopPostL nodes P A N U heapB w wid T rs W heap ps rds v reads ⦄ := by
  have hvl : v.val.length = rds.length := hv.length_eq
  unfold eval.query.world.World.compute_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.World × eval.query.table.IdSet × Usize) =>
      rds.length - q.2.2.val)
    (inv := CLoopInvL nodes P A N U heapB w wid T rs W heap ps rds v reads)
  · rintro ⟨Wk, rk, i⟩ ⟨hi, path, ps', prior, empty, hS, hP, hl⟩
    dsimp only at hi hS hP hl ⊢
    unfold eval.query.world.World.compute_loop.body
    simp only [alloc.vec.Vec.len]
    split_ifs with hlt
    · have hil : i.val < rds.length := by scalar_tac
      step as ⟨p, hp⟩
      have hpρ : PlaceRep nodes heap p rds[i.val] := by
        have := (List.forall₂_iff_get.mp hv).2 i.val (by omega) hil
        simpa [hp] using this
      have hwk := hS.1.wf
      obtain ⟨⟨id,W2⟩,lookup,ps2,change,hS2,hid,hl2⟩ := spec_imp_exists
        (id_slots_L hf hwe hwk hl hpρ (hU _ (List.getElem_mem hil)) (by omega))
      simp only [lookup,bind_ok,Std.uncurry_apply_pair]
      have cover (p : Place) (mem : p ∈ ps2) : p ∈ ps ∨ (p ∈ rds ∧ InternAt nodes W.ctx w wid T p) := by
        rcases change with rfl | ⟨fresh,rfl⟩
        · exact prior p mem
        · rcases List.mem_append.mp mem with old | new
          · exact prior p old
          · cases List.mem_singleton.mp new
            exact .inr ⟨List.getElem_mem hil,Wk,heap,ps',_,id,W2,hS.1.ctx,hl.rep,hpρ,
              lookup,fresh,hid,hl2.rep⟩
      have hpre := hS2.1.pre
      have hl2' : ps2.length ≤ S P A N := by
        have := wl_load hl2 hwk hf
        unfold wlR at this
        omega
      step with with_call (placesOf_insert (placesOf_mono hpre hP) hid (by omega)) as ⟨b, r2, insert, hr2⟩
      step as ⟨i3, hi3⟩
      refine ⟨⟨by scalar_tac, ?_, ps2, cover, (fun eq => by simp [eq] at hil), hS.trans hS2, ?_, hl2⟩, by scalar_tac⟩
      · intro C fund
        obtain ⟨prev,paid⟩ := path C fund
        have led := hl2.choose_spec.ledger
        have next := fund.insert paid insert hr2 ((length_le_card led.psNodup led.places).trans hf.places)
        have slot : v.val[i.val]? = some p := by
          rw [List.getElem?_eq_getElem (by omega)]
          simp [hp]
        change ComputeIds C W v reads i3.val W2 r2 ∧ C.ids r2
        rw [hi3]
        exact ⟨.next prev slot lookup insert next,next⟩
      refine placesOf_iff hr2 fun ρ => ?_
      rw [hi3, List.take_add_one, List.getElem?_eq_getElem hil, Option.toList_some]
      simp only [List.mem_append, List.mem_singleton]
    · simp only [spec_ok]
      have he : i.val = rds.length := by scalar_tac
      rw [he, List.take_length] at hP
      exact ⟨Wk, rk, rfl, fun C f => by rw [hvl,← he]; exact (path C f).1, ps', prior, empty, hS, hP, hl⟩
  · exact ⟨by simp, fun C f => ⟨.start (f.empty new),f.empty new⟩, ps, (fun _ h => .inl h), (fun _ => rfl), ReadStep.refl hw h.rep,
      placesOf_iff (placesOf_nil hr) (fun σ => by simp), h⟩

end Lemma.Link.QueryWorld
