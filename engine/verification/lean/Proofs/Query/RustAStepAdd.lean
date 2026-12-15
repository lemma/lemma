module

public import Proofs.Query.RustAStepCount
public import Proofs.Query.RustAStepDet
public import Proofs.Query.RustAStepRealTree
public import Proofs.Query.RustSearchGivenObjs

/-! sl-run-3: **`abstract_step` in the additive room** (decision A of sl-run-2). One run of
`abstract_step` at `π` grows the heap and `more` by at most `Dr π` (`AStepGrow`), with the heap
within the ledger bound `B = H0 + Hq` of the plan (`heap.cells + Dr π ≤ B`) and the room
`B + |more| + Dr π + 2 ≤ Usize.max`. `AbstractStepSpecA` is the new form of `AbstractStepSpec`
(RustWorldRulesPrem.lean, RD's area): `Grows ga` and the `ga` room are gone.

- `aStepEnv_of`: the facts of the world that every rule uses (`AStepEnv`), from the hypotheses of
  `AbstractStepSpecA` and the facts of the context (`CtxFacts` of QueryClose.lean, field by field).
-/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.Demand Lemma.Link.QuerySearch

/-- The ledger bound of the plan at `N`: the query's heap cells `H0 + Hq` (`Program.queryRoom`). -/
noncomputable abbrev ledgerB (w : World) (A : Annotations) (N : Nat) : Nat :=
  Room.H0 w.ctx.prog A N + Room.Hq w.ctx.prog A N

/-- **`abstract_step` in the additive room** (the new form of `AbstractStepSpec`). The hypotheses
are those of `AbstractStepSpec` without the `ga` room, with `WfRequest` of the heap (the caller has
it by `wfRequest_of`), the heap within the ledger bound less the growth of this run
(`heap.cells + Dr π ≤ B`, what `KeyedPlan`/`LookupPlan` ask), and the room
`B + |more| + Dr π + 2 ≤ Usize.max`. The post: `AStepPost`, the growth `AStepGrow` by `Dr π`,
the post of an error `AStepErrPost`, and the determinism of the step (sl-run-9): `Ok` gives
`StepDone w π gs`, `Err` gives `¬ StepDone w π gs`. -/
def AbstractStepSpecA (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (N : Nat) (Dr : Place → Nat) : Prop :=
  ∀ (heap : eval.heap.Heap) (depths : eval.query.table.DepthTable) (limit : Usize)
    (reps : eval.query.astep.ReadReps) (gs : List Place) (R : Place → ARec)
    (p : eval.outcome.Place) (π : Place) (more : alloc.vec.Vec eval.outcome.Place),
    RequestRep heap ctx.request w.ctx.req → WfRequest heap ctx.request → WfHeap nodes heap →
    CellsSmall heap → DepthRep nodes heap depths → limit.val = w.depthLimit →
    QuerySearch.ReadRepsRep nodes heap reps gs R → (∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) →
    (∀ ρ ∈ gs, Demands w π ρ) → PlaceRep nodes heap p π → OutcomeReach.Reached w A π →
    heap.cells.val.length + Dr π ≤ ledgerB w A N →
    ledgerB w A N + more.val.length + Dr π + 2 ≤ Usize.max →
    eval.query.astep.abstract_step ctx heap depths limit reps p more ⦃ r =>
      AStepPost nodes w gs π heap more r ∧ AStepGrow heap more (Dr π) r ∧
      (∀ q, r.1 = .Err q → AStepErrPost nodes w π r.2.1 more r.2.2.2 q) ∧
      (∀ x, r.1 = .Ok x → StepDone w π gs) ∧ (∀ q, r.1 = .Err q → ¬ StepDone w π gs) ⦄

/-- **`abstract_step` in the additive room, against objects** (sl-run-18, the Grow form of
`AbstractStepSpecA`). `Og π` are the objects a run at `π` is charged against besides `Dr π`: for
every list `S` that holds them, with the heap, `Dr π` and the objects of `S` the heap does not
hold within the ledger bound (`heap.cells + Dr π + unheld heap S ≤ B`), the run adds at most
`Dr π` cells besides the objects of `S` it did not hold before (`AStepGrowS`, `Grow`), and at most
`Dr π` places to `more`. The other conjuncts are those of `AbstractStepSpecA`. -/
def AbstractStepSpecG (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (N : Nat) (Dr : Place → Nat) (Og : Place → List RoomLedger.SObj) : Prop :=
  ∀ (heap : eval.heap.Heap) (depths : eval.query.table.DepthTable) (limit : Usize)
    (reps : eval.query.astep.ReadReps) (gs : List Place) (R : Place → ARec)
    (p : eval.outcome.Place) (π : Place) (more : alloc.vec.Vec eval.outcome.Place)
    (S : List RoomLedger.SObj), (∀ x ∈ Og π, x ∈ S) →
    RequestRep heap ctx.request w.ctx.req → WfRequest heap ctx.request → WfHeap nodes heap →
    CellsSmall heap → DepthRep nodes heap depths → limit.val = w.depthLimit →
    QuerySearch.ReadRepsRep nodes heap reps gs R → (∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) →
    (∀ ρ ∈ gs, Demands w π ρ) → PlaceRep nodes heap p π → OutcomeReach.Reached w A π →
    heap.cells.val.length + Dr π + unheld nodes heap S ≤ ledgerB w A N →
    ledgerB w A N + more.val.length + Dr π + 2 ≤ Usize.max →
    eval.query.astep.abstract_step ctx heap depths limit reps p more ⦃ r =>
      AStepPost nodes w gs π heap more r ∧ AStepGrowS nodes S heap more (Dr π) r ∧
      (∀ q, r.1 = .Err q → AStepErrPost nodes w π r.2.1 more r.2.2.2 q) ∧
      (∀ x, r.1 = .Ok x → StepDone w π gs) ∧ (∀ q, r.1 = .Err q → ¬ StepDone w π gs) ⦄

/-- **The absolute form from the Grow form**: charging the objects `Og π` as cells,
`AbstractStepSpecG` at `Dr` gives `AbstractStepSpecA` at `Dr π + |Og π|` (`S := Og π`, whose
objects not held are at most `|Og π|`). -/
theorem abstractStepSpecA_of_G {nodes : List ir.program.Node} {ctx : eval.context.Ctx}
    {w : World} {A : Annotations} {N : Nat} {Dr : Place → Nat} {Og : Place → List RoomLedger.SObj}
    (h : AbstractStepSpecG nodes ctx w A N Dr Og) :
    AbstractStepSpecA nodes ctx w A N (fun π => Dr π + (Og π).length) := by
  intro heap depths limit reps gs R p π more hrq hwr hw hcs hD hlimit hrr hA hd hp hre hB hroom
  have hu := unheld_le_length nodes heap (Og π)
  have hB' : heap.cells.val.length + (Dr π + (Og π).length) ≤ ledgerB w A N := hB
  have hroom' : ledgerB w A N + more.val.length + (Dr π + (Og π).length) + 2 ≤ Usize.max := hroom
  refine spec_mono (h heap depths limit reps gs R p π more (Og π) (fun _ hx => hx) hrq hwr hw hcs
    hD hlimit hrr hA hd hp hre (by omega) (by omega)) ?_
  rintro r ⟨h1, ⟨hG, hm⟩, h3, h4, h5⟩
  have := grow_len_unheld hG
  refine ⟨h1, ⟨?_, ?_⟩, h3, h4, h5⟩
  · show r.2.1.cells.val.length ≤ heap.cells.val.length + (Dr π + (Og π).length); omega
  · show r.2.2.2.val.length ≤ more.val.length + (Dr π + (Og π).length); omega

/-- The facts of the context of the Rust that do not depend on the heap (`CtxFacts` of
QueryClose.lean but the order of the request, which `WfRequest` carries). -/
structure AStepCtx (ctx : eval.context.Ctx) (w : World) : Prop where
  prog : ProgramRep ctx.program w.ctx.prog
  ann : AnnRep ctx.annotations w.ctx.prog w.ctx.ann
  wfProg : WfProgram ctx.program
  wfAnn : WfAnnotations ctx.annotations
  tables : TablesRep ctx.program ctx.annotations ctx.tables
  repr : w.ctx.Representable
  δ : w.ctx.δ = δRust

/-- A reached place is in the world of a query, with its setup. -/
theorem reached_setup {w : World} {A : Annotations} {π : Place} (h : OutcomeReach.Reached w A π) :
    ∃ (c : Ctx) (L : Limits), Setup c A L ∧ (w = c.widening A L ∨ w = c.accepting A L) := by
  obtain ⟨c, L, -, -, hS, hw, -⟩ := h
  exact ⟨c, L, hS, hw⟩

/-- The typed world of a reached place. -/
theorem reached_hyp {w : World} {A : Annotations} {π : Place} (h : OutcomeReach.Reached w A π) :
    ∃ L : Limits, TS.Hyp w A L ∧ Demand.Env w A L ∧ QWorld w A := by
  obtain ⟨c, L, hS, rfl | rfl⟩ := reached_setup h
  · exact ⟨L, TS.hyp_widening hS _, Demand.env_widening hS, qWorld_widening hS⟩
  · exact ⟨L, TS.hyp_accepting hS _, Demand.env_accepting hS, qWorld_accepting hS⟩

/-- The annotations of the world of a reached place are `A`. -/
theorem reached_ann {w : World} {A : Annotations} {π : Place} (h : OutcomeReach.Reached w A π) :
    w.ctx.ann = A := by
  obtain ⟨c, L, hS, rfl | rfl⟩ := reached_setup h
  · exact hS.ann
  · exact hS.ann

/-- **The objects a run at `π` is charged against** (sl-run-19): those of a supplied `given` at
`π`, read at the world's memo (`QuerySearch.worldMemo`), which depends on the world only; none
away from a `given`, at a `given` an argument binds, or where the request supplies nothing. -/
noncomputable def givenOg (w : World) (π : Place) : List RoomLedger.SObj :=
  GrowObjs.given w.ctx (QuerySearch.worldMemo w) π

/-- **The objects of a `given` at every node of the search at a reached place are in `givenOg`**
(sl-run-19, the former field `SearchStatic.hOb`): the memo of every node is below the world's memo
(`nodeMemo_le_world`), and the objects are monotone in the memo (`growObjs_given_mono`). In the
world of `must` the request supplies nothing, so there are no objects. -/
theorem searchStatic_hOb {w : World} {A : Annotations} {π : Place}
    (hre : OutcomeReach.Reached w A π) (hel : ¬ π.IsElement) (R : Place → ARec) (gs : List Place)
    (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hd : ∀ ρ ∈ gs, Demands w π ρ) (fs : List LFrame)
    (hfs : Reach (SK w.ctx R gs (modeOf π.expr) π) fs) :
    ∀ x ∈ GrowObjs.given w.ctx (Memo.ofEntries (nodeEntries [] fs)) π, x ∈ givenOg w π := by
  intro x hx
  obtain ⟨Φ, e⟩ := π
  obtain ⟨l, fb, rfl⟩ : ∃ l fb, e = .given l fb := by
    cases e <;> simp [GrowObjs.given] at hx
    exact ⟨_, _, rfl⟩
  cases hb : Φ.instance.argument l with
  | some t => simp [GrowObjs.given, hb] at hx
  | none =>
    cases hr : w.ctx.req (Φ.instance.path ++ [.label l]) with
    | none =>
      simp only [GrowObjs.given, hb, RoomCount.reqObjs, hr] at hx
      split at hx <;> simp at hx
    | some rv =>
      obtain ⟨c, L, hS, hw⟩ := reached_setup hre
      obtain ⟨L', H, -, hW⟩ := reached_hyp hre
      have hg : ∀ ρ ∈ gs, GoodP w A ρ := fun ρ hρ =>
        OutcomeReach.reached_good (OutcomeReach.reached_demand hre (hd ρ hρ))
      have hTot := searchTotal_searched H (qWorld_rowsFixed hW) hA hg
        (OutcomeReach.reached_good hre) hel (show Searched (.given l fb) from trivial)
      rcases hw with rfl | rfl
      · have hS' : Setup (c.widening A L).ctx (c.widening A L).ctx.ann L := by
          show Setup c c.ann L
          rw [hS.ann]
          exact hS
        exact QuerySearch.given_objs_world (pinW_widening hS) hS' hb hr hA hg hTot hfs x hx
      · simp [Ctx.accepting, Ctx.acceptingCh] at hr

/-- **`AStepEnv` from the hypotheses of `AbstractStepSpecA`**: the world of a query and its typed
form from the reached place, the reps of the context from `AStepCtx` and the heap, the places
given good (each demanded by a reached place), and the rooms of the heap and of the reps from the
ledger bound of a plan whose room is within `roomCap` (`H0 + Hq ≤ 2^55`). -/
theorem aStepEnv_of {w : World} {A : Annotations} {N : Nat} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {reps : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec} {π : Place}
    (F : AStepCtx ctx w) (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap)
    (hrq : RequestRep heap ctx.request w.ctx.req) (hwr : WfRequest heap ctx.request)
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    (hD : DepthRep ctx.program.exprs.nodes.val heap depths) (hlimit : limit.val = w.depthLimit)
    (hrr : QuerySearch.ReadRepsRep ctx.program.exprs.nodes.val heap reps gs R)
    (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hd : ∀ ρ ∈ gs, Demands w π ρ)
    (hre : OutcomeReach.Reached w A π) (hB : heap.cells.val.length ≤ ledgerB w A N)
    (hmax : Usize.max = 2 ^ 64 - 1) :
    ∃ L : Limits, AStepEnv w A L ctx heap depths limit reps gs R ∧ Demand.Env w A L := by
  obtain ⟨L, H, E, hW⟩ := reached_hyp hre
  have h55 : ledgerB w A N ≤ 2 ^ 55 := QueryLists.room_cells hplan
  refine ⟨L,
    { hW := hW, H := H, hann := reached_ann hre, hC := ⟨F.prog, F.ann, hrq⟩,
      hWf := ⟨F.wfProg, F.wfAnn, hw, hwr, F.tables⟩, hR := F.repr, hδ := F.δ, hn := F.wfProg.1,
      hw := hw, hcs := hcs, hroomC := by omega, hD := hD, hrr := hrr, hlimit := hlimit, hA := hA,
      hg := fun ρ hρ => OutcomeReach.reached_good (OutcomeReach.reached_demand hre (hd ρ hρ)),
      hsz := fun ρ hρ => ?_ }, E⟩
  obtain ⟨r, hr⟩ := repRep_of_mem hrr hρ
  have := QueryWorld.repSize_le hr
  omega

/-! ## The search family: its rooms from the ledger bound -/

/-- **The premise of a searched rule at `π` that does not depend on the heap**: the fields of
`SearchRest` but the rooms, for every set of exact records `R` of distinct places `gs` that `π`
demands. `hCost` is asked only at the nodes the search reaches. The cost has no `suppliedCost`
(sl-run-18): the objects of a `given` at every node are in `givenOg w π` (`searchStatic_hOb`,
sl-run-19), charged once against the objects of the run. -/
structure SearchStatic (w : World) (π : Place) (Cr Cost : Nat) : Prop where
  hfits : ∀ q, π.expr = .number q → Fits q
  hx : w.ctx.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u
  hcost : ∀ (R : Place → ARec) (gs : List Place), (∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) →
    (∀ ρ ∈ gs, Demands w π ρ) → ∀ fs, Reach (SK w.ctx R gs (modeOf π.expr) π) fs →
      TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) π
  hCost : ∀ (R : Place → ARec) (gs : List Place), (∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) →
    (∀ ρ ∈ gs, Demands w π ρ) → (∀ l fb, π.expr ≠ .given l fb) → ∀ fs rs o,
      Reach (SK w.ctx R gs (modeOf π.expr) π) fs →
      stepRes w.ctx π (nodeEntries [] fs) = .done rs o →
        searchStepCost π (16 + 4 * max rs.dedup.length o.listLen + shapeCost π) ≤ Cost
  hCostN : NeedCost π Cost
  hCr : ∀ (R : Place → ARec) (gs : List Place), (∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) →
    (∀ ρ ∈ gs, Demands w π ρ) → ∀ fs rs o, Reach (SK w.ctx R gs (modeOf π.expr) π) fs →
      SK w.ctx R gs (modeOf π.expr) π fs = .leaf (.done rs o) → rs.dedup.length ≤ Cr

/-- With no fixed entries, each distinct read of a done leaf belongs to the demand set. -/
theorem leaf_reads_le_asDem {w : World} {π : Place} {R : Place → ARec} {gs : List Place}
    {m : Mode} {fs : List LFrame} {rs : List Place} {o : Outcome}
    (hfin : {ρ | Demands w π ρ}.Finite) (hd : ∀ ρ ∈ gs, Demands w π ρ)
    (hre : Reach (SK w.ctx R gs m π) fs) (hk : SK w.ctx R gs m π fs = .leaf (.done rs o)) :
    rs.dedup.length ≤ asDem w π := by
  obtain ⟨_, _, hgs, _, _⟩ := leaf_done_sound hre hk
  exact gs_le_asDem hfin (List.nodup_dedup rs) fun ρ hρ => hd ρ (hgs ρ (List.mem_dedup.mp hρ))

/-- **The growth charged to one run of a searched rule at `π`** in the mode `m`: the nodes of the
real tree of the search (`asT`, sl-run-10) times the cells of a node (`Cost + 5`), the reads of a
leaf, and the places `π` demands. Only `asT * (Cost + 5)` is growth of the heap; `Cr` and `asDem`
are the rooms of the search (`LoopRoom.reads`, `LoopRoom.fixed`) that the ledger bound covers.
sl-run-20: the reads the search keeps are distinct places of the memo (`DoneDom`,
`doneDom_stepRes`), so their room is `asDem + Cr`, not `asT * Cr`, and it is no growth of the heap.
The pool of the search is within the real tree too (`path_ws_le_tsize`). -/
noncomputable def searchDr (w : World) (π : Place) (m : Mode) (Cr Cost : Nat) : Nat :=
  asT w π m * (Cost + 5) + Cr + asDem w π

/-- The charge of sl-run-3 to sl-run-9 by the full tree of the counts (`asTree`), kept for the
counterexample of sl-run-4 (`coverTree_fails`): `searchDr` is within it (`searchDr_le_tree`). -/
noncomputable def searchDrTree (w : World) (π : Place) (Cr Cost : Nat) : Nat :=
  asTree w π * (Cost + Cr + 5) + Cr + asDem w π

/-- **The real tree charges less than the full one.** -/
theorem searchDr_le_tree {w : World} {π : Place} (m : Mode) (Cr Cost : Nat)
    (hfin : {ρ | Demands w π ρ}.Finite) : searchDr w π m Cr Cost ≤ searchDrTree w π Cr Cost := by
  unfold searchDr searchDrTree
  have := Nat.mul_le_mul (asT_le_asTree m hfin) (show Cost + 5 ≤ Cost + Cr + 5 by omega)
  omega

/-- **`SearchRest` from the static premise and the ledger bound**, the loop holding the objects
`S ⊇ givenOg w π`, with `Lim` the cells after the search at the most (the heap, `T * (Cost + 5)` and the
objects of `S` not held), and the growth `T * (Cost + 5)` within `searchDr` (the real tree). -/
theorem searchRest_of_machine {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {π : Place} {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost : Nat}
    {Ob : List RoomLedger.SObj}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R) (hfin : {ρ | Demands w π ρ}.Finite)
    (hd : ∀ ρ ∈ gs, Demands w π ρ) (S : SearchStatic w π Cr Cost)
    (hre : OutcomeReach.Reached w A π) (hel : ¬ π.IsElement) (hS : ∀ x ∈ givenOg w π, x ∈ Ob)
    (hmax : Usize.max = 2 ^ 64 - 1)
    (hB : 3 * heap.cells.val.length + searchDr w π (modeOf π.expr) Cr Cost +
      unheld ctx.program.exprs.nodes.val heap Ob + 2 ^ 45 ≤ Usize.max)
    (hmore : more.val.length + asT w π (modeOf π.expr) ≤ Usize.max) :
    SearchRest w ctx heap rr gs R π more Cr Cost
      (heap.cells.val.length + (searchEnv ctx heap w R gs π Cr Cost Ob).T * (Cost + 5) +
        unheld ctx.program.exprs.nodes.val heap Ob) Ob ∧
    (searchEnv ctx heap w R gs π Cr Cost Ob).T * (Cost + 5) ≤
      searchDr w π (modeOf π.expr) Cr Cost := by
  set T := (searchEnv ctx heap w R gs π Cr Cost Ob).T with hT
  set aT := asT w π (modeOf π.expr) with haT
  have hTle : T ≤ aT := searchEnv_T_le_asT Cr Cost E.hw E.hrr E.hA hfin hd
  have hD : gs.length ≤ asDem w π := gs_le_asDem hfin E.hrr.1.2.1 hd
  have hTC : T * (Cost + 5) ≤ aT * (Cost + 5) := Nat.mul_le_mul_right _ hTle
  have hT1 : T ≤ T * (Cost + 5) := Nat.le_mul_of_pos_right _ (by omega)
  have hDr : T * (Cost + 5) + Cr + gs.length ≤ searchDr w π (modeOf π.expr) Cr Cost := by
    have hu : searchDr w π (modeOf π.expr) Cr Cost = aT * (Cost + 5) + Cr + asDem w π := rfl
    omega
  refine ⟨
    { hfits := S.hfits, hx := S.hx, hcost := S.hcost R gs E.hA hd,
      hCost := S.hCost R gs E.hA hd, hCostN := S.hCostN,
      hOb := fun fs hr x hx => hS x (searchStatic_hOb hre hel R gs E.hA hd fs hr x hx),
      hCr := S.hCr R gs E.hA hd,
      hroom :=
        { lim := le_refl _, lim8 := by omega, rep := by omega,
          reads := Or.inr ⟨doneDom_stepRes rfl, by show 0 + gs.length + Cr + 2 ≤ _; omega⟩,
          fixed := by show 0 + gs.length + 2 ≤ _; omega,
          repLen := fun x hx => by
            obtain ⟨ρ, -, hr⟩ := QuerySearch.forall₂_mem_left E.hrr.2 hx
            have := repLen_le hr
            omega },
      hLim := by omega, hmore := by omega }, by omega⟩

theorem searchRest_of {w : World} {A : Annotations} {LL : Limits} {N : Nat}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {π : Place} {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost : Nat}
    {Ob : List RoomLedger.SObj}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R) (hfin : {ρ | Demands w π ρ}.Finite)
    (hd : ∀ ρ ∈ gs, Demands w π ρ) (S : SearchStatic w π Cr Cost)
    (hre : OutcomeReach.Reached w A π) (hel : ¬ π.IsElement) (hS : ∀ x ∈ givenOg w π, x ∈ Ob)
    (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (hmax : Usize.max = 2 ^ 64 - 1)
    (hB : heap.cells.val.length + searchDr w π (modeOf π.expr) Cr Cost +
      unheld ctx.program.exprs.nodes.val heap Ob ≤ ledgerB w A N)
    (hroom : ledgerB w A N + more.val.length + searchDr w π (modeOf π.expr) Cr Cost + 2 ≤
      Usize.max) :
    SearchRest w ctx heap rr gs R π more Cr Cost
      (heap.cells.val.length + (searchEnv ctx heap w R gs π Cr Cost Ob).T * (Cost + 5) +
        unheld ctx.program.exprs.nodes.val heap Ob) Ob ∧
    (searchEnv ctx heap w R gs π Cr Cost Ob).T * (Cost + 5) ≤
      searchDr w π (modeOf π.expr) Cr Cost := by
  have h55 : ledgerB w A N ≤ 2 ^ 55 := QueryLists.room_cells hplan
  apply searchRest_of_machine E hfin hd S hre hel hS hmax
  · omega
  · have hT : asT w π (modeOf π.expr) ≤ searchDr w π (modeOf π.expr) Cr Cost := by
      unfold searchDr
      have ht : asT w π (modeOf π.expr) ≤ asT w π (modeOf π.expr) * (Cost + 5) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega

end Lemma.Link.QueryAStep
