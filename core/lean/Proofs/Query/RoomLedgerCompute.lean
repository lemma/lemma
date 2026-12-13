module
public import Proofs.Query.RoomLedgerLeafCompute
public import Proofs.Query.RoomLedgerAdvance
public import Proofs.Query.RustAStepFormHeld

/-! The room of `compute`, route B, layer 4 (rd-run-14): **`World::compute` in the ledger**
(`compute_L`). The chain of `compute_R` with the ledger forms of its parts: `astep_L` (the runs of
the abstract step, each charged `Da π`), `compute_loop_L`, `given_rules_L` (`givenDr`),
`element_rules_L`, `pick_rules_L` (no cell), `body_rules_L` (`3`), `key_rules_L` (`Dk`),
`elements_L` (`2 * keyedSum (listsOf CB) + Dm + De + Df`), `rows_given_cells` (`rgCost`) and
`id_L` (no cell). Every cell is charged to the last run of `astep`, at `π`; the charge of one run
is within `U.dr π` by `RunCharge`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool}

/-- **The rep that `elements` adds the elements of** (`CB` of `compute`): the rep of the abstract
step through the given, element, pick and body rules, each over records exact at the places it
reads. -/
def ElemsRep (w : World) (π : Place) (CB : ARep) : Prop :=
  ∃ (C : ARep) (rds : List Place) (CG CE CP : ARep) (R3 R4 R5 : Place → ARec),
    QueryAStep.AStepSets w π C rds ∧ ARep.Same CG (givenRep w π C) ∧
    ARep.Same CE (elementRep R3 π CG) ∧ ARep.Same CP (pickRep R4 π CE) ∧
    ARep.Same CB (bodyRep R5 π CP) ∧ (∀ ρ ∈ elemFin R3 π, ARec.Rep w ρ (R3 ρ)) ∧
    (∀ ρ ∈ pickFin R4 π, ARec.Rep w ρ (R4 ρ)) ∧ (∀ ρ ∈ bodyFin R5 π, ARec.Rep w ρ (R5 ρ))

/-- **The charge of one run of `compute` at `π`** (`Dr π` of rd-run-10, as proven): the abstract
step `Da π`, the given rules within `Kg π` (`givenDr` at a rep of the step), the body rules `3`, the
keys `Dk π`, the elements within `Kel π` (`2 * keyedSum` of the lists of `CB`) and `Dm`, `De`, `Df`,
and the key of the rows given `rgCost`; all within `U.dr π`. The reps are those with their lists
once (the Rust's, `listsOf_nodup_of_repRep`). -/
noncomputable def computeDr (w : World) (Da Kg Kel Dk Dm De Df : Place → Nat) (π : Place) : Nat :=
  Da π + Kg π + 3 + Dk π + (Kel π + Dm π + De π + Df π) + rgCost w π

/-- Component bounds for the rules outside the abstract step. -/
structure RunCost (w : World) (Kg Kel Dk Dm De Df : Place → Nat) (π : Place) : Prop where
  given : ∀ C rds, QueryAStep.AStepSets w π C rds → (listsOf C).Nodup → givenDr w C π ≤ Kg π
  elems : ∀ CB, ElemsRep w π CB → (listsOf CB).Nodup → 2 * keyedSum (listsOf CB) ≤ Kel π
  key : KeyDrLe w π (Dk π)
  mem : MemDrLe w π (Dm π)
  last : EndDrLe w π (De π)
  find : FindDrLe w π (Df π)

/-- The entry supplies membership independently of the cost of one run. -/
structure RunCharge (U : Univ) (w : World) (Da Kg Kel Dk Dm De Df : Place → Nat) (π : Place) :
    Prop extends RunCost w Kg Kel Dk Dm De Df π where
  dr : computeDr w Da Kg Kel Dk Dm De Df π ≤ U.dr π
  runs : π ∈ U.runs

/-- Each helper pays for its reads from the active operand frame. -/
theorem ElemTouch.need {π q : Place} (h : ElemTouch w π q) : OperandNeed w π q := by
  obtain ⟨Φ,x⟩ := π
  rcases h with list | ⟨lp,a,list,rep,mem⟩
  · obtain ⟨k,l,Ψ,op,expr,atK,rfl⟩ := RecordJoin.elemList?_spec list
    change x = .binder k at expr
    subst x
    exact .inr (.binderList atK)
  · obtain ⟨k,l,Ψ,op,expr,atK,rfl⟩ := RecordJoin.elemList?_spec list
    change x = .binder k at expr
    subst x
    obtain ⟨e,fr,rfl,ht⟩ := mem_pendingPlaces mem
    exact .inl (.read (.element atK (elemFrom_of_elems (.inl rep) ht)))

theorem PickTouch.need {π q : Place} (h : PickTouch w π q) : OperandNeed w π q := by
  rcases h with ⟨l,hx,rfl⟩ | ⟨l,a,hx,rep,top,mem⟩
  · exact .inr (.pickList hx)
  · obtain ⟨e,fr,rfl,ht⟩ := mem_pendingPlaces mem
    exact .inr (.picked hx (elemFrom_of_elems (.inl rep) ht))

theorem KeyTouch.need {π q : Place} (h : KeyTouch w π q) : OperandNeed w π q := by
  obtain ⟨Φ,x⟩ := π
  obtain ⟨l,hk,src⟩ := h
  dsimp only at hk
  have hx : x = .unique l ∨ x = .index l := by
    cases x <;> simp only [keyList?, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;> simp
  rcases src with rfl | ⟨a,rep,top,t,mem,reads⟩
  · exact .inr (.keyList hx)
  obtain ⟨o,possible,present⟩ := rep.top.mp ((isTop_iff _).mp top)
  have ht := elemFrom_of_elems (.inl rep) mem
  rcases reads with pend | ⟨J,kps,hj,hkp,mem⟩
  · obtain ⟨e,fr,rfl,rfl⟩ := pendingPlace_eq (Option.mem_toList.mp pend)
    exact .inl (.read (.keyElem hx possible present ht))
  · exact .inl (.read (.keyPlace hx possible present ht hj hkp mem))

theorem EndTouch.need {π q : Place} (h : EndTouch w π q) : OperandNeed w π q := by
  obtain ⟨Φ,x⟩ := π
  obtain ⟨l,first,hk,src⟩ := h
  have hx : (x = .first l ∧ first = true) ∨ (x = .last l ∧ first = false) := by
    cases x <;> simp_all [endKind]
  rcases src with rfl | ⟨a,rep,mem⟩
  · rcases hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact .inr (.pickList rfl)
  obtain ⟨v,hv,pend⟩ := List.mem_filterMap.mp mem
  have hm := mayOut_of_listsOf (.inl rep) hv
  simp only [endPend,Option.bind_eq_some_iff] at pend
  obtain ⟨t,⟨ts,hvts,atEnd⟩,pending⟩ := pend
  obtain ⟨e,fr,rfl,rfl⟩ := pendingPlace_eq pending
  rcases hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases ts with
    | nil => simp [endOf] at atEnd
    | cons hd tl =>
      simp [endOf] at atEnd
      subst hd
      exact .inr (.head hm hvts)
  · exact .inr (.tail hm hvts atEnd)

theorem FindTouch.need {π q : Place} (h : FindTouch w π q) (hQW : QueryAStep.QWorld w A) :
    OperandNeed w π q := by
  obtain ⟨Φ,x⟩ := π
  obtain ⟨l,c,hk,src⟩ := h
  have hx : x = .find l c := by cases x <;> simp_all [findKind]
  subst x
  rcases src with rfl | ⟨a,rep,v,hv,k,t,atK,lt,src⟩
  · exact .inr (.pickList rfl)
  have hm := mayOut_of_listsOf (.inl rep) hv
  have hnt : ¬ MayBePresent w ⟨Φ,l⟩ := by
    intro hp
    rw [listsOf_eq_repLists, QueryLists.repLists_top rep hp] at hv
    cases hv
  have hch : ¬ w.Changes ⟨Φ,l⟩ := fun hc => hnt (QueryAStep.qWorld_fix hQW _ hc)
  cases hvts : v.asList? with
  | none => simp [valEls,hvts] at atK
  | some ts =>
    simp [valEls,hvts] at atK
    rcases src with rfl | ⟨may,pending⟩
    · exact .inr (.cond hch hm hvts atK)
    · obtain ⟨e,fr,rfl,rfl⟩ := pendingPlace_eq pending
      exact .inr (.found hm hvts atK)

theorem ElemsTouch.need {π q : Place} (h : ElemsTouch w π q) (hQW : QueryAStep.QWorld w A)
    (reached : OutcomeReach.Reached w A π) : OperandNeed w π q := by
  rcases h with mem | pick | last | find
  · exact operandNeed_of_dem (.inl (mem.demands reached)) (by
      rintro Φ l fb rfl
      simp [MemTouch,projKind] at mem)
  · exact pick.need
  · exact last.need
  · exact find.need hQW

/-- The place a result stops at, if any. -/
def errOf {α : Type} : core.result.Result α eval.outcome.Place → Option eval.outcome.Place
  | .Ok _ => none
  | .Err x => some x

/-- **The runs of a call of `compute` at `π`** from the runs `rs0` to `rs`, with the places asked
`gs0` before and `gs` after: a call that ends `Ok` ends with a run that ended `Ok` (`AStepRunsOk`);
one that ends `Err` at `x` ended at a step error (`AStepRunsErr`) or at a rule error after a run
that ended `Ok`, and then `x` is not a place asked. -/
def CompRunsP (nodes : List ir.program.Node) (SD : Place → List Place → Prop) (π : Place)
    (rs0 rs : Runs) (heap : eval.heap.Heap) (gs0 gs : List Place) :
    Option eval.outcome.Place → Prop
  | none => AStepRunsOk SD π rs0 gs0 gs rs
  | some x => AStepRunsErr SD π rs0 gs0 gs rs ∨
      (AStepRunsOk SD π rs0 gs0 gs rs ∧ ∀ σ, PlaceRep nodes heap x σ → σ ∉ gs)

/-- `AskedRuns` along a step of the rules (the places asked kept, the heap grown). -/
theorem askedRuns_stpR {π : Place} {T : List Key} {W W1 Wz : eval.query.world.World}
    {heap heap1 heapz : eval.heap.Heap} {ps1 psz : List Place} {id : Nat}
    {Q Q' : List Place → List Place → Prop}
    (h : AskedRuns w π nodes W heap id W1 heap1 Q) (hS : ReadStep P A N nodes w wid T W1 heap1 ps1 Wz heapz psz)
    (hQ : ∀ gs0 gs, Q gs0 gs → Q' gs0 gs) : AskedRuns w π nodes W heap id Wz heapz Q' := by
  intro v0 gs0 hv0 hg0
  obtain ⟨v, gs, hv, hgs, hpre, offset, hq⟩ := h v0 gs0 hv0 hg0
  exact ⟨v, gs, hS.1.keeps.1.2 id v trivial hv, hgs.imp fun _ _ hr => heapExtends_place hS.1.ext hr,
    hpre, offset, hQ _ _ hq⟩

/-- A place not finished is not a place asked when the places asked are finished. -/
theorem notAsked_of_unfin {heap : eval.heap.Heap} {W : eval.query.world.World} {ps : List Place}
    {v : alloc.vec.Vec eval.outcome.Place} {gs : List Place}
    (hgs : List.Forall₂ (PlaceRep nodes heap) v.val gs) (hf : AllFin nodes heap W ps v.val)
    {σ : Place} (hu : Unfin W ps σ) : σ ∉ gs := by
  intro hm
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
  obtain ⟨p, hp, hr⟩ := Lists.forall₂_getElem?_right hgs hk
  obtain ⟨ρ, j, hρ, hj, hfj⟩ := hf p (List.mem_of_getElem? hp)
  have e := placeRep_eq hr hρ
  subst e
  rw [hu j hj] at hfj
  cases hfj

/-- **What `compute` at `π` gives in the ledger**: `CompPost` with the world ledger (some runs) for
the bound on the load and on the places wanted. -/
def CompPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key)
    (SD : Place → List Place → Prop) (rs0 : Runs) (π : Place)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (r : core.result.Result eval.query.table.Record eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap) : Prop :=
  ∃ (id : Nat) (ps' : List Place), ps'[id]? = some π ∧
    (∃ raw, PlaceRep nodes heap raw π ∧ ComputeReadPrefix nodes w wid T W heap raw π ps ps' ∧
      FundReads P A N (fun cost => ComputeWork cost W heap raw)) ∧
    AskedStep P A N nodes w wid T id W heap ps { r.2.1 with wanted := W.wanted } r.2.2 ps' ∧
    CellsSmall r.2.2 ∧ (∃ rs', WL nodes P A N U heapB w wid T rs' r.2.1 r.2.2 ps' ∧
      AskedRuns w π nodes W heap id r.2.1 r.2.2 fun gs0 gs =>
        CompRunsP nodes SD π rs0 rs' r.2.2 gs0 gs (errOf r.1)) ∧
    match r.1 with
    | .Ok rc => (LeafW w π → ps' = ps) ∧ r.2.1.wanted = W.wanted ∧
        (∀ v : alloc.vec.Vec eval.outcome.Place, r.2.1.asked.val[id]? = some v →
          AllFin nodes r.2.2 r.2.1 ps' v.val) ∧ GivenHeld r.2.2 π ∧
        ∃ C rds, QueryAStep.AStepSets w π C rds ∧ CompOk nodes w π r.2.1 r.2.2 ps' C rds rc
    | .Err x => (∃ σ, PlaceRep nodes r.2.2 x σ ∧ (DemE w π σ ∧ OperandNeed w π σ) ∧ Unfin r.2.1 ps' σ) ∧
        (∀ y ∈ r.2.1.wanted.val, ∃ σ', PlaceRep nodes r.2.2 y σ' ∧ MayReadOwn w π σ' ∧ σ' ∈ ps') ∧
        ∀ v : alloc.vec.Vec eval.outcome.Place, r.2.1.asked.val[id]? = some v →
          r.2.1.wanted.val.length ≤ v.val.length ∧ FinOr nodes r.2.2 r.2.1 ps' v.val (x :: r.2.1.wanted.val)

/-- `compErr` in the ledger. -/
theorem compErrL {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {π : Place} {id : Nat} {W1 Wz : eval.query.world.World}
    {heap1 heapz : eval.heap.Heap} {ps1 psz : List Place} {rs : Runs}
    {SD : Place → List Place → Prop} {rs0 rs1 : Runs} {uA uz : Nat} (hrs : rs = rs1 ++ [(π, uz)])
    (sources : ∃ raw, PlaceRep nodes heap raw π ∧ ComputeReadPrefix nodes w wid T W heap raw π ps psz ∧
      FundReads P A N (fun cost => ComputeWork cost W heap raw))
    (hAR : AskedRuns w π nodes W heap id W1 heap1 fun gs0 gs =>
      AStepRunsOk SD π rs0 gs0 gs (rs1 ++ [(π, uA)]))
    (hid : ps1[id]? = some π) (hA : AskedStep P A N nodes w wid T id W heap ps W1 heap1 ps1)
    (hwq : W1.wanted = W.wanted) (hW0 : W.wanted.val = [])
    (hS : ReadStep P A N nodes w wid T W1 heap1 ps1 Wz heapz psz) (hcs : CellsSmall heapz)
    (hl : WL nodes P A N U heapB w wid T rs Wz heapz psz)
    (hfa : ∀ v : alloc.vec.Vec eval.outcome.Place, W1.asked.val[id]? = some v →
      AllFin nodes heap1 W1 ps1 v.val)
    {x : eval.outcome.Place} {σ : Place} (hx : PlaceRep nodes heapz x σ) (hd : DemE w π σ ∧ OperandNeed w π σ)
    (hu : Unfin Wz psz σ) :
    CompPostL nodes P A N U heapB w wid T SD rs0 π W heap ps (.Err x, Wz, heapz) := by
  have hwz : Wz.wanted = W.wanted := hS.1.keeps.1.1.2.2.2.trans hwq
  have hil : id < W1.asked.val.length := by
    rw [hA.rep.askedLen]; exact (List.getElem?_eq_some_iff.mp hid).1
  have hAR' : AskedRuns w π nodes W heap id Wz heapz fun gs0 gs =>
      CompRunsP nodes SD π rs0 rs heapz gs0 gs (errOf (core.result.Result.Err x :
        core.result.Result eval.query.table.Record eval.outcome.Place)) := by
    intro v0 gs0 hv0 hg0
    obtain ⟨v, gs, hv, hgs, hpre, offset, hq⟩ := hAR v0 gs0 hv0 hg0
    have hvz : Wz.asked.val[id]? = some v := hS.1.keeps.1.2 id v trivial hv
    have hgsz := hgs.imp fun _ _ hr => heapExtends_place hS.1.ext hr
    refine ⟨v, gs, hvz, hgsz, hpre, offset, Or.inr ⟨?_, fun σ' hσ' => ?_⟩⟩
    · subst hrs; exact ⟨runsFrom_bump hq.1 uz, hq.2⟩
    · have e := placeRep_eq hσ' hx
      subst e
      exact notAsked_of_unfin hgsz (allFin_mono hS.1.ext hS.1.pre hS.1.keeps.1.1.1 (hfa v hv)) hu
  refine ⟨id, psz, getElem?_of_prefix hS.1.pre hid, sources, ?_, hcs, ⟨rs, hl, hAR'⟩, ⟨σ, hx, hd, hu⟩, ?_, ?_⟩
  · rw [with_wanted_self hwz]
    exact hA.trans (AskedStep.of_stpF hS)
  · intro y hy
    rw [hwz, hW0] at hy
    cases hy
  · intro v hv
    have h0 : W1.asked.val[id]? = some W1.asked.val[id] := List.getElem?_eq_getElem hil
    have e := (hS.1.keeps.1.2 id _ trivial h0).symm.trans hv
    cases e
    refine ⟨by change Wz.wanted.val.length ≤ _; rw [hwz,hW0]; exact Nat.zero_le _,?_⟩
    exact finOr_of_allFin (allFin_mono hS.1.ext hS.1.pre hS.1.keeps.1.1.1 (hfa _ h0)) _

/-- `compOkPost` in the ledger. -/
theorem compOkPostL {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {π : Place} {id : Nat} {W1 Wz : eval.query.world.World}
    {heap1 heapz : eval.heap.Heap} {ps1 psz : List Place} {rs : Runs}
    {SD : Place → List Place → Prop} {rs0 rs1 : Runs} {uA uz : Nat} (hrs : rs = rs1 ++ [(π, uz)])
    (sources : ∃ raw, PlaceRep nodes heap raw π ∧ ComputeReadPrefix nodes w wid T W heap raw π ps psz ∧
      FundReads P A N (fun cost => ComputeWork cost W heap raw))
    (hAR : AskedRuns w π nodes W heap id W1 heap1 fun gs0 gs =>
      AStepRunsOk SD π rs0 gs0 gs (rs1 ++ [(π, uA)]))
    (hid : ps1[id]? = some π) (hA : AskedStep P A N nodes w wid T id W heap ps W1 heap1 ps1)
    (hwq : W1.wanted = W.wanted)
    (hS : ReadStep P A N nodes w wid T W1 heap1 ps1 Wz heapz psz) (hcs : CellsSmall heapz)
    (hl : WL nodes P A N U heapB w wid T rs Wz heapz psz)
    (hfa : ∀ v : alloc.vec.Vec eval.outcome.Place, W1.asked.val[id]? = some v →
      AllFin nodes heap1 W1 ps1 v.val)
    {C : ARep} {rds : List Place} (hsets : QueryAStep.AStepSets w π C rds)
    {rc : eval.query.table.Record} (hok : CompOk nodes w π Wz heapz psz C rds rc)
    (hgv : GivenHeld heapz π) (leafSlots : LeafW w π → psz = ps) :
    CompPostL nodes P A N U heapB w wid T SD rs0 π W heap ps (.Ok rc, Wz, heapz) := by
  have hwz : Wz.wanted = W.wanted := hS.1.keeps.1.1.2.2.2.trans hwq
  have hil : id < W1.asked.val.length := by
    rw [hA.rep.askedLen]; exact (List.getElem?_eq_some_iff.mp hid).1
  have hAR' := askedRuns_stpR hAR hS (Q' := fun gs0 gs =>
      CompRunsP nodes SD π rs0 rs heapz gs0 gs (errOf (core.result.Result.Ok rc :
        core.result.Result eval.query.table.Record eval.outcome.Place)))
    fun gs0 gs hq => by subst hrs; exact ⟨runsFrom_bump hq.1 uz, hq.2⟩
  refine ⟨id, psz, getElem?_of_prefix hS.1.pre hid, sources, ?_, hcs, ⟨rs, hl, hAR'⟩, leafSlots, hwz, fun v hv => ?_,
    hgv, C, rds, hsets, hok⟩
  · rw [with_wanted_self hwz]
    exact hA.trans (AskedStep.of_stpF hS)
  · have h0 : W1.asked.val[id]? = some W1.asked.val[id] := List.getElem?_eq_getElem hil
    have e := (hS.1.keeps.1.2 id _ trivial h0).symm.trans hv
    cases e
    exact allFin_mono hS.1.ext hS.1.pre hS.1.keeps.1.1.1 (hfa _ h0)

/-- The record of a finished place is exact. -/
theorem finRec_exactR {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (h : WorldRep nodes heap W w wid ps T) {ρ : Place} {a : ARec}
    (ha : FinRec nodes W heap ps ρ a) : ARec.Rep w ρ (recOf nodes W heap ps ρ) := by
  obtain ⟨i, hi, hf⟩ := finRec_fin ha
  exact (finRec_of h hi hf).2

abbrev FundRules (P : Program) (A : Annotations) (N : Nat) (p : eval.outcome.Place)
    (step : eval.query.table.Rep) (first : RuleCursor) (stage : RuleStage) (z : RuleCursor)
    (e : Option eval.outcome.Place) :=
  FundReads P A N (fun cost => RulePath cost p step first stage z e)

theorem ruleNext {Dr T rs V h ps p step first a z b r d e C S E F} {el : eval.query.world.Elems}
    (hf : UnivFits P A N U Dr heapB) (ledger : WL nodes P A N U heapB w wid T rs V h ps)
    (wf : WfHeap nodes h) (path : FundRules P A N p step first a z none)
    (edge : ∀ cost, ReadFunding P A N cost → cost.rule z → RuleCall cost p step a z b ⟨V,h,r,d,el⟩ e) (rep : RepRep nodes h r C)
    (reads : PlacesOf ps d S) (elems : ThunksOf nodes h el.elems E)
    (fam : PlacesOf ps el.families F) : FundRules P A N p step first b ⟨V,h,r,d,el⟩ e := by
  intro cost f
  have led := ledger.choose_spec.ledger
  have cells := ledger_cells led wf hf.toStaticFits
  have slots := (length_le_card led.psNodup led.places).trans hf.places
  have call := edge cost f (path cost f).last
  exact .next (path cost f) call (f.next (path cost f).last call
    ⟨cells,nodes,ps,C,S,E,F,slots,rep,reads,elems,fam⟩)

open Lemma.Ir.OutcomeReach in
/-- **`World::compute` in the ledger** at `π` (`compute_R` with the ledger for the load): every cell
of the run is charged to the last run of `astep` at `π` (`RunCharge`), the places it touches are
funded by the active frame, and `astep` has the runs it may open at `π` (`RunsLeftD`). -/
theorem compute_L {L : Limits} (E : Demand.Env w A L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hP : w.ctx.prog = P)
    (hQW : QueryAStep.QWorld w A) (hFU : QueryDepthW.Family.FamilyUnobserved w A)
    (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust) (hset : Setup w.ctx w.ctx.ann L)
    {K : Nat} (hKF : KeyFit w A K)
    {Da Kg Kel Dk Dm De Df : Place → Nat} {Wu : Key → Prop}
    {T : List Key} {rs : Runs} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place}
    {Og : Place → List SObj} (hAS : QueryAStep.OwnStepSpecG nodes W.ctx w A N Da Og)
    (hOg : ∀ π ∈ U.runs, ∀ x ∈ Og π, x ∈ U.obj) (hord : ReqOrdered W.ctx)
    (hwalk : WalkWildF nodes P A N U heapB W.ctx w wid T (FundedUnit U w Wu))
    (hc : WCtx nodes W.ctx w)
    (hH : WHeap nodes W.ctx heap w) (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (ho : OpenOf w wid) (hw : WfHeap nodes heap) (h : WL nodes P A N U heapB w wid T rs W heap ps)
    (hcs : CellsSmall heap) {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π)
    (hπ : π ∈ ps) (hwt : ∀ i : Nat, ps[i]? = some π → W.waiting.val[i]? = some true)
    (hfa : ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), ps[i]? = some π →
      W.asked.val[i]? = some v → AllFin nodes heap W ps v.val)
    (hreach : Reached w A π) (hW0 : W.wanted.val = []) {F : Finset Place}
    (hF : ∀ σ, RetryStop w π σ → σ ∈ F)
    (hRC : RunCharge U w Da Kg Kel Dk Dm De Df π) (objects : GivenObjects U w Wu π) (roots : GivenRoots U T π)
    (paid : U.runAt T π) (fund : ∀ q, OperandNeed w π q → q ∈ U.places)
    (hrun : RunsLeftD w nodes U F (QueryAStep.StepDone w) π W heap ps rs)
    (hroom : 18 * S P A N + 2 ^ 34 ≤ Usize.max) :
    eval.query.world.World.compute W heap p
      ⦃ CompPostL nodes P A N U heapB w wid T (QueryAStep.StepDone w) rs π W heap ps ⦄ := by
  have hwe : WfExprs nodes := hH.wfExprs
  have hdr := hRC.dr
  unfold computeDr at hdr
  have r4 : 4 * S P A N + 2 ≤ Usize.max := by omega
  have r8 : 8 * S P A N + 2 ≤ Usize.max := by omega
  -- `astep`
  unfold eval.query.world.World.compute
  obtain ⟨⟨r1,W1,heap1⟩,astepCall,id,ps1,hid1,stepTrace,readSlots,leafStep,hA1,hcs1,hm1⟩ :=
    spec_imp_exists (astep_L E h64 hf hwe hP hAS hord hw h hcs hreq hp hπ hwt hfa hreach hF (fun q read => fund q (.inl (.read read)))
      (Finset.mem_filter.mpr ⟨hRC.runs,paid⟩) (by omega) (hOg π hRC.runs) hrun r4)
  simp only [astepCall,bind_ok,Std.uncurry_apply_pair]
  dsimp only at hA1 hm1 readSlots
  cases r1 with
  | Err x =>
    obtain ⟨⟨σ, hx, hd, hu⟩, hwd, hfo, rsE, hlE, hARE⟩ := hm1
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    exact ⟨id, ps1, hid1, ⟨p,hp,.suspended astepCall (worldRep_wanted hA1.rep W1.wanted) readSlots,
      fun cost f => ⟨_,astepCall,stepTrace cost f,trivial⟩⟩, hA1, hcs1, ⟨rsE, hlE, fun v0 gs0 hv0 hg0 => by
      obtain ⟨v, gs, hv, hgs, hpre, offset, hq⟩ := hARE v0 gs0 hv0 hg0
      exact ⟨v, gs, hv, hgs, hpre, offset, Or.inl hq⟩⟩, ⟨σ, hx, ⟨.inl (.read (Record.mayReadOwn_mayRead hd)),.inl (.read hd)⟩, hu⟩, hwd, hfo⟩
  | Ok res =>
    obtain ⟨hwq, ⟨C, rds, hC, hrv, hnd, hsets⟩, hafin, rs1, uA, huA, hl1, hAR1⟩ := hm1
    rw [with_wanted_self hwq] at hA1
    have h1 := hA1.rep
    have hw1 := hA1.wf
    rw [branch_ok', bind_ok]
    have hSH := stepHyp_of_sets hFU hsets
    have hCs := repSize_le hC
    have hl1S := wl_load hl1 hw1 hf
    unfold wlR at hl1S
    step with with_call (rep_copy_spec hC (by omega)) as ⟨rep0, copyCall, hrep0⟩
    step with with_call idSet_new_spec as ⟨rs0, new, hrs0⟩
    obtain ⟨fields,readCall,Wl,readsl,rfl,idPath,psl,members,emptyLoop,hSl,hPl,hll⟩ :=
      spec_imp_exists (compute_loop_L hf hwe hw1 hl1 hrv
        (fun σ hσ => fund σ (.inl (.read (stepHyp_own hSH hσ)))) r4 new hrs0)
    rw [readCall,bind_ok]
    let first : RuleCursor := ⟨Wl,heap1,rep0,readsl,⟨rs0,rs0⟩⟩
    let Path := FundRules P A N p res.rep first
    have cells := ledger_cells hl1.choose_spec.ledger hw1 hf.toStaticFits
    have initial : Path .given first none := fun cost f =>
      .start (f.start (f.result hC cells copyCall hrep0) (idPath cost f).last (f.empty new))
    have work {stage z e} (path : Path stage z e) (ended : FundReads P A N fun cost => RuleEnd cost p stage z e) :
        FundReads P A N (fun cost => ComputeWork cost W heap p) := by
      intro cost f
      have count : res.reads.val.length ≤ Pid P A N := by
        rw [hrv.length_eq]
        exact (length_le_card hnd (fun σ mem =>
          fund σ (.inl (.read (stepHyp_own hSH mem))))).trans hf.places
      exact ⟨_,astepCall,stepTrace cost f,rep0,rs0,Wl,readsl,f.places count,copyCall,
        f.result hC cells copyCall hrep0,new,f.empty new,readCall,idPath cost f,stage,z,e,path cost f,ended cost f⟩
    have covered : ReadSlots nodes W.ctx w wid T (MayReadOwn w π) ps psl := by
      intro q mem
      rcases members q mem with before | ⟨read,allocated⟩
      · exact readSlots q before
      · exact .inr ⟨q,stepHyp_own hSH read,.inl ⟨rfl,hA1.ctx ▸ allocated⟩⟩
    simp only [worldFields]
    have hctxl : Wl.ctx = W.ctx := hSl.1.ctx.trans hA1.ctx
    have hp1 : PlaceRep nodes heap1 p π := heapExtends_place hA1.ext hp
    have hcl : WCtx nodes Wl.ctx w := by rw [hctxl]; exact hc
    have hHl : WHeap nodes Wl.ctx heap1 w := by rw [hctxl]; exact wHeap_mono hA1.ext hH
    have hreql : RequestRep heap1 Wl.ctx.request w.ctx.req := by
      rw [hctxl]; exact Lemma.Machine.requestRep_mono hA1.ext hw.2.1 hreq hH.wfReq
    have hwalkl : WalkWildF nodes P A N U heapB Wl.ctx w wid T (FundedUnit U w Wu) := by rw [hctxl]; exact hwalk
    have hgC := hRC.given C rds hsets (listsOf_nodup_of_repRep hw1 hC)
    -- `given_rules`
    step with with_call (given_rules_L E h64 hrep hδ hset hf hwalkl hcl hHl hreql hSl.1.rep.kind ho hSl.1.wf
        hll hcs1 hp1 hreach hC hrep0 hPl (el := { elems := rs0, families := rs0 })
        (thunksOf_nil hrs0) (placesOf_nil hrs0) objects roots fund (by omega) hroom)
      as ⟨r2, W2, heap2, rep1, reads2, el, givenCall, givenTrace, hq2⟩
    obtain ⟨hcs2, ps2, u2, hu2, leafGiven, growth, hS2, hl2, hok2, herr2⟩ := hq2
    have h2 : WorldRep nodes heap2 W2 w wid ps2 T := hS2.1.rep
    have hw2 := hS2.1.wf
    have hctx2 : W2.ctx = W.ctx := hS2.1.ctx.trans hctxl
    have hp2 := heapExtends_place hS2.1.ext hp1
    have pass : GivenPass nodes w wid T π Wl heap1 p res.rep readsl rs0 psl ps2 := by
      refine ⟨rep0,r2,W2,heap2,rep1,reads2,el,copyCall,givenCall,h2,hS2.1.pre,growth,?_⟩
      intro changed
      refine ⟨?_,fun leaf => changed (leafGiven leaf)⟩
      rcases given_node hp1.2 with ⟨_,_,l,fb,_,expr,_⟩ | ⟨n,node,other,_⟩
      · exact ⟨l,fb,expr⟩
      · have off := given_rules_other (hcl.nodes ▸ node) other (heap := heap1) (p := p)
            (step := res.rep) (rep := rep0) (reads := readsl) (el := ⟨rs0,rs0⟩)
        rw [off] at givenCall
        simp only [Result.ok.injEq,Prod.mk.injEq] at givenCall
        exact (changed (slots_of_same_world hSl.1.rep h2 hS2.1.pre givenCall.2.1.symm)).elim
    have sources (allocated : FundReads P A N (fun cost => ComputeWork cost W heap p))
        {out : List Place} (pre : ps2 <+: out) (tail : RuleTail nodes W.ctx w wid T π ps2 out) :
        ∃ raw, PlaceRep nodes heap raw π ∧ ComputeReadPrefix nodes w wid T W heap raw π ps out ∧
      FundReads P A N (fun cost => ComputeWork cost W heap raw) :=
      ⟨p,hp,.rules astepCall hrs0 readCall hSl.1.rep covered hctxl pass pre tail,allocated⟩
    have hS12 := hSl.trans hS2
    cases r2 with
    | Err e =>
      obtain ⟨⟨C,S,E,F,rep,reads,elems,fam⟩,σ,hx,hu,hd⟩ := herr2 e rfl
      have stopped := ruleNext hf hl2 hw2 initial (fun _ f prior => .given givenCall (f.given prior (givenTrace f.plan)))
        rep reads elems fam
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      exact compErrL rfl (sources (work stopped (fun _ _ => .inl rfl)) (List.prefix_refl _) (fun _ mem => .inl mem)) hAR1 hid1 hA1 hwq hW0 hS12 hcs2 hl2 hafin hx ⟨Or.inl hd.1,hd.2⟩ hu
    | Ok b =>
    obtain ⟨hgv2, hb, ⟨CG, hCG, sG⟩, hP2, fin2, hel2, hfam2⟩ := hok2 b rfl
    have path2 := ruleNext hf hl2 hw2 initial (fun _ f prior => .given givenCall (f.given prior (givenTrace f.plan)))
      hCG hP2 hel2 hfam2
    have hsup2 : ∀ σ, SupRead w π σ → σ ∈ ps2 := fun σ hσ => placesOf_mem hP2 (Or.inr hσ)
    rw [branch_ok', bind_ok]
    have hN2 : W2.ctx.program.exprs.nodes.val = nodes := by rw [hctx2]; exact hc.nodes.symm
    -- `element_rules`
    step with with_call (element_rules_L E h64 hf hwe hN2 hw2 hcs2 hl2 hp2 hCG hP2 (fun q h => fund q h.need) r8)
      as ⟨r3, W3, heap3, rep2, reads3, call3, work3, hq3⟩
    obtain ⟨hcs3, ps3, alloc3, hS3, hl3, hok3, herr3⟩ := hq3
    have h3 : WorldRep nodes heap3 W3 w wid ps3 T := hS3.1.rep
    have hw3 := hS3.1.wf
    have hctx3 : W3.ctx = W.ctx := hS3.1.ctx.trans hctx2
    have hp3 := heapExtends_place hS3.1.ext hp2
    let operands (q : Place) := DemE w π q ∧ OperandNeed w π q
    have slots3 : ReadSlots nodes W.ctx w wid T operands ps2 ps3 := by
      rw [← hctx2]
      apply alloc3.map
      intro q atQ
      have dem := elementErr_demE h3 atQ
      exact ⟨dem,operandNeed_of_dem dem (by
        rintro Φ l fb rfl
        simp [RecordJoin.elemList?,elemReads] at atQ)⟩
    have paid {out} (slots : ReadSlots nodes W.ctx w wid T operands ps2 out) :
        RuleTail nodes W.ctx w wid T π ps2 out := fun p mem =>
      (slots p mem).imp_right fun ⟨src,⟨dem,need⟩,dest⟩ => ⟨src,dem,need,dest⟩
    have keep3 := hS3.1.pre
    have hS13 := hS12.trans hS3
    have fam3 := placesOf_mono hS3.1.pre hfam2
    have elem3 := thunksOf_mono hS3.1.ext hel2
    cases r3 with
    | Err e =>
      obtain ⟨⟨C,S,rep,reads⟩,σ,hx,hu,hd⟩ := herr3 e rfl
      have stopped := ruleNext hf hl3 hw3 path2 (fun cost f prior =>
        .element call3 (work3 f.plan cost.buffers f.buffers (f.reads prior)))
        rep reads elem3 fam3
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      exact compErrL rfl (sources (work stopped (fun _ _ => .inl rfl)) keep3 (paid slots3)) hAR1 hid1 hA1 hwq hW0 hS13 hcs3 hl3 hafin hx
        ⟨elementErr_demE h3 hd,operandNeed_of_dem (elementErr_demE h3 hd) (by
          rintro Φ l fb rfl
          simp [RecordJoin.elemList?,elemReads] at hd)⟩ hu
    | Ok u3 =>
    obtain ⟨⟨CE, hCE, sE⟩, fin3, hP3⟩ := hok3 rfl
    have path3 := ruleNext hf hl3 hw3 path2 (fun cost f prior =>
        .element call3 (work3 f.plan cost.buffers f.buffers (f.reads prior)))
      hCE hP3 elem3 fam3
    rw [branch_ok', bind_ok]
    have hN3 : W3.ctx.program.exprs.nodes.val = nodes := by rw [hctx3]; exact hc.nodes.symm
    -- `pick_rules`
    step with with_call (pick_rules_L E h64 hf hwe hN3 hw3 hcs3 hl3 hp3 hCE hP3 (fun q h => fund q h.need) r8)
      as ⟨r4, W4, heap4, rep3, reads4, call4, work4, hq4⟩
    obtain ⟨hcs4, ps4, alloc4, hS4, hl4, hok4, herr4⟩ := hq4
    have h4 : WorldRep nodes heap4 W4 w wid ps4 T := hS4.1.rep
    have hw4 := hS4.1.wf
    have hctx4 : W4.ctx = W.ctx := hS4.1.ctx.trans hctx3
    have hp4 := heapExtends_place hS4.1.ext hp3
    have slots4 : ReadSlots nodes W.ctx w wid T operands ps2 ps4 := by
      apply slots3.trans
      rw [← hctx3]
      apply alloc4.map
      intro q atQ
      have dem : DemE w π q := .inl (pickErr_demands h4 hreach atQ)
      exact ⟨dem,operandNeed_of_dem dem (by
        rintro Φ l fb rfl
        simp [pickReads,Expr.picksFrom?] at atQ)⟩
    have keep4 := keep3.trans hS4.1.pre
    have hS14 := hS13.trans hS4
    have fam4 := placesOf_mono (hS3.trans hS4).1.pre hfam2
    have elem4 := thunksOf_mono (hS3.trans hS4).1.ext hel2
    cases r4 with
    | Err e =>
      obtain ⟨⟨C,S,rep,reads⟩,σ,hx,hu,hd⟩ := herr4 e rfl
      have stopped := ruleNext hf hl4 hw4 path3 (fun cost f prior =>
        .pick call4 (work4 f.plan cost.buffers f.buffers (f.reads prior)))
        rep reads elem4 fam4
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      exact compErrL rfl (sources (work stopped (fun _ _ => .inl rfl)) keep4 (paid slots4)) hAR1 hid1 hA1 hwq hW0 hS14 hcs4 hl4 hafin hx
        ⟨Or.inl (pickErr_demands h4 hreach hd),operandNeed_of_dem (Or.inl (pickErr_demands h4 hreach hd)) (by
          rintro Φ l fb rfl
          simp [pickReads,Expr.picksFrom?] at hd)⟩ hu
    | Ok u4 =>
    obtain ⟨⟨CP, hCP, sP⟩, fin4, hP4⟩ := hok4 rfl
    have path4 := ruleNext hf hl4 hw4 path3 (fun cost f prior =>
        .pick call4 (work4 f.plan cost.buffers f.buffers (f.reads prior)))
      hCP hP4 elem4 fam4
    rw [branch_ok', bind_ok]
    have hN4 : W4.ctx.program.exprs.nodes.val = nodes := by rw [hctx4]; exact hc.nodes.symm
    -- `body_rules`
    step with with_call (body_rules_L E h64 hf hwe hN4 hw4 hcs4 hl4 hp4 hCP hP4
        elem4 (by omega) (fun l b hb => ⟨fund _ (.inr (.bodyList hb)),fun own => fund _ (.inl (.read own))⟩) r8)
      as ⟨r5, W5, heap5, rep4, reads5, el1, call5, work5, hq5⟩
    obtain ⟨hcs5, ps5, u5, hu5, alloc5, hS5, hl5, hfam5, hok5, herr5⟩ := hq5
    have h5 : WorldRep nodes heap5 W5 w wid ps5 T := hS5.1.rep
    have hw5 := hS5.1.wf
    have hctx5 : W5.ctx = W.ctx := hS5.1.ctx.trans hctx4
    have hp5 := heapExtends_place hS5.1.ext hp4
    have slots5 : ReadSlots nodes W.ctx w wid T operands ps2 ps5 := by
      apply slots4.trans
      rw [← hctx4]
      apply alloc5.map
      intro q atQ
      rcases atQ with ⟨l,b,body,rfl⟩ | own
      · obtain ⟨Φ,x⟩ := π
        have dem := op_list_demands hreach body
        exact ⟨.inl dem,.inr (.bodyList body)⟩
      · exact ⟨.inl (.read (Record.mayReadOwn_mayRead own)),.inl (.read own)⟩
    have keep5 := keep4.trans hS5.1.pre
    have hS15 := hS14.trans hS5
    have fam5 := placesOf_mono (hS3.trans (hS4.trans hS5)).1.pre hfam2
    rw [← hfam5] at fam5
    cases r5 with
    | Err e =>
      obtain ⟨⟨C,S,E,rep,reads,elems⟩,σ,hx,hu,hd⟩ := herr5 e rfl
      have stopped := ruleNext hf hl5 hw5 path4 (fun cost f prior =>
        .body call5 (work5 f.plan cost.buffers f.buffers (f.reads prior)))
        rep reads elems fam5
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      exact compErrL rfl (sources (work stopped (fun _ _ => .inl rfl)) keep5 (paid slots5)) hAR1 hid1 hA1 hwq hW0 hS15 hcs5 hl5 hafin hx
        ⟨Or.inl (bodyErr_demands h5 hreach hd),operandNeed_of_dem (Or.inl (bodyErr_demands h5 hreach hd)) (by
          rintro Φ l fb rfl
          simp [BodyErr,Expr.bodyOp?] at hd)⟩ hu
    | Ok u5' =>
    obtain ⟨⟨CB, hCB, sB⟩, fin5, hP5, hel5⟩ := hok5 rfl
    have path5 := ruleNext hf hl5 hw5 path4 (fun cost f prior =>
        .body call5 (work5 f.plan cost.buffers f.buffers (f.reads prior)))
      hCB hP5 hel5 fam5
    rw [branch_ok', bind_ok]
    have hc5 : WCtx nodes W5.ctx w := by rw [hctx5]; exact hc
    -- `key_rules`
    step with with_call (key_rules_L E h64 hf hwe hKF hc5 hw5 hcs5 hl5 hp5 (OutcomeReach.reached_good hreach)
        hP5 (fun q h => fund q h.need) hRC.key (by omega) r4)
      as ⟨r6, W6, heap6, reads6, call6, work6, hq6⟩
    obtain ⟨hcs6, ps6, u6, hu6, alloc6, hS6, hl6, hok6, herr6⟩ := hq6
    have h6 : WorldRep nodes heap6 W6 w wid ps6 T := hS6.1.rep
    have hw6 := hS6.1.wf
    have hctx6 : W6.ctx = W.ctx := hS6.1.ctx.trans hctx5
    have hp6 := heapExtends_place hS6.1.ext hp5
    have slots6 : ReadSlots nodes W.ctx w wid T operands ps2 ps6 := by
      apply slots5.trans
      rw [← hctx5]
      apply alloc6.map
      intro q atQ
      have dem : Demands w π q := by
        rcases atQ with ⟨l,hk,rfl⟩ | key
        · exact keyErr_demands h6 hreach ⟨l,hk,.inl rfl⟩
        · exact keyRd_demands h6 key
      exact ⟨.inl dem,operandNeed_of_dem (.inl dem) (by
        rintro Φ l fb rfl
        rcases atQ with ⟨l',off,_⟩ | ⟨l',off,_⟩ <;> simp [keyList?] at off)⟩
    have tail6 := paid slots6
    have keep6 := keep5.trans hS6.1.pre
    have hS16 := hS15.trans hS6
    have hfam6 := placesOf_mono hS6.1.pre fam5
    cases r6 with
    | Err e =>
      obtain ⟨⟨S,reads⟩,σ,hx,hu,hd⟩ := herr6 e rfl
      have stopped := ruleNext hf hl6 hw6 path5 (fun cost f prior =>
        .key call6 (work6 f.plan cost.buffers f.buffers (f.reads prior)))
        (repRep_mono hS6.1.ext hCB) reads (thunksOf_mono hS6.1.ext hel5) hfam6
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      exact compErrL rfl (sources (work stopped (fun _ _ => .inl rfl)) keep6 tail6) hAR1 hid1 hA1 hwq hW0 hS16 hcs6 hl6 hafin hx
        ⟨Or.inl (keyErr_demands h6 hreach hd),operandNeed_of_dem (Or.inl (keyErr_demands h6 hreach hd)) (by
          rintro Φ l fb rfl
          simp [keyList?] at hd)⟩ hu
    | Ok u6' =>
    obtain ⟨fin6', hP6, hKx6⟩ := hok6 rfl
    have path6 := ruleNext hf hl6 hw6 path5 (fun cost f prior =>
        .key call6 (work6 f.plan cost.buffers f.buffers (f.reads prior)))
      (repRep_mono hS6.1.ext hCB) hP6 (thunksOf_mono hS6.1.ext hel5) hfam6
    have fin6 : ∀ ρ ∈ keyFin π, ∃ a, FinRec nodes W6 heap6 ps6 ρ a := fun ρ hρ => by
      obtain ⟨l, hl, rfl⟩ := keyFin_mem hρ
      exact fin6' l hl
    rw [branch_ok', bind_ok]
    have hc6 : WCtx nodes W6.ctx w := by rw [hctx6]; exact hc
    -- the reads given to `elements`
    have a36 := (recOf_agree h3 (hS4.trans (hS5.trans hS6)).toR fin3).2
    have a46 := (recOf_agree h4 (hS5.trans hS6).toR fin4).2
    have a56 := (recOf_agree h5 hS6.toR fin5).2
    have hsup6 : ∀ σ, SupRead w π σ → σ ∈ ps6 := fun σ hσ =>
      (hS3.trans (hS4.trans (hS5.trans hS6))).1.pre.subset (hsup2 σ hσ)
    set rd := readsOf w rds (urOf w π ps6) (recOf nodes W6 heap6 ps6) π with hrdd
    have hrd : ∀ σ, σ ∈ rd ↔ RdOf w rds (recOf nodes W3 heap3 ps3) (recOf nodes W4 heap4 ps4)
        (recOf nodes W5 heap5 ps5) (recOf nodes W6 heap6 ps6) π σ := fun σ =>
      (rdOf_iff a36 (fun ρ hρ => a46 ρ (by rw [pickFin_eq] at hρ; exact hρ)) a56
        (fun _ _ => rfl) hKx6 hsup6 σ).symm
    have hPrd : PlacesOf ps6 reads6 (· ∈ rd) := placesOf_iff hP6 fun σ => (hrd σ).symm
    have hrdD : ∀ ρ ∈ rd, Demands w π ρ := fun ρ hρ =>
      rdOf_demands hreach hSH h3 h4 h5 h6 ρ ((hrd ρ).mp hρ)
    have readRoute : ∀ q ∈ rd, DemE w π q ∧ OperandNeed w π q := by
      intro q atQ
      have dem : DemE w π q := .inl (hrdD q atQ)
      refine ⟨dem,operandNeed_of_dem dem ?_⟩
      rintro Φ l fb rfl
      have atRead := (hrd _).mp atQ
      simp [RdOf,elemReads,RecordJoin.elemList?,pickReads,Expr.picksFrom?,bodyReads,Expr.bodyOp?,KeyRd,keyList?] at atRead
      rcases atRead with own | supplied
      · exact .inl (.read (stepHyp_own hSH own))
      · obtain ⟨Φ',l',fb',D,m,rv,f,rs,eq,arg,defn,member,req,shape,named,unit,there⟩ := supplied
        cases eq
        exact .inl (.read (.supplied arg defn member req shape named unit there))
    -- the charge of the elements
    have fin4' : ∀ ρ ∈ pickFin (recOf nodes W4 heap4 ps4) π, ∃ a, FinRec nodes W4 heap4 ps4 ρ a :=
      fun ρ hρ => by rw [pickFin_eq] at hρ; exact fin4 ρ hρ
    have hCB6 : RepRep nodes heap6 rep4 CB := repRep_mono hS6.1.ext hCB
    have hER : ElemsRep w π CB :=
      ⟨C, rds, CG, CE, CP, recOf nodes W3 heap3 ps3, recOf nodes W4 heap4 ps4,
        recOf nodes W5 heap5 ps5, hsets, sG, sE, sP, sB,
        fun ρ hρ => finRec_exactR h3 (fin3 ρ hρ).choose_spec,
        fun ρ hρ => finRec_exactR h4 (fin4' ρ hρ).choose_spec,
        fun ρ hρ => finRec_exactR h5 (fin5 ρ hρ).choose_spec⟩
    have hKel := hRC.elems CB hER (listsOf_nodup_of_repRep hw6 hCB6)
    -- `elements`
    step with with_call (elements_L E h64 hf hwe hQW hreach hc6 hw6 hcs6 hl6 hp6 hPrd readRoute hCB6
        (thunksOf_mono hS6.1.ext hel5) hfam6 (fun q h => fund q (h.need hQW hreach)) hRC.mem hRC.last hRC.find
        (by omega) r4)
      as ⟨r7, W7, heap7, el2, call7, work7, hq7, family⟩
    obtain ⟨hcs7, ps7, u7, hu7, hS7, hl7, hok7, herr7⟩ := hq7
    have h7 : WorldRep nodes heap7 W7 w wid ps7 T := hS7.1.rep
    have hw7 := hS7.1.wf
    have hctx7 : W7.ctx = W.ctx := hS7.1.ctx.trans hctx6
    have hp7 := heapExtends_place hS7.1.ext hp6
    have tail7 : RuleTail nodes W.ctx w wid T π ps2 ps7 := by
      intro q mem
      rcases family ps7 h7 q mem with held | produced
      · exact (slots6 q held).imp_right fun ⟨operand,⟨dem,need⟩,dest⟩ => ⟨operand,dem,need,dest⟩
      · exact .inr (hctx6 ▸ produced)
    have keep7 := keep6.trans hS7.1.pre
    have hS17 := hS16.trans hS7
    cases r7 with
    | Err e =>
      obtain ⟨⟨E,F,elems,fam⟩,σ,hx,hu,hd⟩ := herr7 e rfl
      have stopped := ruleNext hf hl7 hw7 path6 (fun cost f prior =>
        .elements call7 (f.elements prior (work7 f.plan cost.buffers f.buffers)))
        (repRep_mono hS7.1.ext hCB6) (placesOf_mono hS7.1.pre hP6) elems fam
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      exact compErrL rfl (sources (work stopped (fun _ _ => .inl rfl)) keep7 tail7) hAR1 hid1 hA1 hwq hW0 hS17 hcs7 hl7 hafin hx
        ⟨.inl (elemsFin_demands hQW h7 hreach hrdD hd),
          operandNeed_of_dem (.inl (elemsFin_demands hQW h7 hreach hrdD hd)) (by
            rintro Φ l fb rfl
            simp [elemsFin,memberFin,pickFin,endFin,endKind,findFin,findKind,Expr.picksFrom?,passSrc] at hd
            exact (readRoute _ hd.1).2)⟩ hu
    | Ok u7' =>
    obtain ⟨fin7, hel7, hfam7⟩ := hok7 rfl
    have path7 := ruleNext hf hl7 hw7 path6 (fun cost f prior =>
        .elements call7 (f.elements prior (work7 f.plan cost.buffers f.buffers)))
      (repRep_mono hS7.1.ext hCB6) (placesOf_mono hS7.1.pre hP6) hel7 hfam7
    have leafSlots (leaf : LeafW w π) : ps7 = ps := by
      have emptyReads : rds = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ mem =>
        leaf_noRead leaf (mayReadOwn_mayRead (stepHyp_own hSH mem))
      have empty : reads6.items.val = [] := hPrd.empty_items fun x mem =>
        leaf_no_compute_need leaf (.inl (hrdD x mem))
      rw [(leafCalls hN2 hp2 leaf).element] at call3
      simp only [Result.ok.injEq,Prod.mk.injEq] at call3
      have same3 := call3.2.1.symm
      rw [(leafCalls hN3 hp3 leaf).pick] at call4
      simp only [Result.ok.injEq,Prod.mk.injEq] at call4
      have same4 := call4.2.1.symm
      rw [(leafCalls hN4 hp4 leaf).body] at call5
      simp only [Result.ok.injEq,Prod.mk.injEq] at call5
      have same5 := call5.2.1.symm
      rw [(leafCalls hc5.nodes.symm hp5 leaf).key] at call6
      simp only [Result.ok.injEq,Prod.mk.injEq] at call6
      have same6 := call6.2.1.symm
      have same7 := (leafCalls hc6.nodes.symm hp6 leaf).elements empty call7
      exact (slots_of_same_world h6 h7 hS7.1.pre same7).trans
        ((slots_of_same_world h5 h6 hS6.1.pre same6).trans
        ((slots_of_same_world h4 h5 hS5.1.pre same5).trans
        ((slots_of_same_world h3 h4 hS4.1.pre same4).trans
        ((slots_of_same_world h2 h3 hS3.1.pre same3).trans
        ((leafGiven leaf).trans ((emptyLoop emptyReads).trans (leafStep leaf)))))))
    have hgv7 : GivenHeld heap7 π :=
      givenHeld_mono hgv2 ((((hS3.trans hS4).trans hS5).trans hS6).trans hS7).1.ext
    rw [branch_ok', bind_ok]
    have hCB7 : RepRep nodes heap7 rep4 CB := repRep_mono (hS6.trans hS7).1.ext hCB
    step with with_call (rep_is_top_spec hCB7) as ⟨bt,topCall, hbt⟩
    have hext7 : HeapExtends heap heap7 := heapExtends_trans hA1.ext hS17.1.ext
    have hreq7 : RequestRep heap7 W7.ctx.request w.ctx.req := by
      rw [hctx7]; exact Lemma.Machine.requestRep_mono hext7 hw.2.1 hreq hH.wfReq
    have hc7 : WCtx nodes W7.ctx w := by rw [hctx7]; exact hc
    have hr8 : heap7.cells.val.length + 2 ≤ Usize.max := by
      have h1 : heap7.cells.val.length + 0 ≤ S P A N :=
        wl_room hl7 hw7 hf (show u7 + 0 ≤ U.dr π by omega)
      omega
    by_cases hbtt : bt = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hbtt)]
      have htop : ∃ P, CB = .top P := hbt.mp hbtt
      step with with_call (rows_given_cells hwe hc7.nodes hc7.agree hw7 hreq7 hp7 hr8) as
        ⟨b1, heap8,rowsCall, hHS8, hb1, hcs8f, hcl8,rowsTrace⟩
      have hcs8 := hcs8f hcs7
      have hS78 := ReadStep.of_stp_same (P := P) (A := A) (N := N) (stpF_heap h7 hHS8).1.toStp
      have hl8 : WL nodes P A N U heapB w wid T (rs1 ++ [(π, u7 + rgCost w π)]) W7 heap8 ps7 :=
        wl_bump hl7 hHS8.1 hcl8 (by omega)
      by_cases hb1t : b1 = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb1t), spec_ok]
        have hRGv := hb1.mp hb1t
        exact compOkPostL rfl (sources (work path7 (fun _ f => .inr ⟨rfl,bt,topCall,fun _ =>
          ⟨b1,heap8,rowsCall,rowsStores rowsTrace (givenCounts hf hl8 hS78.wf f.plan).1,(givenCounts hf hl8 hS78.wf f.plan).1,fun no => by
            rw [hb1t] at no; cases no⟩⟩)) keep7 tail7) hAR1 hid1 hA1 hwq (hS17.trans hS78) hcs8 hl8 hafin hsets
          (compute_final (C := C) (rds := rds) (π := π) (rd := rd) h2 h3 h4 h5 h6 h7 hS3.toR hS4.toR hS5.toR hS6.toR hS7.toR
            hS78.toR fin2 fin3 fin4' fin5 fin6 hKx6 fin7 hsup2 hrd sG sE sP sB hCB7 hel7
            (placesOf_iff (placesOf_mono hS78.1.pre hfam7) fun σ =>
              ⟨fun h => Or.inl h, fun h => h.resolve_right fun ⟨⟨_, hng⟩, _⟩ => hng hRGv⟩)
            hP6 hb) (givenHeld_mono hgv7 hS78.1.ext) leafSlots
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb1t)]
        have hnRG : ¬ QueryDepthW.Family.RowsGiven w π := fun h => hb1t (hb1.mpr h)
        have hw8 := hS78.1.wf
        have hp8 := heapExtends_place hS78.1.ext hp7
        step with with_call (id_hit_L hf hwe hw8 hl8 hp8 (wl_places hl8 π (hS17.1.pre.subset (List.mem_of_getElem? hid1))) (by omega))
          as ⟨i4, W8,idCall, ps8, hit, hS89, hid9, hl9⟩
        have hl9S := wl_load hl9 hw8 hf
        unfold wlR at hl9S
        step with with_call (placesOf_insert (placesOf_mono (hS78.trans hS89).1.pre hfam7) hid9 (by omega))
          as ⟨u9, fams,insertCall, hfamz⟩
        have same := hit (hS17.1.pre.subset (List.mem_of_getElem? hid1))
        exact compOkPostL rfl (sources (work path7 (fun cost f => .inr ⟨rfl,bt,topCall,fun _ =>
          ⟨b1,heap8,rowsCall,rowsStores rowsTrace (givenCounts hf hl8 hw8 f.plan).1,(givenCounts hf hl8 hw8 f.plan).1,fun _ =>
            ⟨i4,W8,u9,fams,idCall,insertCall,f.insert (f.families (path7 cost f).last) insertCall hfamz
              ((length_le_card hl9.choose_spec.ledger.psNodup hl9.choose_spec.ledger.places).trans hf.places)⟩⟩⟩)) (keep7.trans hS89.1.pre) (by rw [same]; exact tail7)) hAR1 hid1 hA1 hwq ((hS17.trans hS78).trans hS89) hcs8 hl9 hafin hsets
          (compute_final (C := C) (rds := rds) (π := π) (rd := rd) h2 h3 h4 h5 h6 h7 hS3.toR hS4.toR hS5.toR hS6.toR hS7.toR
            (hS78.trans hS89).toR fin2 fin3 fin4' fin5 fin6 hKx6 fin7 hsup2 hrd sG sE sP sB hCB7
            hel7 (placesOf_iff hfamz fun σ => or_congr Iff.rfl
              ⟨fun h => ⟨⟨htop, hnRG⟩, h⟩, fun h => h.2⟩) hP6 hb)
          (givenHeld_mono hgv7 (hS78.trans hS89).1.ext)
          (fun leaf => (hit (hS17.1.pre.subset (List.mem_of_getElem? hid1))).trans (leafSlots leaf))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hbtt), spec_ok]
      have hntop : ¬ ∃ P, CB = .top P := fun h => hbtt (hbt.mpr h)
      exact compOkPostL rfl (sources (work path7 (fun _ _ => .inr ⟨rfl,bt,topCall,fun yes => (hbtt yes).elim⟩)) keep7 tail7) hAR1 hid1 hA1 hwq hS17 hcs7 hl7 hafin hsets
        (compute_final (C := C) (rds := rds) (π := π) (rd := rd) h2 h3 h4 h5 h6 h7 hS3.toR hS4.toR hS5.toR hS6.toR hS7.toR
            (StpF.refl hw7 h7).toR fin2 fin3 fin4' fin5 fin6 hKx6 fin7 hsup2 hrd sG sE sP sB hCB7 hel7
          (placesOf_iff hfam7 fun σ =>
            ⟨fun h => Or.inl h, fun h => h.resolve_right fun ⟨⟨ht, _⟩, _⟩ => hntop ht⟩)
          hP6 hb) hgv7 leafSlots

/-- **The ghost set at `π`** (rd-run-16): a ghost exempt at `π` with the ghost of `π` replaced by
`L`, when the runs at `π` are within the places asked and `L`, distinct, `L` holds no place asked and
places `π` may stop at, and a ghost at `π` means a run at the places asked ended `Ok`. -/
theorem ghost_at {SD : Place → List Place → Prop} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {ps : List Place} {rs : Runs} {eg : Place → List Place}
    {π : Place} (h : GhostInv nodes SD w heap W ps rs eg (· = π)) (L : List Place)
    (hrun : ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), ps[i]? = some π →
      W.finished.val[i]? = some false → W.asked.val[i]? = some v →
      ∃ gs, List.Forall₂ (PlaceRep nodes heap) v.val gs ∧ cnt π rs ≤ (ownAsked w π gs).length + L.length ∧
        (∀ x ∈ L, x ∉ gs) ∧ (L ≠ [] → SD π gs))
    (hnd : L.Nodup) (hdem : ∀ x ∈ L, RetryStop w π x) (hπ : π ∈ ps)
    (hwait : ∀ i : Nat, ps[i]? = some π → W.finished.val[i]? = some false → L ≠ [] →
      W.waiting.val[i]? = some true) :
    GhostInv nodes SD w heap W ps rs (Function.update eg π L) (fun _ => False) := by
  refine ⟨fun i ρ v hi hf _ hv => ?_, fun ρ => ?_, fun ρ => ?_, fun ρ hρ => ?_,
    fun i ρ hi hf hn => ?_⟩
  · by_cases e : ρ = π
    · subst e; rw [Function.update_self]; exact hrun i v hi hf hv
    · rw [Function.update_of_ne e]; exact h.run i ρ v hi hf e hv
  · by_cases e : ρ = π
    · subst e; rw [Function.update_self]; exact hnd
    · rw [Function.update_of_ne e]; exact h.nodup ρ
  · by_cases e : ρ = π
    · subst e; rw [Function.update_self]; exact hdem
    · rw [Function.update_of_ne e]; exact h.dem ρ
  · have e : ρ ≠ π := fun e => hρ (e ▸ hπ)
    rw [Function.update_of_ne e]; exact h.out ρ hρ
  · by_cases e : ρ = π
    · subst e; rw [Function.update_self] at hn; exact hwait i hi hf hn
    · rw [Function.update_of_ne e] at hn; exact h.wait i ρ hi hf hn

open Lemma.Ir.OutcomeReach in
/-- **`World::compute` meets `ComputeLedger`** (rd-run-16, `computeSpec_R` in the ledger): for the
places of `Pc` that are their own canonical places, reached, good, with the distinct stops and
completion covered by `U.mult`, with the charge of a run (`RunCharge`)
and funding for its operand reads. The runs left come from the ghost
(`ghost_budget`); the ghost after the call from the runs of the call (`CompRunsP`): kept and exempt
at `π` on `Ok`; on a step error the ghost of `π` is empty (no run at the places asked ended `Ok`);
on a rule error it gains the place of the error, which is not asked and not finished. The record's
families come from its element sources (`compOk_famSrc`), and at the size of a unit they are the
place alone (`aCompute_families_sizeOf`). The determinism of the step is the conjunct `StepDone w`
of `AbstractStepSpecG` (sl-run-9, sl-run-18). -/
theorem computeLedger_L {L : Limits} (E : Demand.Env w A L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : StaticFits P A N U Dr heapB) (bound : SlotBound P A N U) (hPw : w.ctx.prog = P)
    (hQW : QueryAStep.QWorld w A) (hFU : QueryDepthW.Family.FamilyUnobserved w A)
    (FW : QueryDepthW.Family.FamWorld w A L) (hrows : RowsPinned w)
    (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust) (hset : Setup w.ctx w.ctx.ann L)
    {K : Nat} (hKF : KeyFit w A K)
    {Da Kg Kel Dk Dm De Df : Place → Nat} {Wu : Key → Prop}
    {ctx : eval.context.Ctx} {Og : Place → List SObj}
    (hAS : QueryAStep.OwnStepSpecG nodes ctx w A N Da Og)
    (hOg : ∀ π ∈ U.runs, ∀ x ∈ Og π, x ∈ U.obj)
    (hc : WCtx nodes ctx w) (hann : AnnRep ctx.annotations w.ctx.prog w.ctx.ann)
    (hwp : WfProgram ctx.program) (hwa : WfAnnotations ctx.annotations)
    (hN : nodes = ctx.program.exprs.nodes.val) (hord : ReqOrdered ctx) (ho : OpenOf w wid)
    {G : List Key → Prop} {Pc : List Key → Place → Prop}
    (hwalk : ∀ T, G T → WalkWildF nodes P A N (U.current T) heapB ctx w wid T (FundedUnit (U.current T) w Wu))
    (hPc : ∀ T π, G T → Pc T π → Done w T π π →
      Reached w A π ∧ GoodP w A π ∧ retryMult w π ≤ U.mult π ∧
      RunCharge U w Da Kg Kel Dk Dm De Df π ∧ GivenObjects U w Wu π ∧ GivenRoots U T π ∧
      U.runAt T π ∧ ∀ p, OperandNeed w π p → p ∈ U.slots T) :
    ComputeLedger nodes P A N U heapB ctx w A wid (QueryAStep.StepDone w) G Pc := by
  intro W heap ps T rs ob eg p π hctx hreq hw hcs h hgh heg hG hp hπ hd hPπ hwait hwant hwt hunf
    hask hroom
  obtain ⟨hreach, hgood, hm, hRC, objects, roots, paid, fund⟩ := hPc T π hG hPπ hd
  subst hctx
  have hH : WHeap nodes W.ctx heap w := ⟨hann, hwp, hwa, wfRequest_of hord hreq, hN⟩
  obtain ⟨i0, hi0⟩ := List.getElem?_of_mem hπ
  obtain ⟨F, stops, card⟩ := retryCover E hgood
  have hF := fun σ => (stops σ).mp
  have hrun := ghost_budget hgh h.rep hH.wfExprs hw hi0 (hunf i0 hi0) (fun h => h) hF (card.le.trans hm)
  refine spec_mono (compute_L E h64 (hf.current bound T) hPw hQW hFU hrep hδ hset hKF hAS hOg hord (hwalk T hG) hc
    hH hreq ho hw ⟨ob, h⟩ hcs hp hπ hwt hask hreach hwant hF {hRC with} objects roots paid fund
    hrun hroom) ?_
  rintro ⟨r, W', heap'⟩ ⟨id, ps', hid, ⟨raw,atRaw,source⟩, hA, hcs', ⟨rs', ⟨ob', hl'⟩, hAR⟩, hres⟩
  dsimp only at hA hcs' hl' hAR hres ⊢
  have hnd : ps'.Nodup := hA.rep.table.2.1
  have hidx : ∀ i : Nat, ps'[i]? = some π → i = id := fun i hi => idx_eq hnd hi hid
  rw [hidx i0 (getElem?_of_prefix hA.pre hi0)] at hi0
  -- the places asked at `π` before and after the call
  obtain ⟨v0, hv0⟩ : ∃ v0, W.asked.val[id]? = some v0 :=
    ⟨_, List.getElem?_eq_getElem (by rw [h.rep.askedLen]; exact (List.getElem?_eq_some_iff.mp hi0).1)⟩
  obtain ⟨gs0, hgs0, hc0, hdis0, hsd0⟩ := hgh.run id π v0 hi0 (hunf id hi0) (fun h => h) hv0
  obtain ⟨v, gs, hv, hgs, hpre, offset, hQ⟩ := hAR v0 gs0 hv0 hgs0
  have hlen : gs0.length ≤ gs.length := hpre.length_le
  have before := asked_split w π gs0
  have after := asked_split w π gs
  have hRF : ∀ ρ, ρ ≠ π → cnt ρ rs' = cnt ρ rs := by
    cases r with
    | Ok _ => exact hQ.1.1
    | Err _ =>
      rcases hQ with hQ | hQ
      · exact hQ.1.1
      · exact hQ.1.1.1
  have g1 : GhostInv nodes (QueryAStep.StepDone w) w heap' W' ps' rs' eg (· = π) :=
    ghost_keep hgh h.rep hl'.rep hA.ext hA.pre hA.keeps.1 hA.keeps.2.2.1
      (fun i v' hi hv' => hA.asked i v' (fun he => hi π (by rw [he]; exact hi0) rfl) hv')
      (fun _ h => h.elim) hRF (fun ρ hρ => hRF ρ (fun e => hρ (e ▸ hπ)))
  -- the places asked at `π` after the call are those of `gs`
  have hask' : ∀ (i : Nat) (v' : alloc.vec.Vec eval.outcome.Place), ps'[i]? = some π →
      W'.asked.val[i]? = some v' → v' = v := fun i v' hi hv' => by
    rw [hidx i hi, hv] at hv'
    exact (Option.some.inj hv').symm
  have hwait' : ∀ i : Nat, ps'[i]? = some π → W'.waiting.val[i]? = some true := fun i hi => by
    obtain ⟨k, hk⟩ := hA.keeps.2.2.1
    rw [hidx i hi]
    show W'.waiting.val[id]? = some true
    rw [show W'.waiting.val = W.waiting.val ++ List.replicate k false from hk]
    exact getElem?_append_of (hwt id hi0)
  refine ⟨hA.ext, hA.wf, hcs', hA.ctx, hA.memo, hA.keeps, hA.fm, hA.nd, hA.recs, fun i v' hi hv' => hA.asked i v'
    (fun he => hi (by rw [he]; exact hi0)) hv', ps', rs', ob', hA.pre,
    hl', ⟨raw,atRaw,source⟩, hA.reads, ?_, ?_⟩
  · intro j slot
    have eq := hidx j slot
    subst j
    have nd := forall₂_placeRep_nodup hH.wfExprs hA.wf hgs (hl'.rep.askedNodup id v hv)
    have cap := (RoomLedger.length_le_card hl'.ledger.psNodup hl'.ledger.places).trans (bound T)
    refine ⟨v,hv,?_,?_⟩
    · cases r with
      | Ok rc => rw [hres.2.1,hwant]; exact Nat.zero_le _
      | Err x => exact (hres.2.2 v hv).1
    rw [hgs.length_eq]
    refine le_trans (nd.length_le_of_subset ?_) cap
    intro σ mem
    obtain ⟨x,inside,rep⟩ := QueryAStep.forall₂_mem_right' hgs mem
    cases r with
    | Ok rc =>
      obtain ⟨τ,j,rp,atJ,-⟩ := hres.2.2.1 v hv x inside
      cases placeRep_eq rep rp
      exact List.mem_of_getElem? atJ
    | Err q =>
      rcases (hres.2.2 v hv).2 x inside with need | ⟨τ,j,rp,atJ,-⟩
      · rcases List.mem_cons.mp need with rfl | more
        · obtain ⟨τ,rp,_,u⟩ := hres.1
          cases placeRep_eq rep rp
          exact u.mem
        obtain ⟨τ,rp,_,atT⟩ := hres.2.1 x more
        cases placeRep_eq rep rp
        exact atT
      cases placeRep_eq rep rp
      exact List.mem_of_getElem? atJ
  cases r with
  | Ok rc =>
    obtain ⟨leafSlots, hwq, hfin, hgv, C, rds, hsets, hok⟩ := hres
    have hg (σ : Place) (hm : σ ∈ gs) :
        (∃ p, PlaceRep nodes heap' p σ) ∧ ARec.Rep w σ (recOf nodes W' heap' ps' σ) := by
      obtain ⟨p, hp, hσ⟩ := QueryAStep.forall₂_mem_right' hgs hm
      obtain ⟨σ', j, hσ', hj, hf⟩ := hfin v hv p hp
      obtain rfl := placeRep_eq hσ' hσ
      exact ⟨⟨p, hσ⟩, (finRec_of hl'.rep hj hf).2⟩
    have hframes : FormFrames nodes heap' w π := by
      intro σ hm
      have hmem : σ ∈ gs := by
        cases hm with
        | «name» h => exact (QueryAStep.stepDone_members (fun ρ hρ => (hg ρ hρ).2)
            (by simp [Place.IsElement]) hQ.2.1).1 _ _ rfl h
        | project hj h => exact (QueryAStep.stepDone_members (fun ρ hρ => (hg ρ hρ).2)
            (by simp [Place.IsElement]) hQ.2.1).2 _ _ _ _ _ _ rfl hj h
      obtain ⟨p, hp⟩ := (hg σ hmem).1
      exact ⟨p.frame.val, hp.1⟩
    obtain ⟨a, hra, har, hfs⟩ := compOk_famSrc hFU FW hrows hl'.rep hgood hsets hok
    obtain ⟨a', hra', -, hsz⟩ := compOk_sizeFams hFU FW hrows hl'.rep hgood hsets hok
    have e : a' = a := recordRep_fun hra' hra
    subst e
    exact ⟨leafSlots, g1, hwq, hgv, hframes, a', hra', har, hfs, hsz⟩
  | Err x =>
    obtain ⟨⟨σ, hσ, hdσ, hu⟩, hy, hfo⟩ := hres
    refine ⟨σ, hσ, hdσ, hu, fun y hy' => Or.inr (hy y hy'), fun i v' hi hv' => ?_, ?_⟩
    · rw [hidx i hi] at hv'
      exact (hfo v' hv').2
    change AStepRunsErr (QueryAStep.StepDone w) π rs gs0 gs rs' ∨
      (AStepRunsOk (QueryAStep.StepDone w) π rs gs0 gs rs' ∧ ∀ σ', PlaceRep nodes heap' x σ' → σ' ∉ gs) at hQ
    rcases hQ with ⟨hRFe, hnsd⟩ | ⟨⟨hRFo, hsd, hsd0'⟩, hnot⟩
    · -- a step error: no run at the places asked ended `Ok`, so `π` has no ghost
      have he0 : eg π = [] := by
        by_contra hne
        exact hnsd (hsd0 hne)
      refine ⟨Function.update eg π [], ghost_at g1 []
        (fun i v' hi _ hv' => ?_) List.nodup_nil (fun _ h => absurd h List.not_mem_nil)
        (hA.pre.subset hπ) (fun _ _ _ h => absurd rfl h), fun ρ hρ => Function.update_of_ne hρ _ _,
        fun x hx => by rw [Function.update_self] at hx; exact absurd hx List.not_mem_nil⟩
      rw [hask' i v' hi hv']
      have := hRFe.2
      rw [he0, List.length_nil] at hc0
      refine ⟨gs, hgs, by rw [List.length_nil]; omega, fun _ h => absurd h List.not_mem_nil,
        fun h => absurd rfl h⟩
    · -- a rule error after a run that ended `Ok`: `π` gains the place of the error
      have hσe : σ ∉ eg π := fun hm => by
        obtain ⟨j, hj, hfj⟩ := heg σ hm
        have := hu j (getElem?_of_prefix hA.pre hj)
        rw [hA.keeps.1 j hfj] at this
        cases this
      refine ⟨Function.update eg π (eg π ++ [σ]), ghost_at g1 (eg π ++ [σ])
        (fun i v' hi _ hv' => ?_)
        (List.nodup_append.mpr ⟨hgh.nodup π, List.nodup_singleton σ, fun a ha b hb e => by
          rw [List.mem_singleton] at hb
          subst hb
          subst e
          exact hσe ha⟩)
        (fun y hy => by
          rcases List.mem_append.mp hy with hy | hy
          · exact hgh.dem π y hy
          · rw [List.mem_singleton] at hy; subst hy; exact hdσ)
        (hA.pre.subset hπ) (fun i hi _ _ => hwait' i hi),
        fun ρ hρ => Function.update_of_ne hρ _ _, fun y hy => by
          rw [Function.update_self] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact Or.inl hy
          · exact Or.inr (List.mem_singleton.mp hy)⟩
      rw [hask' i v' hi hv']
      have hcnt := hRFo.2
      refine ⟨gs, hgs, ?_, fun y hy => ?_, fun _ => hsd⟩
      · rw [List.length_append, List.length_singleton]
        by_cases he : eg π = []
        · rw [he, List.length_nil] at hc0 ⊢
          omega
        · have e := hsd0' (hsd0 he)
          subst e
          omega
      · rcases List.mem_append.mp hy with hy | hy
        · have hne : eg π ≠ [] := List.ne_nil_of_mem hy
          rw [hsd0' (hsd0 hne)]
          exact hdis0 y hy
        · rw [List.mem_singleton] at hy
          subst hy
          exact hnot y hσ

end Lemma.Link.QueryWorld
