module

public import Proofs.Query.RustLists1FindSpec

/-! Item 1: **`find_spec`**, the whole `find` of
`astep/lists.rs` over one list `v` of its list place, a place with the one outcome `v` (`hpin`).

The element places (`element_places_with_storage`), the scan (`find_conditions_spec`), the forced elements
(`find_candidates_spec`), `find_reads` over the conditions looked at (`find_reads_prefix_spec`), then:
when there is a condition and none is read, nothing (and the abstract step has no run); else the
tail (`find_tail_spec`). An error is the first place the scan or the forcing needs that is not given
(`FindErr`); the gathered set is then unchanged. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

open Lemma.plan.occurrences.Direct.Insts

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- The sizes of the reps given are bounded by the cells of the heap. -/
theorem given_size {rr : eval.query.astep.ReadReps} {gv : List Place} {R : Place → ARec}
    (h : ReadRepsRep nodes heap rr gv R) :
    ∀ ρ ∈ gv, (R ρ).rep.size ≤ 3 * heap.cells.val.length := fun _ hρ =>
  let ⟨_, _, hr⟩ := Lemma.Ir.FFold.forall₂_right_mem h.2 hρ
  Lemma.Link.WorldEnsure.repRep_size hr

open Lemma.eval.query.astep

/-- After row construction, the two scans can suspend independently.
    An empty run with predicates contributes no reads. -/
def findAfter {M : Type} (buffer : eval.steps_lists.FindBuffer M) (ids : eval.table.IndexBuffer M)
    (places : plan.typing.Slot M eval.outcome.Place) (reps : plan.typing.Slot M eval.query.table.Rep)
    (flags : plan.typing.Slot M Bool) (items : plan.typing.Slot M Candidate)
    (h : eval.heap.Heap) (a : lists.At) (ts : alloc.vec.Vec Usize)
    (ps : alloc.vec.Vec eval.outcome.Place) (g : Gathered) (state : M) :
    Result (core.result.Result Unit eval.query.table.Halt × eval.heap.Heap × Gathered × M) := do
  let (r,s) ← lists.find_conditions ids reps h a.look ps.deref state
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue rs =>
    let (r1,t) ← lists.find_candidates ids flags items h a.look ts.deref rs.deref s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | .Continue pair =>
      let (forced, found) := pair
      let m ← eval.query.decide.find_reads h rs.deref forced.deref
      if alloc.vec.Vec.len ps > 0#usize then
        if m = 0#usize then ok (.Ok (),h,g,t)
        else findTailWith buffer ids places h a ps rs forced found m g t
      else findTailWith buffer ids places h a ps rs forced found m g t
    | .Break e =>
      let out ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame eval.query.table.Halt) e
      ok (out,h,g,t)
  | .Break e =>
    let out ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame eval.query.table.Halt) e
    ok (out,h,g,s)

abbrev directAfter := findAfter Lemma_irEvalSteps_listsFindBuffer directIds
  (Lemma_irPlanTypingSlot eval.outcome.Place) directReps (Lemma_irPlanTypingSlot Bool)
  (Lemma_irPlanTypingSlot Candidate)

theorem after_find_spec {w : Late.World} {«at» : eval.query.astep.lists.At}
    (hN : nodes = «at».ctx.program.exprs.nodes.val)
    (hn : WfExprs nodes) (hroom : ListRoom heap)
    (hE : RaiseEnv «at».ctx w.ctx) {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap «at».look.reps gv R) (hEx : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    {Φ : Ir.Frame} {l cond : Expr} {vI : Usize} {v : Value} {ts : List Thunk}
    (hΦ : FrameRep nodes heap «at».place.frame.val Φ)
    (hrho : PlaceRep nodes heap «at».rho ⟨Φ, l⟩)
    (hx : ValueRep nodes heap vI.val v) (hv : v.asList? = some ts)
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hch : ¬ w.Changes ⟨Φ, l⟩)
    {g : eval.query.astep.Gathered} {Ag : ARep} {rs : List Place} {any : Bool}
    {T : Outcome → Prop} (hg : GatheredRep nodes heap g Ag rs any) (hAg : Exact (Clo T) Ag)
    (hroomR : rs.length + 2 * ts.length + 3 ≤ Usize.max)
    {heap1 : eval.heap.Heap} {tv : alloc.vec.Vec Usize} {pv : alloc.vec.Vec eval.outcome.Place}
    (hG1 : Grew nodes heap heap1 (3 * ts.length))
    (htv : List.Forall₂ (fun (i : Usize) t => ThunkRep nodes heap1 i.val t) tv.val ts)
    (hpv : List.Forall₂ (PlaceRep nodes heap1) pv.val (elementPlaces (.find l cond) Φ ts cond)) :
    directAfter heap1 «at» tv pv g () ⦃ r =>
      (∀ e, r.1 = .Err e → ∃ q, e = .Need q ∧ r.2.2.1 = g ∧ Grew nodes heap r.2.1 (3 * ts.length) ∧
        FindErr nodes r.2.1 gv R (elementPlaces (.find l cond) Φ ts cond) ts q) ∧
      (∀ u, r.1 = .Ok u → Grew nodes heap r.2.1 (3 * ts.length + 3) ∧
        FindOk nodes w R Φ l cond ts Ag rs T r.2.1 r.2.2.1) ∧
      (∀ u, r.1 = .Ok u → FindDone gv R (elementPlaces (.find l cond) Φ ts cond) ts) ⦄ := by
  classical
  set πs := elementPlaces (.find l cond) Φ ts cond with hπs
  set A := πs.map fun ρ => (R ρ).rep with hAdef
  set F := ts.map (forcesB R) with hFdef
  have hπl : πs.length = ts.length := by rw [hπs, elementPlaces_length]
  have hlen : A.length = F.length := by simp [hAdef, hFdef, hπl]
  have hAl : A.length = ts.length := by simp [hAdef, hπl]
  have hn30 : ts.length ≤ stepRoom := hroom.asList_len hx hv
  have hr40 : heap.cells.val.length ≤ heapRoom := hroom.1
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have hszC : ∀ ρ ∈ gv, (R ρ).rep.size ≤ 3 * heap.cells.val.length := given_size hrr
  have hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max := fun ρ h => by
    have := hszC ρ h; omega
  unfold directAfter findAfter
  have hx1 := hG1.1
  have hw1 := hG1.2.1
  have hsm1 : CellsSmall heap1 := hG1.2.2.2 hroom.2
  have hl1 : heap1.cells.val.length ≤ heap.cells.val.length + 3 * ts.length := hG1.2.2.1
  have hrr1 := readRepsRep_mono hx1 hrr
  have hg1 := gatheredRep_mono hx1 hg
  have hrho1 := placeRep_mono (nodesMono_refl _) hx1 hrho
  have hΦ1 := heapExtends_frame hx1 hΦ
  -- the scan
  obtain ⟨⟨need,⟨⟩⟩, h0, herr0, hok0⟩ := spec_imp_exists
    (find_conditions_spec (look := «at».look) hn hw1 hrr1 hsz (ps := pv.deref) (πs := πs)
      (by rw [deref_val]; exact hpv) (by omega))
  simp only [h0,bind_ok,uncurry]
  cases need with
  | Err q =>
    simp only [QueryWorld.branch_err',QueryWorld.from_residual_err',bind_ok]
    refine (spec_ok _).mpr ⟨fun q' hq' => ?_, fun u hu => (by cases hu), fun u hu => (by cases hu)⟩
    cases hq'
    obtain ⟨p, k, π, rfl, hk, hπg, htk, hq⟩ := herr0 q rfl
    rw [deref_val] at hq
    have hkl : k < (fScan R πs).length := (List.getElem?_eq_some_iff.mp hk).1
    have hπ : πs[k]? = some π := by rw [← fScan_get hkl]; exact hk
    obtain ⟨q', hq', hqr⟩ := Lemma.Link.forall₂_getElem?' hpv hπ
    rw [hq] at hq'
    cases hq'
    exact ⟨p, rfl, rfl, hG1, π, hqr, hπg, Or.inl ⟨k, hk, htk⟩⟩
  | Ok reps =>
    simp only [QueryWorld.branch_ok',bind_ok]
    obtain ⟨hgv0, hrep0⟩ := hok0 reps rfl
    rw [fScan_map] at hrep0
    have hAx : ∀ ρ ∈ fScan R πs, Late.ARec.Rep w ρ (R ρ) := fun ρ h => hEx ρ (hgv0 ρ h)
    have hPl : (findPrefix A).length = (fScan R πs).length := by
      rw [← fScan_map, List.length_map]
    have hAt : (findPrefix A).length ≤ ts.length := by
      have := findPrefix_length_le A; omega
    -- the forced elements
    obtain ⟨⟨need1,⟨⟩⟩, h1, hp1⟩ := spec_imp_exists
      (find_candidates_spec (look := «at».look) hn hw1 hrr1 hsz (tv := tv.deref) (ts := ts)
        (by rw [deref_val]; exact htv) (reps := reps.deref)
        (by rw [deref_val]; exact hrep0) hAt)
    simp only [h1,bind_ok,uncurry]
    cases need1 with
    | Err q =>
      simp only [QueryWorld.branch_err',QueryWorld.from_residual_err',bind_ok]
      refine (spec_ok _).mpr ⟨fun q' hq' => ?_, fun u hu => (by cases hu), fun u hu => (by cases hu)⟩
      cases hq'
      obtain ⟨p, k, ρ, rfl, -, hpend, hρg, hq, hprev⟩ := hp1
      exact ⟨p, rfl, rfl, hG1, ρ, hq, hρg, Or.inr ⟨hgv0, k, hpend, hprev⟩⟩
    | Ok pair =>
      rcases pair with ⟨forced,found⟩
      simp only [QueryWorld.branch_ok',bind_ok]
      obtain ⟨hdl,_,hpg,hfv,hdr⟩ := hp1
      rw [hdl] at hpg hfv
      rw [List.take_length] at hfv
      have hdone : FindDone gv R πs ts := ⟨hgv0, fun j ρ hp => hpg j ρ (by
        obtain ⟨a, -, -, ha, -⟩ := hp
        exact (List.getElem?_eq_some_iff.mp ha).1) hp⟩
      have hF : ∀ j t e Ψ, j < (fScan R πs).length → ts[j]? = some t → t = .pending e Ψ →
          (R ⟨Φ.extend (.find l cond) t (j + 1), cond⟩).rep.mayBool true = true →
          Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩) := by
        intro j t e Ψ hj ht he hb
        subst he
        have hρ : πs[j]? = some ⟨Φ.extend (.find l cond) (.pending e Ψ) (j + 1), cond⟩ := by
          rw [hπs, elementPlaces_get, ht]; rfl
        have ha : (findPrefix A)[j]? =
            some (R ⟨Φ.extend (.find l cond) (.pending e Ψ) (j + 1), cond⟩).rep := by
          rw [← fScan_map, List.getElem?_map, fScan_get hj, hρ]; rfl
        exact hEx _ (hpg j _ (by rw [hPl]; exact hj) ⟨_, e, Ψ, ha, hb, ht, rfl⟩)
      have hfK : ∀ (j : Nat) t, foundAt (findPrefix A) forced.val j = true → ts[j]? = some t →
          fSize R t ≤ 3 * heap.cells.val.length + 1 := by
        intro j t hj ht
        cases t with
        | ready u =>
          have := ofOutcome_size (.val u)
          simp only [fSize]
          omega
        | pending e Ψ =>
          rw [hfv] at hj
          obtain ⟨a, f, ha, -, hb, -⟩ := foundAt_findForced _ _ j hj
          have := hszC _ (hdone.2 j ⟨Ψ, e⟩ ⟨a, e, Ψ, ha, hb, ht, rfl⟩)
          simp only [fSize]
          omega
      -- `find_reads`
      obtain ⟨m, hm, hmv⟩ := spec_imp_exists (find_reads_prefix_spec
        (heap := heap1) (alloc.vec.Vec.deref reps) (alloc.vec.Vec.deref forced) hlen
        (by rw [Lemma.Proofs.deref_val]; exact hrep0) (by rw [Lemma.Proofs.deref_val]; exact hfv))
      rw [hm, bind_ok]
      have hnl : (alloc.vec.Vec.len pv).val = ts.length := by
        show pv.val.length = ts.length
        rw [hpv.length_eq, hπl]
      have hroomH1 : heap1.cells.val.length + 3 < Usize.max := by omega
      have htail : ¬ (0 < ts.length ∧ m.val = 0) → findTail heap1 «at» pv reps forced found m g
          ⦃ r => (∀ e, r.1 = .Err e → ∃ q, e = .Need q ∧ r.2.2.1 = g ∧ Grew nodes heap r.2.1 (3 * ts.length) ∧
              FindErr nodes r.2.1 gv R πs ts q) ∧
            (∀ u, r.1 = .Ok u → Grew nodes heap r.2.1 (3 * ts.length + 3) ∧
              FindOk nodes w R Φ l cond ts Ag rs T r.2.1 r.2.2.1) ∧
            (∀ u, r.1 = .Ok u → FindDone gv R πs ts) ⦄ := by
        intro hrun
        refine spec_mono (find_tail_spec (w := w) hN hn hw1 hsm1 hroomH1 hE hpin hv hch hΦ1 hrho1
          hAx hF hpv hrep0 hfv hdr hdl hmv hrun hg1 hAg hroomR
          (K := 3 * heap.cells.val.length + 1) hfK (by omega)) ?_
        intro r hr
        obtain ⟨hr1, hr2, hr3⟩ := hr
        refine ⟨fun q hq => (by rw [hr1] at hq; cases hq), fun u _ => ⟨hG1.trans hr2, hr3⟩,
          fun _ _ => hdone⟩
      by_cases hn0 : alloc.vec.Vec.len pv > 0#usize
      · simp only [hn0, ↓reduceIte]
        have hn0' : 0 < ts.length := by
          have h1 : (0#usize).val < (alloc.vec.Vec.len pv).val := hn0
          rw [hnl] at h1; simpa using h1
        by_cases hm0 : m = 0#usize
        · have hm0' : m.val = 0 := by rw [hm0]; rfl
          simp only [hm0, ↓reduceIte]
          refine (spec_ok _).mpr ⟨fun q h => (by cases h), fun u _ => ?_, fun _ _ => hdone⟩
          have hno : ∀ o, ¬ StepOut w ⟨Φ, .find l cond⟩ o := by
            intro o ho
            unfold StepOut at ho
            rw [frust_iff hpin hv hch hAx hF o, frust_join hπl hAx o, ← hmv, hm0'] at ho
            unfold FFound FViol at ho
            rcases ho with ⟨j, t, hj, -⟩ | ⟨j, ρ, hj, -⟩ | ⟨-, hnm⟩
            · omega
            · omega
            · unfold noneMatches at hnm
              rw [findReads_prefix A F hlen, ← hmv, hm0', hAl] at hnm
              simp only [Bool.and_eq_true, beq_iff_eq] at hnm
              omega
          refine ⟨(hG1.mono (by omega)), Ag, rs, gatheredRep_any hg1, ?_, by omega, id, ?_⟩
          · refine exact_congr (fun o => clo_congr (fun o => ?_) o) hAg
            simp only [RecordJoin.Union, hno o, or_false]
          · intro ρ
            rw [find_read_scan hpin hv hch hAx hF ρ, ← hmv, hm0']
            simp [hn0']
        · simp only [hm0, ↓reduceIte]
          exact htail (fun ⟨_, h⟩ => hm0 (UScalar.eq_of_val_eq (by rw [h]; rfl)))
      · simp only [hn0, ↓reduceIte]
        have hz : ts.length = 0 := by
          have h1 : ¬ (0#usize).val < (alloc.vec.Vec.len pv).val := hn0
          rw [hnl] at h1
          have h0 : (0#usize).val = 0 := rfl
          omega
        exact htail (fun ⟨h, _⟩ => by omega)

/-- **`find`** of `astep/lists.rs` over the one list `v` of its list place: an error is a place
that the scan or the forcing needs and that is not given (`FindErr`), with the gathered set
unchanged; otherwise `FindOk`: the rep is exact for the closure of what it had joined with the
outcomes of the abstract step at `find`, and the reads are those it had and the reads of the
abstract step. The heap grows by at most three cells per element and three more. -/
theorem find_spec {w : Late.World} {«at» : eval.query.astep.lists.At}
    (hN : nodes = «at».ctx.program.exprs.nodes.val)
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (hroom : ListRoom heap)
    (hE : RaiseEnv «at».ctx w.ctx) {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap «at».look.reps gv R) (hEx : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    {Φ : Ir.Frame} {l cond : Expr} {vI ce : Usize} {v : Value} {ts : List Thunk}
    (hΦ : FrameRep nodes heap «at».place.frame.val Φ)
    (hop : ExprRep nodes «at».place.expr.val (.find l cond)) (hce : ExprRep nodes ce.val cond)
    (hrho : PlaceRep nodes heap «at».rho ⟨Φ, l⟩)
    (hx : ValueRep nodes heap vI.val v) (hv : v.asList? = some ts)
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hch : ¬ w.Changes ⟨Φ, l⟩)
    {g : eval.query.astep.Gathered} {Ag : ARep} {rs : List Place} {any : Bool}
    {T : Outcome → Prop} (hg : GatheredRep nodes heap g Ag rs any) (hAg : Exact (Clo T) Ag)
    (hroomR : rs.length + 2 * ts.length + 3 ≤ Usize.max) :
    eval.query.astep.lists.try_find Lemma_irEvalSteps_listsFindBuffer directIds
      (Lemma_irPlanTypingSlot eval.outcome.Place) directReps (Lemma_irPlanTypingSlot Bool)
      (Lemma_irPlanTypingSlot Candidate) heap «at» vI ce g () ⦃ r =>
      (∀ e, r.1 = .Err e → ∃ q, e = .Need q ∧ r.2.2.1 = g ∧ Grew nodes heap r.2.1 (3 * ts.length) ∧
        FindErr nodes r.2.1 gv R (elementPlaces (.find l cond) Φ ts cond) ts q) ∧
      (∀ u, r.1 = .Ok u → Grew nodes heap r.2.1 (3 * ts.length + 3) ∧
        FindOk nodes w R Φ l cond ts Ag rs T r.2.1 r.2.2.1) ∧
      (∀ u, r.1 = .Ok u → FindDone gv R (elementPlaces (.find l cond) Φ ts cond) ts) ⦄ := by
  unfold eval.query.astep.lists.try_find
  obtain ⟨⟨r0,heap1,⟨⟩⟩, hep, ⟨tv,pv,eq,-,-,hG1,htv,hpv⟩ | ⟨_,_,_,_,bad⟩⟩ :=
    spec_imp_exists (element_places_with_storage _ hw hn hroom «at».place vI ce hx hv hΦ hop hce
      (direct_row_calls _ _ _ _) (state := ()) trivial)
  case inr => contradiction
  dsimp only at eq hG1 htv hpv
  subst r0
  simp only [hep,bind_ok,uncurry,eval.query.astep.lists.allocated,QueryWorld.branch_ok']
  exact after_find_spec hN hn hroom hE hrr hEx hΦ hrho hx hv hpin hch hg hAg hroomR hG1 htv hpv

end Lemma.Link.QueryLists
