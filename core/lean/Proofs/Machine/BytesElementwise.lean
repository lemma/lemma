module
public import Proofs.Machine.BytesFind
public import Proofs.Machine.BytesListSearch

/-! The strict elementwise branch. The input gather survives a suspended scan and
the local search uses its own empty tail. No final read occurs without an outcome. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger

namespace Lemma.Machine.GlobalBytes

def FreshJoin (top : Bool) (g y : Gathered) :=
  ∃ r, (if top then top_rep else final_rep) = ok r ∧ Joined g r y

theorem freshJoin (word : Usize.max = 2^64-1) {nodes h g r y n} (top : Bool)
    (wf : WfHeap nodes h) (cells : h.cells.val.length ≤ 2^55)
    (bound : GatherBound nodes h g n) (size : n ≤ graphLimit) (make : (if top then top_rep else final_rep) = ok r)
    (call : g.join_rep r = ok y) : FreshJoin top g y ∧ GatherBound nodes h y n := by
  have rep : ∃ a, RepRep nodes h r a := by
    cases top
    · obtain ⟨z,eq,valid⟩ := spec_imp_exists (final_rep_spec nodes h)
      cases Result.ok_injective (eq.symm.trans make)
      exact ⟨_,valid⟩
    · obtain ⟨z,eq,valid⟩ := spec_imp_exists (top_rep_spec nodes h)
      cases Result.ok_injective (eq.symm.trans make)
      exact ⟨_,valid⟩
  have built : RepSets Built r := by
    cases top <;> simp only [top_rep,final_rep,Bool.false_eq_true,↓reduceIte] at make
    all_goals
      obtain ⟨x,empty,make⟩ := (bind_eq_ok ..).mp make
      cases Result.ok_injective make
      exact Creator.emptyParts _ empty
  have paid := retainRep word (repRoom_of_rep rep.choose_spec (by omega)) built
  obtain ⟨work,next⟩ := joined word wf cells bound size ⟨rep,paid⟩ call
  exact ⟨⟨r,make,work⟩,next⟩

abbrev EwMid := eval.heap.Heap × DepthTable × Gathered × Bool

def EwWork (a : lists.At) (v : Usize) (h : eval.heap.Heap) (dt : DepthTable)
    (g : Gathered) (top fin all : Bool) (mid : EwMid) :=
  if top then ∃ y, FreshJoin true g y ∧ mid = (h,dt,y,true)
  else ∃ x, (if fin then FreshJoin false g x else x = g) ∧ GatherPoint x ∧
    if all then ∃ values hv dv more y,
      search h dt a.look a.place .Values (listSeed a.rho v) freshMore = ok (.Ok values,hv,dv,more) ∧
      PrefixRun (listSeed a.rho v) a.look a.place .Values h dt (.Ok values,hv,dv,more) ∧
      more = freshMore ∧ (if values.any then Joined x values.rep y else y = x) ∧
      mid = (hv,dv,y,values.any || fin)
    else mid = (h,dt,x,fin)

def EwReturn (rho : eval.outcome.Place) (ps more : ReadVec) (mid : EwMid) (out : ORes) :=
  GatherPoint mid.2.2.1 ∧ ∃ y,
    (if mid.2.2.2 then ∃ x i, mid.2.2.1.read rho = ok x ∧
      elementwise_loop1 x ps 0#usize = ok y ∧ FoldReads ps x y i ∧ i.val = ps.val.length
     else y = mid.2.2.1) ∧ GatherPoint y ∧ out = (.Ok (),mid.1,mid.2.1,y,more)

def ElementwiseRun (h : eval.heap.Heap) (dt : DepthTable) (a : lists.At)
    (v e : Usize) (g : Gathered) (out : ORes) :=
  ∃ ts ps x answer more, ElementVectors h a.place v e ts ps x ∧
    need_in_order a.look.reps ps.deref freshMore = ok (answer,more) ∧
    NeedOrdered a.look.reps ps.deref more ∧
    match answer with
    | .Err p => out = (.Err p,x,dt,g,more)
    | .Ok false => out = (.Ok (),x,dt,g,more)
    | .Ok true => ∃ empty top fin all,
      elementwise_loop0 a.look.ctx.program a.look.ctx.annotations a.look.ctx.tables
        a.look.ctx.request a.look.reps a.look.limit ps false false false true 0#usize =
        ok (empty,top,fin,all) ∧
      if empty then out = (.Ok (),x,dt,g,more)
      else ∃ mid, EwWork a v x dt g top fin all mid ∧ EwReturn a.rho ps more mid out

theorem ewReturn (word : Usize.max = 2^64-1) {nodes h dt y rho more out} {ps : ReadVec}
    {gives : Bool} (cells : h.cells.val.length ≤ 2^55) (len : ps.val.length ≤ 2^30)
    (bound : GatherBound nodes h y 1)
    (call : (if gives then do
          let x ← y.read rho
          let z ← elementwise_loop1 x ps 0#usize
          ok (core.result.Result.Ok (),h,dt,z,more)
        else ok (core.result.Result.Ok (),h,dt,y,more)) = ok out) :
    EwReturn rho ps more (h,dt,y,gives) out := by
  have point := bound.point word cells (by decide)
  refine ⟨point,?_⟩
  cases gives with
  | false =>
    cases Result.ok_injective call
    exact ⟨y,rfl,point,rfl⟩
  | true =>
    simp only [↓reduceIte] at call
    obtain ⟨x,read,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨z,scan,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    have eq := scan
    rw [ew_loop1_eq] at eq
    obtain ⟨i,stop,path,last,-⟩ := foldReads word cells (bound.read read) (by unfold graphLimit; omega) eq
    exact ⟨z,⟨x,i,read,scan,path,stop⟩,last,rfl⟩

theorem elementwiseRun (word : Usize.max = 2^64-1) {P : Program} {A A' N}
    (plan : P.queryRoom A' N ≤ roomCap)
    {w LL ctx h dt limit rr gs R p Φ x l e lI v ts bill sz g out} {vI eI : Usize}
    (E : AStepEnv w A LL ctx h dt limit rr gs R) (kind : EwX x l e)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,x⟩)
    (rho : PlaceRep ctx.program.exprs.nodes.val h {p with expr := lI} ⟨Φ,l⟩)
    (expr : ExprRep ctx.program.exprs.nodes.val eI.val e)
    (val : ValueRep ctx.program.exprs.nodes.val h vI.val v) (list : v.asList? = some ts)
    (pin : ∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v)
    (room : Lists.ListRoom h) (spend : 4*ts.length+3 ≤ bill)
    (prem : EwPrem w A LL (atOf ctx ⟨ctx,rr,limit⟩ p lI) ctx.program.exprs.nodes.val h gs R
      Φ x l e vI v ts freshMore bill sz)
    (count : gs.length ≤ Pid P A' N) (budget : h.cells.val.length + bill ≤ Hcells P A' N)
    (start : GatherBound ctx.program.exprs.nodes.val h g 1)
    (call : elementwise h dt (atOf ctx ⟨ctx,rr,limit⟩ p lI) vI eI g freshMore = ok out) :
    ElementwiseRun h dt (atOf ctx ⟨ctx,rr,limit⟩ p lI) vI eI g out := by
  have cap := room.asList_len val list
  obtain ⟨⟨⟨tv,ps⟩,hv⟩,make,grew,-,places⟩ := spec_imp_exists
    (element_places_spec E.hw E.hn room p vI eI val list place.1 place.2 expr)
  dsimp only at grew places
  have bound := start.extend grew.1
  have len : ps.val.length ≤ 2^30 := by rw [places.length_eq,elementPlaces_length]; exact cap
  have cells : hv.cells.val.length ≤ 2^55 :=
    (recordCounts plan (grew.2.2.1.trans (by omega : h.cells.val.length + 3*ts.length ≤ Hcells P A' N))
      count).1
  have given := readRepsRep_mono grew.1 E.hrr
  have slice : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val hv) ps.deref.val
      (elementPlaces x Φ ts e) := by rw [QueryAStep.deref_val]; exact places
  obtain ⟨⟨answer,more⟩,need,-,-,-,-,ready,-⟩ := spec_imp_exists
    (need_in_order_spec E.hn grew.2.1 given slice freshMore
      (by rw [elementPlaces_length]; simp [freshMore]; omega))
  refine ⟨tv,ps,hv,answer,more,elementVectors val list cap E.hw grew.2.1
      (heapBytes_of_cells grew.2.1 (grew.2.2.2 room.2)
        (VecFits.mono (ledgerIndexFits plan) (by have := grew.2.2.1; omega) le_rfl)) make,need,
    needOrdered (by rw [QueryAStep.deref_val]; exact len) need,?_⟩
  simp only [elementwise,atOf,make,bind_ok,need,Std.uncurry_apply_pair] at call
  cases answer with
  | Err q =>
    simp only [branch_err',from_residual_err',bind_ok] at call
    exact (Result.ok_injective call).symm
  | Ok b =>
    simp only [branch_ok',bind_ok] at call
    cases b with
    | false => exact (Result.ok_injective call).symm
    | true =>
      have allGiven := fun ρ mem => (ready rfl ρ mem).1
      simp only [↓reduceIte] at call
      obtain ⟨⟨empty,top,fin,all⟩,flags,call⟩ := (bind_eq_ok ..).mp call
      refine ⟨empty,top,fin,all,flags,?_⟩
      obtain ⟨f,eq,semantic⟩ := spec_imp_exists
        (ew_loop0_spec E.hn grew.2.1 ctx.program ctx.annotations ctx.tables ctx.request limit
          given places allGiven)
      cases Result.ok_injective (eq.symm.trans flags)
      simp only [foldFlags,Prod.mk.injEq] at semantic
      cases empty with
      | true => exact (Result.ok_injective call).symm
      | false =>
        simp only [Std.uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at call
        obtain ⟨⟨h2,d2,y,gives⟩,act,call⟩ := (bind_eq_ok ..).mp call
        refine ⟨(h2,d2,y,gives),?_⟩
        suffices built : EwWork (atOf ctx ⟨ctx,rr,limit⟩ p lI) vI hv dt g top fin all (h2,d2,y,gives) ∧
            h2.cells.val.length ≤ 2^55 ∧ GatherBound ctx.program.exprs.nodes.val h2 y 1 from
          ⟨built.1,ewReturn word built.2.1 len built.2.2 call⟩
        cases top with
        | true =>
          simp only [↓reduceIte] at act
          obtain ⟨r,make,act⟩ := (bind_eq_ok ..).mp act
          obtain ⟨z,join,act⟩ := (bind_eq_ok ..).mp act
          cases Result.ok_injective act
          obtain ⟨work,next⟩ := freshJoin word true grew.2.1 cells bound (by decide) make join
          exact ⟨⟨y,work,rfl⟩,cells,next⟩
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte] at act
          obtain ⟨x1,add,act⟩ := (bind_eq_ok ..).mp act
          have first : (if fin then FreshJoin false g x1 else x1 = g) ∧
              GatherBound ctx.program.exprs.nodes.val hv x1 1 := by
            split at add
            · rename_i flag
              obtain ⟨r,create,join⟩ := (bind_eq_ok ..).mp add
              rw [ite_eq_left flag]
              exact freshJoin word false grew.2.1 cells bound (by decide) create join
            next flag =>
              cases Result.ok_injective add
              rw [ite_eq_right flag]
              exact ⟨rfl,bound⟩
          have point := first.2.point word cells (by decide)
          cases all with
          | false =>
            cases Result.ok_injective act
            exact ⟨⟨y,first.1,point,rfl⟩,cells,first.2⟩
          | true =>
            simp only [↓reduceIte,lift,bind_ok] at act
            obtain ⟨⟨a,hs,ds,tail⟩,searchCall,act⟩ := (bind_eq_ok ..).mp act
            have gate : EwRuns gs R (elementPlaces x Φ ts e) :=
              ⟨allGiven,semantic.1.symm,semantic.2.1.symm,semantic.2.2.2.symm⟩
            have path := valuesRun word plan E kind place rho val list pin prem gate cap grew count budget searchCall
            cases a with
            | Err q =>
              obtain ⟨arg,-,act⟩ := (bind_eq_ok ..).mp act
              obtain ⟨arg1,-,act⟩ := (bind_eq_ok ..).mp act
              obtain ⟨args,-,act⟩ := (bind_eq_ok ..).mp act
              exact (fail_not_ok act).elim
            | Ok values =>
              obtain ⟨same,wf,small,ext,stored⟩ := prefixSuccess path
              obtain ⟨⟨u,b⟩,combine,act⟩ := (bind_eq_ok ..).mp act
              cases Result.ok_injective act
              refine ⟨⟨x1,first.1,point,values,h2,d2,tail,y,searchCall,path,same,?_⟩,small,?_⟩
              all_goals
                split at combine
                · rename_i yes
                  obtain ⟨z,join,combine⟩ := (bind_eq_ok ..).mp combine
                  cases Result.ok_injective combine
                  have kept := (stored.point word small (by change 1 + 2^55 ≤ graphLimit; decide)).nested
                  obtain ⟨work,next⟩ := joined word wf small (first.2.extend ext) (by decide)
                    ⟨stored.rep,kept⟩ join
                  first | exact next | exact ⟨by rw [ite_eq_left yes]; exact work,by simp [yes]⟩
                next no =>
                  cases Result.ok_injective combine
                  first | exact first.2.extend ext | exact ⟨by rw [ite_eq_right no],by simp [no]⟩

end Lemma.Machine.GlobalBytes
