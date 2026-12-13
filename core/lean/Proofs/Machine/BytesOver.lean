module
public import Proofs.Machine.BytesElementwise

/-! Dispatch over the concrete list. The depth table and outer miss tail pass
through Find and both junctions unchanged. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger

namespace Lemma.Machine.GlobalBytes

def ElementwiseNode (a : lists.At) (l e : Usize) :=
  let slot := a.ctx.program.exprs.nodes.val[a.place.expr.val]?
  slot = some (.Filter l e) ∨ (∃ d, slot = some (.Sort l e d)) ∨
    (∃ ty, slot = some (.Sum l e ty)) ∨ slot = some (.Product l e)

def OverRun (h : eval.heap.Heap) (dt : DepthTable) (a : lists.At)
    (v : Usize) (g : Gathered) (r : ORes) :=
  over_list h dt a v g freshMore = ok r ∧ GatherPoint g ∧
  ∃ l e, (ElementwiseNode a l e ∧ elementwise h dt a v e g freshMore = ok r ∧ ElementwiseRun h dt a v e g r) ∨
    (r.2.2.1 = dt ∧ r.2.2.2.2 = freshMore ∧
      let out := (r.1,r.2.1,r.2.2.2.1)
      (a.ctx.program.exprs.nodes.val[a.place.expr.val]? = some (.Find l e) ∧
       lists.find h a v e g = ok out ∧ FindRun h a v e g out) ∨
      ∃ b ts ps hv, a.ctx.program.exprs.nodes.val[a.place.expr.val]? =
          some (if b then .Any l e else .All l e) ∧ ElementVectors h a.place v e ts ps hv ∧
        junction hv a.look (some a.rho) ps.deref b g = ok out ∧
        JunctionRun hv a.look (some a.rho) ps.deref b g out)

theorem overRun (word : Usize.max = 2^64-1) {P : Program} {A A' N}
    (plan : P.queryRoom A' N ≤ roomCap)
    {w LL ctx h dt limit rr gs R p Φ x l e v ts L lim bill sz g r} {lI vI : Usize}
    (E : AStepEnv w A LL ctx h dt limit rr gs R)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,x⟩)
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val l)
    (B : BodyRest w A LL ctx h limit rr gs R p lI Φ x l e freshMore L lim bill sz)
    (kind : ListBody x l e)
    (val : ValueRep ctx.program.exprs.nodes.val h vI.val v) (list : v.asList? = some ts)
    (pin : ∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v)
    (count : gs.length ≤ Pid P A' N) (budget : h.cells.val.length + bill ≤ Hcells P A' N)
    (storage : GivenStorage rr) (start : GatherBound ctx.program.exprs.nodes.val h g 1)
    (call : over_list h dt (atOf ctx ⟨ctx,rr,limit⟩ p lI) vI g freshMore = ok r) :
    OverRun h dt (atOf ctx ⟨ctx,rr,limit⟩ p lI) vI g r := by
  let a := atOf ctx ⟨ctx,rr,limit⟩ p lI
  have cells := (recordCounts plan budget count).1
  have spend := B.hHb kind v ts pin list
  refine ⟨call,start.point word (by omega) (by decide),?_⟩
  have hop := place.2
  change ExprRep ctx.program.exprs.nodes.val p.expr.val x at hop
  rcases kind with ew | rfl | quant
  · have arm : ∃ i eI : Usize, ExprRep ctx.program.exprs.nodes.val eI.val e ∧
        ElementwiseNode a i eI := by
      rcases ew with rfl | ⟨d,rfl⟩ | ⟨ty,rfl⟩ | rfl
      · cases hop with
        | filter h _ he => exact ⟨_,_,he,(.inl h)⟩
      · cases hop with
        | sort h _ he => exact ⟨_,_,he,(.inr (.inl ⟨_,h⟩))⟩
      · cases hop with
        | sum h _ he _ => exact ⟨_,_,he,(.inr (.inr (.inl ⟨_,h⟩)))⟩
      · cases hop with
        | product h _ he => exact ⟨_,_,he,(.inr (.inr (.inr h)))⟩
    obtain ⟨i,eI,expr,node⟩ := arm
    have step := (over_list_ew («at» := a) (heap := h) (depths := dt) vI g freshMore node).symm.trans call
    exact ⟨i,eI,.inl ⟨node,step,elementwiseRun word plan E ew place ⟨place.1,hl⟩ expr val list pin
      B.hroom spend (B.hEw ew vI v ts val list pin) count budget start step⟩⟩
  · cases hop with
    | find slot _ he =>
      rw [over_list_find vI g freshMore slot] at call
      obtain ⟨⟨ans,y,z⟩,find,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      exact ⟨_,_,.inr ⟨rfl,rfl,.inl ⟨slot,find,findRun (a := a) word B.hE E.hw E.hn B.hroom
        (by omega) (VecFits.mono (ledgerIndexFits plan) (by omega) le_rfl) E.hrr storage place he val list start find⟩⟩⟩
  · obtain ⟨b,i,j,slot,expr⟩ : ∃ (b : Bool) (i j : Usize),
        a.ctx.program.exprs.nodes.val[a.place.expr.val]? = some (if b then .Any i j else .All i j) ∧
        ExprRep ctx.program.exprs.nodes.val j.val e := by
      rcases quant with rfl | rfl
      · cases hop with | any h _ he => exact ⟨true,_,_,h,he⟩
      · cases hop with | all h _ he => exact ⟨false,_,_,h,he⟩
    rw [over_list_junction vI g freshMore b slot] at call
    obtain ⟨⟨⟨tv,ps⟩,hv⟩,make,grew,-,places⟩ := spec_imp_exists
      (element_places_spec E.hw E.hn B.hroom p vI j val list place.1 hop expr)
    dsimp only at grew places
    change element_places h a.place vI j = _ at make
    rw [make,bind_ok] at call
    obtain ⟨⟨ans,y,z⟩,scan,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    have cap := B.hroom.asList_len val list
    have size : ps.deref.val.length = ts.length := by
      rw [QueryAStep.deref_val,places.length_eq,elementPlaces_length]
    have := grew.2.2.1
    exact ⟨i,j,.inr ⟨rfl,rfl,.inr ⟨b,tv,ps,hv,slot,elementVectors val list cap E.hw grew.2.1
      (heapBytes_of_cells grew.2.1 (grew.2.2.2 B.hroom.2)
        (VecFits.mono (ledgerIndexFits plan) (by have := grew.2.2.1; omega) le_rfl)) make,scan,
      junctionRun (look := a.look) word grew.2.1 (by omega) (start.extend grew.1)
        (by unfold graphLimit; omega) (by omega) (readRepsRep_mono grew.1 E.hrr) storage scan⟩⟩⟩

end Lemma.Machine.GlobalBytes
