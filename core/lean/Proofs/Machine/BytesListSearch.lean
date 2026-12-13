module
public import Proofs.Machine.BytesListScan

/-! Map's deferred root and the fixed-list search of elementwise. Only an all-values scan
opens the latter. Charge the real search tree after interning the element places. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger

namespace Lemma.Machine.GlobalBytes

variable {P : Program} {A A' : Annotations} {N : Nat}

theorem passRun (word : Usize.max = 2^64-1) (plan : P.queryRoom A' N ≤ roomCap)
    {w LL ctx h dt limit rr gs R p π L lim bill sz r}
    (E : AStepEnv w A LL ctx h dt limit rr gs R)
    (prem : MapPrem L lim ⟨ctx,rr,limit⟩ p w A LL ctx.program.exprs.nodes.val h gs R
      π freshMore bill sz)
    (source : VisitSite ctx p L lim)
    (raw : ∀ M rs o, Step L.c M π rs o → rs.length ≤ Lemma.Bytes.readsCap)
    (count : gs.length ≤ Pid P A' N) (budget : h.cells.val.length + bill ≤ Hcells P A' N)
    (call : search h dt ⟨ctx,rr,limit⟩ p .Pass noFixed freshMore = ok r) :
    SearchRun ⟨ctx,rr,limit⟩ p .Pass h dt r := by
  obtain ⟨H,nodes,rfl,places,-,objs,fixed,logical,-,step,-,-,-,-,-,-,⟨tree,paid,C,cost⟩,-⟩ := prem
  have cap := (recordCounts plan (show bill ≤ Hcells P A' N by omega) count).1
  have dom := doneDom_stepRes step
  have len : L.ps.length ≤ Pid P A' N := places ▸ count
  have space (s) (inv : LoopInvAt L paid s) := searchBuffersBound plan s inv C.mono
    (by omega) H.wit dom (by rw [fixed]; decide) (by rw [logical]; decide) len
    (by rw [objs,unheld_nil]; omega)
  have leaves : RawLeaves L := by
    intro fs rs o reach leaf
    rw [loopK_eq step logical] at reach leaf
    obtain ⟨M,-,-,hs,-⟩ := leaf_done_sound reach leaf
    exact raw M rs o hs
  exact searchRun word H C leaves source space (len.trans (limitsFit plan).places) dom fixed logical
    (nodes ▸ E.hw) E.hcs (nodes ▸ E.hD) call

theorem mapRun (word : Usize.max = 2^64-1) (plan : P.queryRoom A' N ≤ roomCap)
    {w LL ctx h dt limit rr gs R p Φ l e L lim bill sz r}
    (E : AStepEnv w A LL ctx h dt limit rr gs R)
    (prem : MapPrem L lim ⟨ctx,rr,limit⟩ p w A LL ctx.program.exprs.nodes.val h gs R
      ⟨Φ,.map l e⟩ freshMore bill sz)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,.map l e⟩)
    (count : gs.length ≤ Pid P A' N) (budget : h.cells.val.length + bill ≤ Hcells P A' N)
    (call : search h dt ⟨ctx,rr,limit⟩ p .Pass noFixed freshMore = ok r) :
    SearchRun ⟨ctx,rr,limit⟩ p .Pass h dt r := by
  have source : RawSite ctx p := by
    intro n slot
    rw [(place.2.parts_rep slot).length_eq]
    simp [Expr.parts]
  refine passRun word plan E prem (visitOther (visitDimensions E) source place.2 (by simp)) ?_ count budget call
  intro M rs o hs
  rw [map_read_eq hs]
  exact show 1 ≤ Lemma.Bytes.readsCap by decide

abbrev listSeed (p : eval.outcome.Place) (v : Usize) :=
  Array.to_slice (Array.make 1#usize [({place := p,outcome := .Val v} : eval.outcome.Entry)])

theorem valuesRun (word : Usize.max = 2^64-1) (plan : P.queryRoom A' N ≤ roomCap)
    {w LL ctx h dt limit rr gs R p Φ x l e lI vI v ts bill sz hv r}
    (E : AStepEnv w A LL ctx h dt limit rr gs R) (kind : EwX x l e)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,x⟩)
    (rho : PlaceRep ctx.program.exprs.nodes.val h {p with expr := lI} ⟨Φ,l⟩)
    (val : ValueRep ctx.program.exprs.nodes.val h (vI : Usize).val v) (list : v.asList? = some ts)
    (pin : ∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v)
    (prem : EwPrem w A LL (atOf ctx ⟨ctx,rr,limit⟩ p lI) ctx.program.exprs.nodes.val h gs R
      Φ x l e vI v ts freshMore bill sz)
    (gate : EwRuns gs R (elementPlaces x Φ ts e)) (small : ts.length ≤ 2^30)
    (grew : Lists.Grew ctx.program.exprs.nodes.val h hv (3*ts.length))
    (count : gs.length ≤ Pid P A' N) (budget : h.cells.val.length + bill ≤ Hcells P A' N)
    (call : search hv dt ⟨ctx,rr,limit⟩ p .Values (listSeed {p with expr := lI} vI) freshMore = ok r) :
    PrefixRun (listSeed {p with expr := lI} vI) ⟨ctx,rr,limit⟩ p .Values hv dt r := by
  obtain ⟨L,lim,cost,nodes,rfl,places,records,objs,-,fixed,logical,ctxEq,step,-,ready,
    hyp,good,site,-,le⟩ := prem
  obtain ⟨H,tmp,-,charge⟩ := ready gate
  obtain ⟨ext,wf,len,cs⟩ := grew
  obtain ⟨paid,C,bound⟩ := charge hv ext len
  have H1 := loopHyp_heap H ext (by rw [objs,unheld_nil]; omega)
  have mode : L.m = .values := H.modeEq
  have tree : L.T ≤ ts.length + 1 := by
    rw [LoopEnv.T,LoopEnv.D,loopKF_eq step,ctxEq,records,places,mode,logical]
    exact ew_nodes E kind list (searchTotal_ew hyp (m := .values) (by decide)
      kind ((pin _).mpr rfl) list E.hA good site) gate
  have leaves : RawLeaves L := by
    intro fs rs o reach leaf
    rw [loopKF_eq step,ctxEq,logical] at reach leaf
    obtain ⟨M,seed,-,-,hs,-⟩ := leaf_done_soundF reach leaf
    obtain ⟨rfl,-⟩ := (ew_step kind list (extOf_ewF.mp seed) rs o).mp hs
    rw [List.length_cons,elementPlaces_length]
    unfold Lemma.Bytes.readsCap longest nameLimit
    omega
  have dom := doneDom_stepRes (L := {L with heap0 := hv}) step
  have given : L.ps.length ≤ Pid P A' N := by rw [places]; exact count
  have space (s) (inv : LoopInvAt {L with heap0 := hv} paid s) :=
    searchBuffersBound plan s inv C.mono (show L.T ≤ 2^56 by omega) H.wit dom
      (show L.fixedR.length ≤ 1 by rw [fixed]; exact le_rfl)
      (show L.fixedL.length ≤ 1 by rw [logical]; exact le_rfl) given
      (by change hv.cells.val.length + paid L.T + unheld L.nodes hv L.Ob ≤ _
          rw [objs,unheld_nil]; omega)
  have seed : List.Forall₂ (EntryRep L.nodes hv) L.fixedR L.fixedL := by
    rw [fixed,logical,nodes]
    exact .cons ⟨placeRep_mono (nodesMono_refl _) ext rho,.val (heapExtends_value ext val)⟩ .nil
  have source : RawSite ctx p := by
    intro n slot
    rw [(place.2.parts_rep slot).length_eq]
    rcases kind with rfl | ⟨dir,rfl⟩ | ⟨ty,rfl⟩ | rfl <;> simp [Expr.parts]
  exact prefixRun (look := ⟨ctx,rr,limit⟩) word H1 C leaves
    (visitOther (visitDimensions E) source place.2 (by
      rcases kind with rfl | ⟨dir,rfl⟩ | ⟨ty,rfl⟩ | rfl <;> simp)) space
    (given.trans (limitsFit plan).places) dom (by exact fixed.symm) seed
    (by change (L.fixedL.map (·.place)).Nodup; rw [logical]; simp [ewF])
    (nodes ▸ wf) (cs E.hcs) (nodes ▸ depthRep_extend ext E.hD) call

end Lemma.Machine.GlobalBytes
