module
public import Proofs.Query.QueryAStepUnitObjects
public import Proofs.Query.QueryAStepPair

/-! The unit loop holds the objects of the leaves throughout the search.
Each call still has its ordinary step bound, including the temporary
reads and shape. Only the witness allowance accumulates per visit. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Demand Lemma.Link.QuerySearch
  Lemma.Link.QueryLists Lemma.Ir.OutcomeReach

variable {w : World} {A : Annotations} {LL : Limits} {π : Place} {R : Place → ARec}
  {gs : List Place} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
  {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
  {p : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost N : Nat}

noncomputable def unitDr (w : World) (π : Place) (Cr Cost : Nat) :=
  searchDr w π .pass Cr 0 + (shapeCost π + 4) * passLeafMax w π + Cost

theorem unit_node (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π)
    (good : GoodP w A π) (ne : ¬ π.IsElement) (rule : Fam.unit π.expr)
    (dem : ∀ q ∈ gs, Demands w π q) (stat : SearchStatic w π Cr Cost)
    {Lim : Nat} (margin : Lim + 2 ^ 45 ≤ Usize.max) {s : List RoomLedger.SObj}
    (cover : ∀ fs, Reach (SK w.ctx R gs (modeOf π.expr) π) fs →
      ((nodeEntries [] fs).map (·.place)).Nodup → unitObjectsAt w.ctx π fs ⊆ s) :
    NodeOk (searchEnv ctx heap w R gs π Cr 0 s) ctx p Lim := by
  have forms : Searched π.expr ∧ Fam.unitSize π.expr ∧
      ∀ M, GrowObjs.given w.ctx M π = [] := by
    obtain ⟨Φ,x⟩ := π
    cases x <;> first | exact rule.elim | exact ⟨trivial,trivial,fun _ => rfl⟩
  let L := searchEnv ctx heap w R gs π Cr Cost s
  have total := searchTotal_searched E.H (qWorld_rowsFixed E.hW) E.hA E.hg good ne forms.1
  have step := searchStep_searched (π := π) forms.1
  have side := stat.hcost R gs E.hA dem
  have node : NodeOk L ctx p Lim :=
    nodeOk_searchG (LL := LL) stepAtAll StepRefinesGrow.given_proof stepGrow_project
      stepGrow_nameBinder E.H E.hann (L := L) (ctx := ctx) rfl rfl rfl rfl hp trivial
      stat.hfits stat.hx total E.hC E.hWf (.of_representable E.hR) E.hδ (.of_wide margin) E.hA E.hg good step side
      (stat.hCost R gs E.hA dem) stat.hCostN (by
        intro fs hr x hx
        rw [show L.c = w.ctx from rfl,forms.2.2] at hx
        cases hx)
  intro fs h m hr ext wf cs len memo nd
  obtain ⟨st,h',eq,hx,hw,hcs,_,answer⟩ := node fs h m hr ext wf cs len memo nd
  obtain ⟨ready,valid⟩ := node_env E.H E.hann (L := L) (ctx := ctx) rfl rfl rfl E.hC E.hWf
    (.of_representable E.hR) E.hδ (.of_wide margin) E.hA E.hg good step side fs h m hr ext wf cs len memo nd
  refine ⟨st,h',eq,hx,hw,hcs,?_,answer⟩
  exact stepGrow_unitSize ctx h w.ctx LL m _ p π ready (Lists.placeMono ext hp) forms.2.1
    stat.hfits stat.hx valid st h' eq s (fun _ hx => cover fs hr nd hx)

theorem unit_abstract (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π)
    (reach : Reached w A π) (rule : Fam.unit π.expr) (ne : ¬ π.IsElement)
    (dem : ∀ q ∈ gs, Demands w π q) (fin : {q | Demands w π q}.Finite)
    (stat : SearchStatic w π Cr Cost)
    (plan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (width : Usize.max = 2 ^ 64 - 1)
    (cells : heap.cells.val.length + unitDr w π Cr Cost ≤ ledgerB w A N)
    (space : ledgerB w A N + more.val.length + unitDr w π Cr Cost + 2 ≤ Usize.max) :
    eval.query.astep.abstract_step ctx heap depths limit rr p more ⦃ r =>
      Launch ctx heap depths limit rr p gs.length (ledgerB w A N) ∧
      AStepFull ctx.program.exprs.nodes.val w gs π heap more r ∧
      AStepGrow heap more (unitDr w π Cr Cost) r ∧ AStepDet (AErr w gs R π) r ⦄ := by
  have forms : Searched π.expr ∧ (∀ e l ds ty, π.expr ≠ .project e l ds ty) ∧
      (∀ es, π.expr ≠ .and es ∧ π.expr ≠ .or es) ∧ modeOf π.expr = .pass ∧
      AErrRule w gs R π.frame π.expr = SearchErr w.ctx R gs π := by
    obtain ⟨Φ,x⟩ := π
    cases x <;> first | exact rule.elim | exact ⟨trivial,by simp,by simp,rfl,rfl⟩
  obtain ⟨hk,np,ao,mode,err⟩ := forms
  have objs : ∃ s : List RoomLedger.SObj, s.length ≤ (shapeCost π + 4) * passLeafMax w π ∧
      ∀ fs, Reach (SK w.ctx R gs (modeOf π.expr) π) fs →
        ((nodeEntries [] fs).map (·.place)).Nodup → unitObjectsAt w.ctx π fs ⊆ s := by
    obtain ⟨Φ,x⟩ := π
    cases x <;> first | exact rule.elim | exact unit_object_cover fin (runGiven_of E.hw E.hrr E.hA dem)
  obtain ⟨s,len,cover⟩ := objs
  let L := searchEnv ctx heap w R gs π Cr 0 s
  let Lim := ledgerB w A N
  have visits : L.T ≤ asT w π .pass := mode ▸ searchEnv_T_le_asT (Ob := s) Cr 0 E.hw E.hrr E.hA fin dem
  have read := gs_le_asDem fin E.hrr.1.2.1 dem
  have charge : L.T * (0 + 5) + s.length + Cr + gs.length + Cost ≤ unitDr w π Cr Cost := by
    unfold unitDr searchDr
    omega
  have maxRoom : Lim ≤ 2 ^ 55 := room_cells plan
  change _ ≤ Lim at cells
  have margin : Lim + 2 ^ 45 ≤ Usize.max := by omega
  have room : LoopRoom L Lim rr := by
    refine ⟨?_,by omega,by omega,.inr ⟨doneDom_stepRes rfl,?_⟩,?_,?_⟩
    · have un := unheld_le_length L.nodes heap s
      change heap.cells.val.length + L.T * (0 + 5) + unheld L.nodes heap s ≤ Lim
      omega
    · change 0 + gs.length + Cr + 2 ≤ Usize.max
      omega
    · change 0 + gs.length + 2 ≤ Usize.max
      omega
    intro x hx
    obtain ⟨ρ,_,hr⟩ := QuerySearch.forall₂_mem_left E.hrr.2 hx
    have := repLen_le hr
    omega
  have hm : more.val.length + L.T ≤ Usize.max := by omega
  have good := reached_good reach
  obtain ⟨b,hb,hbe⟩ := s1_spec_exists (QueryWorld.is_element_spec rfl E.hw E.hroomC hp)
  obtain rfl : b = false := by cases b <;> first | rfl | exact (ne (hbe.1 rfl)).elim
  have node := unit_node E hp good ne rule dem stat margin cover
  have side := stat.hcost R gs E.hA dem
  have leaves := stat.hCr R gs E.hA dem
  refine spec_mono (spec_and
    (astep_search_spec stepAtAll StepRefinesGrow.given_proof stepGrow_project stepGrow_nameBinder
      E.H E.hann E.hC E.hWf E.hR E.hδ E.hn E.hcs E.hD E.hrr E.hlimit hp trivial stat.hfits stat.hx
      hk np ao hb ne E.hA E.hg good (qWorld_sufficient E.hW R hk) (qWorld_partSufficient E.hW R gs hk)
      (qWorld_rowsFixed E.hW) side (.inr node) leaves room margin hm)
    (astep_search_det stepAtAll StepRefinesGrow.given_proof stepGrow_project stepGrow_nameBinder
      E.H E.hann E.hC E.hWf E.hR E.hδ E.hn E.hcs E.hD E.hrr E.hlimit hp trivial stat.hfits stat.hx
      hk np ao hb ne E.hA E.hg good (qWorld_sufficient E.hW R hk) (qWorld_partSufficient E.hW R gs hk)
      (qWorld_rowsFixed E.hW) side (.inr node) leaves room margin hm)) ?_
  rintro r ⟨⟨full,grow,moreLen⟩,det⟩
  have growth := grow_len grow
  change _ ≤ heap.cells.val.length + L.T * (0 + 5) + s.length at growth
  change _ ≤ more.val.length + L.T * (0 + 5) at moreLen
  rw [AErr,err,and_iff_right ne]
  obtain ⟨n,m,slot,kind,md⟩ := searchNode_of_expr hp.2 hk np ao
  have H := searchHyp E md leaves room node
  refine ⟨⟨n,m,L,Lim,_,hb,slot,directMode_of_search kind,H,uniform_searchCharge _ _ _,.inl rfl,rfl,rfl,rfl,rfl,
    E.hw,E.hcs,E.hD,doneDom_stepRes rfl,rawLeaves (StepInput.of_representable E.hR) stat.hx (.inl hk),
      visitOther (visitDimensions E) (rawSite (StepInput.of_representable E.hR) stat.hx hp.2) hp.2 (by cases hx : π.expr <;> rw [hx] at rule <;> trivial),?_⟩,full,⟨by omega,by omega⟩,det⟩
  have un := unheld_le_length L.nodes heap s
  change heap.cells.val.length + L.T * (0 + 5) + unheld L.nodes heap s ≤ Lim
  omega

end Lemma.Link.QueryAStep
