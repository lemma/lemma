module
public import Proofs.Query.RoomLedgerStepOwn
public import Proofs.Query.QueryAStepOther
public import Proofs.Query.QueryAStepEw

/-! Own-read origins for the output of the translated abstract step. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
  Lemma.Ir.QueryDepthW Lemma.Ir.Demand Lemma.Link.QuerySearch Lemma.Ir.OutcomeReach

theorem own_of_nonGiven_demand {w : World} {π τ : Place}
    (ng : ∀ l fb, π.expr ≠ .given l fb) (hd : Demands w π τ) : MayReadOwn w π τ := by
  cases hd with
  | unit u _ =>
    obtain ⟨_,l,fb,_,_,_,rfl,_⟩ := u
    exact (ng l fb rfl).elim
  | read h =>
    cases h with
    | step hs hv hm => exact .step (aStepOwn_of_notGiven ng hs) hv hm
    | listOf hb hc => exact .listOf hb hc
    | body hb h₁ hp => exact .body hb h₁ hp
    | element hk ht => exact .element hk ht
    | pick hx h₁ hp ht => exact .pick hx h₁ hp ht
    | keyElem hx h₁ hp ht => exact .keyElem hx h₁ hp ht
    | keyPlace hx h₁ hp ht hj hk hm => exact .keyPlace hx h₁ hp ht hj hk hm
    | supplied hb hD hm hr hs hf hu hρ => exact .supplied hb hD hm hr hs hf hu hρ

/-- Complete the ordinary step through the missing operand. Its read is available
before the missing place has a record or an ID. -/
theorem readsAfter_own {w : World} {A : Annotations} {π σ : Place}
    (hre : Reached w A π) (read : ReadsAfter w π σ) : MayReadOwn w π σ := by
  have typed (ρ : Place) (hr : ReadsAfter w π ρ) : ∃ o, TypedOut w A ρ o :=
    (reached_through worldProgressTyped typedPrefix worldDepth readsBelow ρ (reached_reads hre hr)).2
  obtain ⟨M, rs, o, k, hs, hk, before⟩ := typedPrefix π σ hre read
  obtain ⟨M', rs', o', hs', outs, mem, _⟩ :=
    (worldProgressTyped π hre read.1 read.2.1 typed).2 M rs o k hs before
  have valid := TypedOut.valid outs
  exact .step (.step hs' read.1 read.2.1 (worldDepth π M' rs' o' hre read.1 read.2.1 hs' valid))
    valid (mem σ hk)

/-- At a given, the physical miss vector is exactly the missing leaves of the
ordinary search. The open member's potential global reads play no role here. -/
theorem given_own_miss {w : World} {A : Annotations} {L : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {p : eval.outcome.Place} {Φ : Ir.Frame} {l : Nat} {fb : Option Expr}
    {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost Lim : Nat} {Ob : List RoomLedger.SObj}
    (E : AStepEnv w A L ctx heap depths limit rr gs R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p ⟨Φ,.given l fb⟩)
    (hre : Reached w A ⟨Φ,.given l fb⟩)
    (B : SearchRest w ctx heap rr gs R ⟨Φ,.given l fb⟩ more Cr Cost Lim Ob) :
    eval.query.astep.abstract_step ctx heap depths limit rr p more ⦃ r =>
      ∀ q, r.1 = .Err q → OwnMiss ctx.program.exprs.nodes.val w ⟨Φ,.given l fb⟩ r.2.1 more r.2.2.2 q ⦄ := by
  let π : Place := ⟨Φ,.given l fb⟩
  have hk : Searched π.expr := trivial
  have hel : ¬ π.IsElement := by rintro ⟨_,h,_⟩; cases h
  have hnp : ∀ e j ds ty, π.expr ≠ .project e j ds ty := by intros; simp [π]
  have hao : ∀ es, π.expr ≠ .and es ∧ π.expr ≠ .or es := by simp [π]
  obtain ⟨b,hb,hbe⟩ := s1_spec_exists (QueryWorld.is_element_spec rfl E.hw E.hroomC hp)
  obtain rfl : b = false := by cases b <;> first | rfl | exact (hel (hbe.1 rfl)).elim
  obtain ⟨n,mode,hnode,hs,hmode⟩ := searchNode_of_expr hp.2 hk hnp hao
  rw [abstract_step_search hb hnode hs]
  unfold searchRule
  simp only [lift, bind_ok]
  have hg := reached_good hre
  refine spec_bind (search_rule stepAtAll StepRefinesGrow.given_proof stepGrow_project stepGrow_nameBinder E.H E.hann
    E.hC E.hWf E.hR E.hδ E.hn E.hcs E.hD E.hrr E.hlimit hp trivial B.hfits B.hx hk hnp hel hmode
    E.hA E.hg hg (qWorld_sufficient E.hW R hk) (qWorld_partSufficient E.hW R gs hk)
    (qWorld_rowsFixed E.hW) B.hcost (.inl ⟨B.hCost,B.hCostN,B.hOb⟩) B.hCr B.hroom B.hLim B.hmore) ?_
  rintro ⟨res,heap1,depths1,more1⟩ ⟨hpost,_⟩
  cases res with
  | Err q =>
    simp only [Std.uncurry_apply_pair, QueryWorld.branch_err', bind_ok,
      QueryWorld.from_residual_err', spec_ok]
    rintro q' eq
    cases eq
    obtain ⟨_,_,_,_,_,σ,ms,tl,hq,_,miss,append,repr,_⟩ := hpost
    refine ⟨σ,ms,hq,by rw [append, List.drop_left]; exact repr,?_⟩
    intro τ hτ
    have read := missed_errRead_searched E.H hk E.hA
      (searchTotal_searched E.H (qWorld_rowsFixed E.hW) E.hA E.hg hg hel hk) ((miss τ).mp hτ)
    exact readsAfter_own hre (read.readsAfter hel (by simp [π, Expr.bodyOp?]))
  | Ok g =>
    simp only [Std.uncurry_apply_pair, QueryWorld.branch_ok', bind_ok]
    refine spec_bind (gathered_into_result_spec g) ?_
    intro a _
    exact (spec_ok _).mpr (by intro q eq; cases eq)

theorem dispatch_of {ctx : eval.context.Ctx} {w : World} {A : Annotations} {N : Nat}
    {Cr Cost Dx Ck Db : Place → Nat} (dx : dxOf w Cr Cost Db = Dx)
    (rest : OtherPrem ctx w A N Dx) {heap depths limit rr gs R p π LL S}
    {more : alloc.vec.Vec eval.outcome.Place}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π)
    (hre : Reached w A π) (dem : ∀ q ∈ gs, Demands w π q) (fin : {q | Demands w π q}.Finite)
    (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (hmax : Usize.max = 2 ^ 64 - 1)
    (stat : ¬ π.IsElement → StepStatic w A N Cr Cost Ck π)
    (objs : ∀ x ∈ givenOg w π, x ∈ S)
    (room : heap.cells.val.length + drAS w Cr Cost Dx Ck π +
      unheld ctx.program.exprs.nodes.val heap S ≤ ledgerB w A N)
    (cap : ledgerB w A N + more.val.length + drAS w Cr Cost Dx Ck π + 2 ≤ Usize.max) :
    Dispatch ctx heap depths limit rr p gs.length (ledgerB w A N) := by
  obtain ⟨b,hb,hbe⟩ := s1_spec_exists (QueryWorld.is_element_spec rfl E.hw E.hroomC hp)
  cases b with
  | true => exact .element hb
  | false =>
    have ne : ¬ π.IsElement := fun h => Bool.false_ne_true (hbe.2 h)
    have st := stat ne
    have cells : heap.cells.val.length + drAS w Cr Cost Dx Ck π ≤ ledgerB w A N := by omega
    by_cases unit : Fam.unit π.expr
    · have eq : drAS w Cr Cost Dx Ck π = unitDr w π (Cr π) (Cost π) := by
        obtain ⟨Φ,x⟩ := π
        cases x <;> first | exact unit.elim | rfl
      have u : SearchStatic w π (Cr π) (Cost π) := by
        obtain ⟨Φ,x⟩ := π
        cases x <;> first | exact unit.elim | exact st
      rw [eq] at cells cap
      obtain ⟨_,_,launch,-⟩ := spec_imp_exists (unit_abstract (more := more) E hp hre unit ne dem fin u
        hplan hmax cells cap)
      exact .search launch
    by_cases pair : ListPair π.expr
    · have eq : drAS w Cr Cost Dx Ck π = pairDr w π (Cr π) (Cost π) := by
        obtain ⟨a,b,eq|eq⟩ := pair_form pair <;> simp [drAS,eq]
      have u : SearchStatic w π (Cr π) (Cost π) := by
        obtain ⟨a,b,eq|eq⟩ := pair_form pair <;> simpa only [StepStatic,eq] using st
      rw [eq] at cells cap
      obtain ⟨_,_,launch,-⟩ := spec_imp_exists (pair_abstract (more := more) E hp hre pair ne dem fin u
        hplan hmax cells cap)
      exact .search launch
    by_cases folded : Folded π.expr
    · have prem : (∃ parts, FoldStatic w π parts (Cr π) (Cost π)) ∧
          foldDr w π (Cr π) (Cost π) = drAS w Cr Cost Dx Ck π := by
        obtain ⟨Φ,x⟩ := π
        cases x <;> first | exact folded.elim | exact ⟨st,rfl⟩
      obtain ⟨parts,static⟩ := prem.1
      obtain ⟨ops,cost,lim,B,le⟩ := premG_fold E fin dem hplan hmax static prem.2.le cells
      exact .fold hb (A := A) (LL := LL) (w := w) (R := R) (π := π) (parts := ops)
        (cost := cost) (lim := lim) (gs := gs)
        ⟨E.H,E.hann,E.hC,E.hWf,E.hR,E.hδ,E.hn,E.hcs,E.hD,E.hrr,E.hlimit,B.hfo,B.hsz,hp,
          trivial,B.hfits,B.hx,E.hA,E.hg,reached_good hre,qWorld_rowsFixed E.hW,B.hcost,
          B.hCost,B.hCostN,B.hroomL,B.hLim,B.hroom⟩ rfl (by omega)
    by_cases body : ∃ l e, π.expr.bodyOp? = some (l,e)
    · obtain ⟨Φ,x⟩ := π
      obtain ⟨l,e,op⟩ := body
      change x.bodyOp? = some (l,e) at op
      obtain ⟨n,lI,slot,node,hl⟩ := bodyNode_of_expr hp.2 op
      have actual : OtherRule x ∧ drAS w Cr Cost Dx Ck ⟨Φ,x⟩ = Dx ⟨Φ,x⟩ := by
        cases x <;> first | exact ⟨trivial,rfl⟩ | cases op
      rw [actual.2] at cells cap
      have prem := rest LL heap depths limit rr gs R p ⟨Φ,x⟩ (alloc.vec.Vec.new _)
        actual.1 ne hre E dem hp cells (by simp; omega)
      have found : ∃ L lim bill sz, BodyRest w A LL ctx heap limit rr gs R p lI Φ x l e
          (alloc.vec.Vec.new _) L lim bill sz ∧ bill ≤ Dx ⟨Φ,x⟩ := by
        cases x <;> simp only [Expr.bodyOp?,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at op <;>
          obtain ⟨rfl,rfl⟩ := op <;> exact prem lI hl
      obtain ⟨L,lim,bill,sz,B,le⟩ := found
      exact .body hb E hp op hl ⟨n,slot,node⟩ B rfl (by omega)
    by_cases ends : ∃ first l, π.expr = QueryLists.endX first l
    · obtain ⟨Φ,x⟩ := π
      obtain ⟨first,l,eq⟩ := ends
      change x = _ at eq
      subst x
      have actual : OtherRule (QueryLists.endX first l) ∧
          drAS w Cr Cost Dx Ck ⟨Φ,QueryLists.endX first l⟩ = Dx ⟨Φ,QueryLists.endX first l⟩ := by
        cases first <;> exact ⟨trivial,rfl⟩
      rw [actual.2] at cells cap
      have prem := rest LL heap depths limit rr gs R p ⟨Φ,QueryLists.endX first l⟩
        (alloc.vec.Vec.new _) actual.1 ne hre E dem hp cells (by simp; omega)
      have found : ∃ L lim, EndRest w ctx heap limit rr gs R p Φ first l (alloc.vec.Vec.new _) L lim ∧
          L.T * (L.Cost + 5) + 2 * QueryLists.opLists gs R ⟨Φ,l⟩ ≤ Dx ⟨Φ,QueryLists.endX first l⟩ := by
        cases first <;> exact prem
      obtain ⟨L,lim,B,le⟩ := found
      have src : ∃ i, ctx.program.exprs.nodes.val[p.expr.val]? =
          some (if first then .First i else .Last i) ∧ ExprRep ctx.program.exprs.nodes.val i.val l := by
        cases first <;> cases hp.2 <;> exact ⟨_,by assumption,by assumption⟩
      obtain ⟨i,slot,hl⟩ := src
      have rho : PlaceRep ctx.program.exprs.nodes.val heap {p with expr := i} ⟨Φ,l⟩ := ⟨hp.1,hl⟩
      exact .ends hb E slot rho B rfl (by omega)
    by_cases ordinary : Searched π.expr ∧ (∀ es, π.expr ≠ .and es ∧ π.expr ≠ .or es)
    · obtain ⟨hk,ao⟩ := ordinary
      have cost : ∃ cr k, SearchStatic w π cr k ∧
          searchDr w π (modeOf π.expr) cr k ≤ drAS w Cr Cost Dx Ck π := by
        obtain ⟨Φ,x⟩ := π
        cases x with
        | project e lab ds ty =>
          rw [← dx]
          exact ⟨_,_,st.flat.S,Nat.le_add_right _ _⟩
        | _ =>
          first | exact hk.elim | exact False.elim (unit trivial) | exact False.elim (pair trivial) |
            exact False.elim ((ao _).1 rfl) | exact False.elim ((ao _).2 rfl) |
            exact ⟨_,_,st,le_rfl⟩ | exact ⟨_,_,st,by simp [drAS,ne,modeOf]⟩
      obtain ⟨cr0,k0,static,le⟩ := cost
      obtain ⟨cr,k,b,B,bill⟩ := premG_search (more := more) E fin dem hplan hmax static hre ne
        objs le room cap
      have node : ∃ n m, ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧
          directMode n = some m ∧ modeOf' m = modeOf π.expr := by
        by_cases project : ∃ e l ds ty, π.expr = .project e l ds ty
        · obtain ⟨e,l,ds,ty,eq⟩ := project
          have expr := hp.2
          rw [eq] at expr ⊢
          cases expr with | project h => exact ⟨_,_,h,rfl,rfl⟩
        obtain ⟨n,m,slot,kind,md⟩ := searchNode_of_expr hp.2 hk
          (fun e l ds ty h => project ⟨e,l,ds,ty,h⟩) ao
        exact ⟨n,m,slot,directMode_of_search kind,md⟩
      obtain ⟨n,m,slot,kind,md⟩ := node
      let L := searchEnv ctx heap w R gs π cr k S
      have good := reached_good hre
      have total := searchTotal_searched E.H (qWorld_rowsFixed E.hW) E.hA E.hg good ne hk
      have H := searchHyp E md B.hCr B.hroom (nodeOk_searchG (LL := LL) stepAtAll
        StepRefinesGrow.given_proof stepGrow_project stepGrow_nameBinder E.H E.hann
        (L := L) (ctx := ctx) rfl rfl rfl rfl hp trivial B.hfits B.hx total E.hC E.hWf
        (.of_representable E.hR) E.hδ (.of_wide B.hLim) E.hA E.hg good (searchStep_searched hk) B.hcost B.hCost B.hCostN B.hOb)
      refine .search ⟨n,m,L,b,_,hb,slot,kind,H,uniform_searchCharge _ _ _,.inl rfl,rfl,rfl,
        rfl,rfl,E.hw,E.hcs,E.hD,doneDom_stepRes rfl,rawLeaves (StepInput.of_representable E.hR) B.hx (.inl hk),
        ⟨rawSite (StepInput.of_representable E.hR) B.hx hp.2,visitDimensions E,?_⟩,?_⟩
      · intro node pos fs h memo reach ext wf small lim entries nd
        cases Option.some.inj (slot.symm.trans pos)
        refine directInput kind slot (Lists.placeMono ext hp) E.hn B.hfits ?_
        rintro u fb rfl stepRoom
        have pos := slot
        rcases QueryWorld.given_node hp.2 with ⟨v,j,l,f,node,eq,label,-⟩ | ⟨n,node,ne,-⟩
        · cases Option.some.inj (node.symm.trans pos)
          obtain ⟨ready,side⟩ := node_env_at E.H E.hann (L := L) (ctx := ctx) rfl rfl rfl E.hC E.hWf
            (.of_representable E.hR) E.hδ E.hA E.hg good (searchStep_searched hk) B.hcost
            fs h memo reach ext wf small stepRoom entries nd
          exact ⟨_,_,_,_,_,ready,side.pending l f eq,Lists.frameMono ext hp.1,label⟩
        exact (ne u fb (Option.some.inj (node.symm.trans pos))).elim
      exact (Nat.add_le_add (Nat.add_le_add_left bill _) le_rfl).trans room
    · obtain ⟨Φ,x⟩ := π
      obtain ⟨d,Γ,ns,a,site⟩ := Family.good_placeTyW (reached_good hre)
      have known := Lemma.Machine.occ_hasExpr site.1
      have count := E.hR.1.2.2.1.2.2.2.2.2.2.2.1 x
      have expr := hp.2
      have max := QueryLists.room_cells hplan
      cases expr with
      | unique slot hl =>
        obtain ⟨K,funds⟩ := keyedFunds (b := false) E (.inl ⟨rfl,rfl⟩) (reached_good hre)
          hplan hmax st le_rfl cells
        exact .keyed hb E hp (.inl ⟨rfl,rfl⟩) slot hl K funds cells
      | index slot hl =>
        obtain ⟨K,funds⟩ := keyedFunds (b := true) E (.inr ⟨rfl,rfl⟩) (reached_good hre)
          hplan hmax st le_rfl cells
        exact .keyed hb E hp (.inr ⟨rfl,rfl⟩) slot hl K funds cells
      | lookup =>
        refine .lookup hb E (reached_good hre) hp dem ?_ rfl cells
        intro rows hr
        have := st rows hr
        omega
      | and slot ids | or slot ids =>
        refine .operator hb slot rfl ?_
        have len := (forall₂_ids ids).length_eq
        rw [List.length_map,deref_val] at len
        simp only [drAS] at cells
        simp only [OperandLimit]
        change ledgerB w A N ≤ 2^55 at max
        simp [Expr.parts] at known count
        specialize count known
        exact ⟨by omega,by omega,_,_,_,E.hw,E.hrr⟩
      | _ => first | exact False.elim (folded trivial) |
          exact False.elim (ordinary ⟨trivial,by simp⟩) | exact False.elim (body ⟨_,_,rfl⟩) |
          exact False.elim (ends ⟨true,_,rfl⟩) | exact False.elim (ends ⟨false,_,rfl⟩)

theorem ownStepSpecG_of {ctx : eval.context.Ctx} {w : World} {A : Annotations} {N : Nat}
    {Cr Cost Dx Ck : Place → Nat} (dx : dxOf w Cr Cost (ewDb w) = Dx) (F : AStepCtx ctx w)
    (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (hmax : Usize.max = 2 ^ 64 - 1)
    (stat : ∀ π, Reached w A π → ¬ π.IsElement → StepStatic w A N Cr Cost Ck π)
    (step : AbstractStepSpecG ctx.program.exprs.nodes.val ctx w A N (drAS w Cr Cost Dx Ck) (givenOg w)) :
    OwnStepSpecG ctx.program.exprs.nodes.val ctx w A N (drAS w Cr Cost Dx Ck) (givenOg w) := by
  intro heap depths limit rr gs R p π more S objs req wfReq hw cs depth lim reps exacts dem hp hre room cap
  have orig := step heap depths limit rr gs R p π more S objs req wfReq hw cs depth lim reps exacts dem hp hre room cap
  obtain ⟨LL,E,DE⟩ := aStepEnv_of F hplan req wfReq hw cs depth lim reps exacts dem hre (by omega) hmax
  have rest : OtherPrem ctx w A N Dx := dx ▸ otherPrem_of F hplan hmax stat (ew_loop hplan hmax)
  have path := dispatch_of (more := more) dx rest E hp hre dem (demands_finite DE (reached_good hre))
    hplan hmax (stat _ hre) objs room cap
  by_cases given : ∃ l fb, π.expr = .given l fb
  · obtain ⟨Φ,x⟩ := π
    obtain ⟨l,fb,rfl⟩ := given
    have hel : ¬ Place.IsElement ⟨Φ,.given l fb⟩ := by rintro ⟨_,h,_⟩; cases h
    obtain ⟨cr,k,b,B,_⟩ := premG_search (more := more) E (demands_finite DE (reached_good hre))
      dem hplan hmax (stat _ hre hel) hre hel objs (le_refl _) room cap
    exact spec_mono (WP.spec_and orig (given_own_miss E hp hre B))
      fun _ h => ⟨path,h.1.1,h.1.2.1,h.2,h.1.2.2.2⟩
  · refine spec_mono orig fun r h => ⟨path,h.1,h.2.1,?_,h.2.2.2⟩
    intro q eq
    obtain ⟨σ,ms,rep,vec,post⟩ := h.2.2.1 q eq
    exact ⟨σ,ms,rep,vec,fun τ mem => own_of_nonGiven_demand (fun l fb h => given ⟨l,fb,h⟩)
      (errPost_demands hre post τ mem)⟩

end Lemma.Link.QueryAStep
