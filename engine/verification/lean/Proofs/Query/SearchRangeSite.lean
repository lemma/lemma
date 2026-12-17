module
public import Proofs.Query.SearchRangeDispatch

/-! A concrete search visit reads witnesses from the selected stack frames.
Their occurrence types bound the raw list reads before deduplication. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Bytes Lemma.Ir
open Lemma.Machine

namespace Lemma.Link.QuerySearch

open QueryAStep HeapSpec Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.QueryDepthW.TS Lemma.Ir.OutcomeReach Lemma.Ir.AbsStep

/-- Operators whose search runs the concrete step inside the visit. -/
def ConcreteVisit : Expr → Prop
  | .and .. | .or .. | .find .. | .any .. | .all .. | .unique .. | .index .. => False
  | _ => True

variable {w : World} {A : Annotations} {LL : Limits} {π : Place} {L : LoopEnv}

theorem rawLeaves_of_plan (hyp : Hyp w A LL) (ctx : L.c = w.ctx)
    (fixed : L.fixedL = []) (input : StepInput w.ctx)
    (records : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (sites : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (good : GoodP w A π) (step : L.S = stepRes L.c π) : RawLeaves L := by
  intro fs rs o reach leaf
  rw [loopK_eq step fixed, ctx] at reach leaf
  obtain ⟨wit,dom⟩ := node_wit reach
  obtain ⟨M, ext, rule, _, none⟩ := stepRes_done (kindOf_done leaf)
  have present := firstMissing_none_iff.mp none
  have actual : Step w.ctx (Memo.ofEntries (nodeEntries [] fs)) π rs o := by
    refine Step.congr rule fun ρ mem => ?_
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp (present ρ mem)
    rw [hv, ext ρ v hv]
  obtain ⟨_,_,_,_,ty⟩ := good_placeTyW good
  have count := input.1.2.1
  refine step_reads_le ?_ (count.2.2.2.2.2.2.2.1 _) (occ_hasExpr ty.1)
    (fun d hd => (count.2.2.2.1 d hd).2.1) input.2.2.2.2.2.2.2.2 actual
  intro ρ v ts get list
  have atSite := dom ρ _ get
  obtain ⟨_, may, _, same⟩ := witness_real (records ρ atSite) w.ctx L.m (wit ρ atSite _ get)
  rw [same v rfl] at may
  have ordinary : ¬ ρ.expr.IsSizeOf := by
    cases eq : ρ.expr <;> try exact id
    exact (OutcomeSib.not_sizeOf_of_list may list _ _ eq).elim
  obtain ⟨d,Γ,ns,a,site⟩ := good_placeTyW (sites ρ atSite)
  obtain ⟨T, typed⟩ := infra.occTyped w.ctx A LL d Γ ns ρ.expr a hyp.setup site.1 ordinary
  exact (valTyW_elems (mayOut_ok hyp may v rfl (not_rigid_of_asList list) d Γ ns a site T typed)
    list).1.trans (occ_longest hyp.setup site.1)

theorem search_inputs_of_plan {rust : eval.context.Ctx} {p Lim}
    (hyp : Hyp w A LL) (ann : w.ctx.ann = A) (ctx : L.c = w.ctx)
    (fixed : L.fixedL = []) (context : CtxRep rust L.heap0 w.ctx)
    (valid : WfCtx rust L.heap0) (input : StepInput w.ctx) (delta : w.ctx.δ = δRust)
    (records : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (sites : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (good : GoodP w A π) (rep : PlaceRep rust.program.exprs.nodes.val L.heap0 p π)
    (search : SearchStep L.m π) (nodes : rust.program.exprs.nodes.val = L.nodes) (wfe : WfExprs L.nodes)
    (step : L.S = stepRes L.c π) (direct : ConcreteVisit π.expr) :
    RawLeaves L ∧ VisitSite rust p L Lim := by
  obtain ⟨d,Γ,ns,a,site⟩ := good_placeTyW good
  refine ⟨rawLeaves_of_plan hyp ctx fixed input records sites good step,
    rawSite input (occ_hasExpr site.1) rep.2,
    ⟨w.ctx, context.1, input.1,
      .of_small (Nat.le_of_not_gt fun lt => hyp.setup.planned.hsmall (Or.inr (Or.inl lt))),
      hyp.setup.planned.haccepted.htyped.2.1⟩, ?_⟩
  intro n slot fs h memo reach ext wf small used entries nd
  rw [loopK_eq step fixed, ctx] at reach
  rw [fixed] at entries nd
  obtain ⟨wit,dom⟩ := node_wit reach
  have env (room : HeapStepRoom h) : StepEnv rust h w.ctx LL memo (nodeEntries [] fs) :=
    ⟨ctxRep_mono ext valid context,wfCtx_mono ext (nodes ▸ wf) valid,input,delta,ann ▸ hyp.setup,
      nodes ▸ entries,memoOk_witnesses nd wit dom records,room,small⟩
  have live := placeRep_mono (nodesMono_refl _) ext rep
  have body (mode : L.m ≠ .cond) (room : HeapStepRoom h) : BodyInput rust p h memo :=
    ⟨w,A,LL,_,π.frame,π.expr,env room,live,hyp,good,
      memoTyW_witnesses_of_ne_cond hyp w.ctx mode wit dom records sites⟩
  have fit : ∀ q, π.expr = .number q → Fits q := by
    intro q eq
    obtain ⟨_,typed⟩ := infra.occTyped w.ctx A LL d Γ ns π.expr a hyp.setup site.1 (by rw [eq]; exact id)
    exact typed_number_fits typed q eq
  have found : ∃ k, rust.program.exprs.nodes.val[p.expr.val]? = some k ∧ VisitInput rust p h memo k := by
    clear slot
    have expr := live.2
    have frame := live.1
    have cond := search.2
    generalize π.expr = x at expr direct fit cond
    cases expr with
    | number get valid eq sz =>
      exact ⟨_,get,Rational.valid_iff.mpr ⟨valid,fit _ (by rw [eq])⟩⟩
    | apply get hd hn ha => exact ⟨_,get,nodes ▸ wfe,_,_,_,frame,hn,ha⟩
    | givenNone get label | givenSome get label _ =>
      refine ⟨_,get,fun room => ⟨_,_,_,_,_,env room,?_,frame,label⟩⟩
      refine (fun ne => ⟨pendingOk_witnesses ne wit dom records,
        witness_size_memo hyp ne wit dom records sites⟩) ?_
      intro eq
      rcases cond eq with ⟨_, h | h⟩ | ⟨_, _, _, h⟩ <;> cases h
    | filter | sort | sum | product =>
      refine ⟨_,by assumption,?_⟩
      apply body
      intro eq
      rcases cond eq with ⟨_, h | h⟩ | ⟨_, _, _, h⟩ <;> cases h
    | _ => first | exact False.elim direct | (refine ⟨_,by assumption,?_⟩; trivial)
  obtain ⟨k,get,ready⟩ := found
  cases Option.some.inj (get.symm.trans slot)
  exact ready

end Lemma.Link.QuerySearch
