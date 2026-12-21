module
public import Proofs.Reasons.AssembleCapacity
public import Proofs.Reasons.ScopeFollow
public import Proofs.Reasons.TypingDecisions

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Proofs

namespace Lemma.Link.SC

/-- Only live scopes can request inference. The path identifies the
actual operand in the declaration, including repeated expressions. -/
def ScopePath (members : eval.table.KeyTable) (rp : ir.program.Program)
    (path : Slice Usize) (sc : Option plan.typing.Scope) (cur i destination : Usize) : Prop :=
  ∀ s, sc = some s → ∃ ra P A Γ e a ns target x b flag,
    KeyTableRep members (onTwo (memberAt rp)) ∧ scopeA_Env rp ra P A s Γ ∧
    P.HasExpr e ∧ Ann.Fits a e ∧ a.size < nodeLimit ∧
    List.Forall₂ NatRep path.val ns ∧ follow kidsB ns (e,a,false) = some target ∧
    follow kidsB (ns.take i.val) (e,a,false) = some (x,b,flag) ∧
    ExprRep rp.exprs.nodes.val cur.val x ∧ ExprRep rp.exprs.nodes.val destination.val target.1

def BodyWrites (members : eval.table.KeyTable) (rp : ir.program.Program)
    (s : plan.typing.Scope) (node : ir.program.Node) : Prop :=
  ∀ l b, plan.occurrences.body_op node = ok (some (l,b)) →
    ∃ value, plan.typing.least_with (some members) rp s l = ok value ∧
      PlanRoom.InputWrites (some members) rp s none l value

theorem body_writes {members : eval.table.KeyTable} {rp : ir.program.Program}
    {s : plan.typing.Scope} {ra P A Γ} {n : ir.program.Node} {i e}
    (index : KeyTableRep members (onTwo (memberAt rp))) (env : scopeA_Env rp ra P A s Γ)
    (rep : ExprRep rp.exprs.nodes.val i e) (read : rp.exprs.nodes.val[i]? = some n)
    (fit : ∀ x ∈ e.parts, scopeA_FitE x) : BodyWrites members rp s n := by
  intro l b get
  obtain ⟨o,call,matchOp⟩ := ExprRep.body_op_rep rep read
  rw [get,ok.injEq] at call
  subst o
  cases h : e.bodyOp? with
  | none => simp [h] at matchOp
  | some pair =>
    obtain ⟨x,y⟩ := pair
    simp [h] at matchOp
    have size := fit x (by rw [Expr.parts_of_bodyOp h]; simp)
    obtain ⟨value,run,history,_⟩ := tm_least_type_checked tyDec_tmNeeds env.inp
      (index := some members) (by intro t ht; cases ht; exact index)
      s l env.scopeWF env.rep matchOp.2.1 size env.bl
    exact ⟨value,run,history⟩

theorem ScopePath.advance {members : eval.table.KeyTable} {rp : ir.program.Program}
    {path : Slice Usize} {s : plan.typing.Scope} {cur i j index destination : Usize} {node : ir.program.Node}
    (safe : ScopePath members rp path (some s) cur i destination)
    (lt : i.val < path.val.length) (inc : j.val = i.val + 1)
    (read : rp.exprs.nodes.val[cur.val]? = some node)
    (get : Slice.index_usize path i = ok index) :
    BodyWrites members rp s node ∧
    ∀ next child, plan.scope_reasons.step_scope directReports () members rp s node index =
      ok (.Ok next,()) → plan.occurrences.part node index = ok child →
      (∀ t, next = some t → t.binders.val.length < nodeLimit) →
      ScopePath members rp path next child j destination := by
  obtain ⟨ra,P,A,Γ,e,a,ns,target,x,b,flag,idx,env,inside,fit,size,paths,full,reached,rep,last⟩ :=
    safe s rfl
  have operands := fitE_of_follow fit size reached
  refine ⟨body_writes idx env rep read operands,?_⟩
  intro next child step part small t eq
  subst next
  obtain ⟨_,called,v,result,post⟩ := spec_imp_exists
    (step_scope_spec tyDec_leastType idx env rep read operands index)
  rw [step,ok.injEq] at called
  subst_vars
  have same := (core.result.Result.Ok.inj (congrArg Prod.fst result))
  subst v
  obtain ⟨inner,_,binders,valid,_⟩ := post
  have here : ns[i.val]? = some index.val := by
    obtain ⟨k,hk⟩ : ∃ k, ns[i.val]? = some k :=
      ⟨_,List.getElem?_eq_getElem (by rw [← paths.length_eq]; exact lt)⟩
    obtain ⟨pi,hpi,rel⟩ := forall₂_getElem?' paths hk
    rw [slice_at i hpi,ok.injEq] at get
    subst pi
    exact rel.1.symm ▸ hk
  obtain ⟨⟨y,c,f⟩,atY⟩ := follow_prefix ns j.val _ _ full
  have more := atY
  rw [inc,List.take_add_one,here,Option.toList_some,follow_snoc] at more
  obtain ⟨z,atZ,inZ⟩ := more
  rw [reached] at atZ
  cases atZ
  have atChild := ((kidsB_getElem? x b flag index.val y c f).mp inZ).1
  have nodes := ExprRep.parts_rep rep read
  have bound : (nodeParts node).length ≤ Usize.max := by
    rw [nodes.length_eq]
    exact hasExpr_parts_le env.inp.2.2.2.2.1 (hasExpr_of_sub inside (follow_sub _ _ _ reached))
  obtain ⟨vp,_,ids⟩ := node_parts_ids node bound
  obtain ⟨w,hw,childRep⟩ := forall₂_getElem?' (forall₂_ids_parts ids nodes) atChild
  rw [operand_read ids index hw,ok.injEq] at part
  subst w
  exact ⟨ra,P,A,inner,e,a,ns,target,y,c,f,idx,
    ⟨env.inp,valid,binders,by rw [← binders.2.length_eq]; exact small t rfl⟩,
    inside,fit,size,paths,full,atY,childRep,last⟩

def NamesAt (members : eval.table.KeyTable) (rp : ir.program.Program)
    (sc : Option plan.typing.Scope) (destination : Usize) : Prop :=
  ∀ s, sc = some s → ∃ ra P A Γ x,
    KeyTableRep members (onTwo (memberAt rp)) ∧ scopeA_Env rp ra P A s Γ ∧
    ExprRep rp.exprs.nodes.val destination.val x ∧ ∀ y ∈ x.parts, scopeA_FitE y

theorem ScopePath.arrived {members : eval.table.KeyTable} {rp : ir.program.Program}
    {path : Slice Usize} {sc : Option plan.typing.Scope} {cur i destination : Usize}
    (safe : ScopePath members rp path sc cur i destination)
    (finished : ¬ i < Slice.len path) : NamesAt members rp sc destination := by
  intro s eq
  obtain ⟨ra,P,A,Γ,e,a,ns,target,x,b,flag,idx,env,_,fit,size,paths,full,reached,_,last⟩ :=
    safe s eq
  have done : ns.length ≤ i.val := by
    rw [← paths.length_eq]
    exact Nat.le_of_not_gt (fun lt => finished ((Lemma.Link.slice_len_lt path i).mpr lt))
  rw [List.take_of_length_le done,full] at reached
  cases reached
  exact ⟨ra,P,A,Γ,x,idx,env,last,fitE_of_follow fit size full⟩

def ScopeRoot (members : eval.table.KeyTable) (rp : ir.program.Program)
    (d expr : Usize) (pos : plan.scope_reasons.AnnPos) : Prop :=
  ScopePath members rp pos.path.deref (some ⟨d,alloc.vec.Vec.new _⟩) expr 0#usize pos.expr

def CheckedPaths (members : eval.table.KeyTable) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (d expr : Usize) (ann : plan.AnnRef) (fit : Bool) : Prop :=
  ∀ ps, plan.scope_reasons.ann_positions directReports rp ra expr ann () = ok (.Ok ps,()) →
    fit = true → ∀ pos ∈ ps.val, ScopeRoot members rp d expr pos

theorem checked_paths {members : eval.table.KeyTable} {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P A} (hin : PlanInputs rp ra P A)
    (index : KeyTableRep members (onTwo (memberAt rp))) {d expr : Usize} {dl : Nat}
    (hd : NatRep d dl) {ann : plan.AnnRef} {e a} (inside : P.HasExpr e)
    (node : ExprRep rp.exprs.nodes.val expr.val e) (tree : AnnRefRep ra ann a)
    {fit : Bool} (shape : fit = true → Ann.Fits a e) :
    CheckedPaths members rp ra d expr ann fit := by
  intro ps run yes pos mem s hs
  cases hs
  obtain ⟨_,call,positions,eq,L,rep,reach,_⟩ := spec_imp_exists
    (ann_positions_spec hin e a inside expr ann node tree)
  rw [run,ok.injEq,eq] at call
  cases call
  obtain ⟨⟨x,ns⟩,atX,related⟩ := forall₂_mem_left rep mem
  refine ⟨ra,P,A,⟨dl,[]⟩,e,a,ns,x,e,a,false,index,?_,inside,shape yes,
    by rw [← Cap.cap_annSize_eq_size]; exact annSize_ref_lt hin.2.2.2.2.2.2 hin.2.2.2.1 tree,?_,(reach x ns).mpr atX,?_,node,related.1⟩
  · exact ⟨hin,by simp [Scope.WF],⟨hd,by simp [alloc.vec.Vec.new]⟩,by simp; have := nodeLimit_large; omega⟩
  · rw [deref_val]
    exact related.2.2.2
  · simp [follow]

end Lemma.Link.SC
