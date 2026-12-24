module
public import Proofs.Query.SearchGiven
public import Proofs.Query.VisitCall
public import Proofs.Query.RustSearchAt

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open HeapSpec Lemma.eval QuerySearch eval.query.astep RecordJoin QueryDepthW

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {look : Look} {target : outcome.Place} {h initial : heap.Heap}
    {memo : outcome.Memo} {cursor : Usize} {fs : List LFrame}
    {mode : eval.query.astep.Mode} {π : Place} {w : Late.World} {A : Annotations}
    {ps : List Place} {R : Place → ARec} {fixed : List outcome.Entry} {F : List Entry}

open Lemma.Machine Lemma.Ir.QueryDepthW.Family

/-- Neither the evaluator stack nor its path cache participates in an
ordinary search operation. Both calls dispatch to the same checked code. -/
theorem ordinary_dispatch {n : ir.program.Node}
    (read : look.ctx.program.exprs.nodes.val[target.expr.val]? = some n)
    (ordinary : ∀ l fb, n ≠ .Given l fb)
    {state next : M} {stack : stacks.PlaceStack} {np cache : paths.NamedPaths}
    {r : core.result.Result outcome.Stepped storage.Stop} {out : heap.Heap}
    (call : stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step host
      ⟨stack,state⟩ look.ctx h memo np ⟨target,cursor⟩ true = ok (r,⟨stack,next⟩,out,cache)) :
    searchOperation host state look h memo target cursor n = ok (r,out,next) := by
  have visit := visit_of_step call
  simp only [stacks.VisitBuffer.Blanket.visit,vec_index_ok read,bind_ok] at visit
  have dispatch : (do
      let (res,dst,t) ← searchOperation host state look h memo target cursor n
      ok (res,t,dst,np)) = ok (r,next,out,cache) := by
    cases n <;> first | exact visit | exact False.elim (ordinary _ _ rfl)
  obtain ⟨⟨res,dst,t⟩,run,eq⟩ := (bind_eq_ok ..).mp dispatch
  cases ok_injective eq
  exact run

/-- The writes of the step of a place that is no `given`. -/
def OrdinaryWrites (host : storage.Storage M) (m : Machine) (π : Place) (W : Nat)
    (xs : List Event) : Prop :=
  xs = [] ∨ ∃ state prior next i reason, i ≤ W ∧ StepAction host m state prior next π i xs reason

theorem resume_ordinary_writes (width : m.bits = Usize.numBits)
    (P : SearchAt w A look initial ps R target π mode fixed F)
    (node : NodeAt P.loop fs h memo) (came : Came P.loop look target h memo cursor)
    {n : ir.program.Node}
    (read : look.ctx.program.exprs.nodes.val[target.expr.val]? = some n)
    (ordinary : ∀ l fb, n ≠ .Given l fb)
    (parts : π.expr.parts.length ≤ stepRoom)
    {W : Nat} (program : planWork w.ctx.prog w.ctx.ann ≤ W)
    (cells : h.cells.val.length ≤ W)
    (weighted : ∀ q o, Memo.ofEntries (nodeEntries F fs) q = some o →
      o.listLen * (w.ctx.prog.maxKey + 1) ≤ W)
    (physical : ∀ state prior, live state prior → StepSupply host m state prior live) :
    ResumeWrites (SearchStep.Blanket host) m live look target h memo cursor
      (OrdinaryWrites host m π W) := by
  have E' := P.env.mono node.kept.1 node.kept.2.1 node.kept.2.2
  have operand : PlaceRep look.ctx.program.exprs.nodes.val h target π :=
    heapExtends_place node.kept.1 P.rep
  obtain ⟨r,dst,direct,_⟩ := P.hyp.node fs h memo node.reach node.kept node.memo node.nodup
  apply resume_checked (.inl rfl) read ((P.hyp.cursor node came).trans direct)
  intro check s out plain state prior here paid
  obtain ⟨status,ruleCheck,room⟩ := spec_imp_exists
    (table_rule_room_spec E'.wf.1.1 E'.wf.2.2.1 node.memo node.nodup operand parts)
  cases ok_injective (ruleCheck.symm.trans check)
  obtain ⟨env,side,_⟩ := P.nodeEnv node.reach node.kept node.memo node.nodup room
  have numeric : ∀ q, π.expr = .number q → Fits q := by
    intro q hq
    obtain ⟨d,Γ,a,hP⟩ := good_placeTyW P.good
    obtain ⟨T,hT⟩ := infra.occTyped w.ctx A d Γ π.expr a P.env.fam.hyp.setup hP.1
      (by rw [hq]; simp [Expr.IsSizeOf])
    exact typed_number_fits hT q hq
  have raw : steps.step_with_reads look.ctx h memo target cursor true = ok (s,out) := by
    unfold nodeRunFrom at plain
    rw [read] at plain
    cases n <;> first | exact plain | exact False.elim (ordinary _ _ rfl)
  obtain ⟨stack,_⟩ : ∃ stack, stacks.PlaceStack.new = ok stack := ⟨_,rfl⟩
  obtain ⟨np,_⟩ := named_new look.ctx w.ctx h (Memo.ofEntries (nodeEntries F fs))
  have step := named_step_plain (n := np) read (fun l fb eq => False.elim (ordinary l fb eq)) raw
  have nonGiven : ¬ ∃ l fb, look.ctx.program.exprs.nodes.val[target.expr.val]? = some (.Given l fb) := by
    rintro ⟨l,fb,eq⟩
    exact ordinary l fb (Option.some.inj (read.symm.trans eq))
  obtain ⟨next,run,rfl | ⟨i,writes,le,action,alive,grants⟩⟩ |
      ⟨reason,next,part,cache,run,_,_,i,writes,le,action,stop⟩ :=
    checked_operation_live (p := ⟨target,cursor⟩) (physical state prior here) width paid stack env.core
      side ⟨node.memo,node.nodup⟩ operand room.1 node.kept.2.2 weighted parts cells program
      numeric nonGiven step
  · exact ⟨[],.inl rfl,next,.inl ⟨by simpa using here,by simpa using paid,
      ordinary_dispatch read ordinary run⟩⟩
  · exact ⟨writes,.inr ⟨_,_,_,_,_,le,action⟩,
      next,.inl ⟨alive,grants,ordinary_dispatch read ordinary run⟩⟩
  · exact ⟨writes,.inr ⟨_,_,_,_,_,le,action⟩,
      next,.inr ⟨reason,part,ordinary_dispatch read ordinary run,stop⟩⟩

theorem resume_ordinary (width : m.bits = Usize.numBits)
    (P : SearchAt w A look initial ps R target π mode fixed F)
    (node : NodeAt P.loop fs h memo) (came : Came P.loop look target h memo cursor)
    {n : ir.program.Node}
    (read : look.ctx.program.exprs.nodes.val[target.expr.val]? = some n)
    (ordinary : ∀ l fb, n ≠ .Given l fb)
    (parts : π.expr.parts.length ≤ stepRoom)
    {W : Nat} (program : planWork w.ctx.prog w.ctx.ann ≤ W)
    (cells : h.cells.val.length ≤ W)
    (weighted : ∀ q o, Memo.ofEntries (nodeEntries F fs) q = some o →
      o.listLen * (w.ctx.prog.maxKey + 1) ≤ W)
    {E : List Entry} (layout : StepLayout m.bits E W) (mem : π ∈ E.map (·.place))
    (physical : ∀ state prior, live state prior → StepSupply host m state prior live) :
    ResumeAt (SearchStep.Blanket host) m live look target h memo cursor := by
  refine (resume_ordinary_writes width P node came read ordinary parts program cells weighted
    physical).mono fun xs charge => ?_
  obtain ⟨e,member,place⟩ := List.mem_map.mp mem
  rcases charge with rfl | ⟨_,_,_,_,_,le,action⟩
  · simp [Addressable]
  · exact StepAction.layout (e := e) (by rw [place]; exact action) layout member le

end Lemma.Ir.Execution
