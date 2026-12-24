module
public import Proofs.Query.SearchLocal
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

/-- Search reuses the known paths. A failed shape check reports the
violation before any element is read. A successful check hands the
same host history to the delivery used by the evaluator. -/
theorem StrictHost.resume_given_writes (b : StrictHost host m live)
    (width : m.bits = Usize.numBits)
    (P : SearchAt w A look initial ps R target π mode fixed F)
    (node : NodeAt P.loop fs h memo) (came : Came P.loop look target h memo cursor)
    {lu : Usize} {fb : Option Usize}
    (read : look.ctx.program.exprs.nodes.val[target.expr.val]? = some (.Given lu fb))
    (parts : π.expr.parts.length ≤ stepRoom)
    {limit : Nat} (program : planWork w.ctx.prog w.ctx.ann ≤ limit)
    (requestIndex : w.ctx.requestIndex ≤ limit)
    (capacity : h.cells.val.length + suppliedCost w.ctx π ≤ limit) :
    ResumeWrites (SearchStep.Blanket host) m live look target h memo cursor
      (InputWrites h.cells.val.length limit m.bits) := by
  have E := P.env.mono node.kept.1 node.kept.2.1 node.kept.2.2
  have operand : PlaceRep look.ctx.program.exprs.nodes.val h target π :=
    heapExtends_place node.kept.1 P.rep
  obtain ⟨l,fallback,form,hl⟩ := Lemma.Machine.exprRep_given_node operand.2 read
  obtain ⟨selected,found,meaning⟩ := Lemma.Machine.supplied_value_ok E.ctxRep E.wf.2.2.1 operand hl
  have le : h.cells.val.length ≤ limit := by omega
  cases selected with
  | none =>
    exact b.resume_local_writes width P.hyp node came E.ctxRep E.wf operand hl read parts meaning
      limit
  | some rv =>
  obtain ⟨free,value,key,lookup,rep,path,readIndex⟩ := meaning
  have heapBound : h.cells.val.length + value.cost +
      captureCells w.ctx.prog π.frame.instance l value ≤ limit := by
    simpa [suppliedCost,form,lookup,Nat.add_assoc] using capacity
  obtain ⟨_,rs,o,_,rule,_⟩ := P.total fs node.reach
  rw [show π = ⟨π.frame,.given l fallback⟩ from by rw [← form]] at rule
  obtain ⟨D,decl,hD,hm,_⟩ := Lemma.Machine.step_supplied_inv free lookup rule
  obtain ⟨fit,known⟩ := (P.known.mono node.kept.1 (SearchAt.nodeLe fs)) l fallback value form free lookup
  obtain ⟨pathsOk,budget⟩ := known D decl hD hm
  obtain ⟨r,dst,direct,_⟩ := P.hyp.node fs h memo node.reach node.kept node.memo node.nodup
  apply resume_checked (.localInput .empty) read ((P.hyp.cursor node came).trans direct)
  intro check s out plain state prior here paid
  obtain ⟨status,ruleCheck,room⟩ := spec_imp_exists
    (table_rule_room_spec E.wf.1.1 E.wf.2.2.1 node.memo node.nodup operand parts)
  cases ok_injective (ruleCheck.symm.trans check)
  obtain ⟨env,side,_⟩ := P.nodeEnv node.reach node.kept node.memo node.nodup room
  have model := env.core
  have named := (model.2.2.1.2.2.1.2 _ _ lookup).2
  obtain ⟨member,raw,shaped,getMember,atIndex,frame,typed,inspect,shape⟩ :=
    Lemma.Machine.shape_of_member_checked model operand.1 hl.1 hD hm rep named pathsOk
  obtain ⟨inst,input⟩ := supplied_key (state := state) (fb := fb) host found
  obtain ⟨src,source,which,directStep⟩ :=
    Lemma.Machine.supplied_step model operand hl hD hm free lookup path readIndex fb cursor
      look.reps.followed.known
  cases ok_injective (which.symm.trans getMember)
  simp only [nodeRunFrom,read,directStep] at plain
  obtain ⟨xs,checks,next,inspection⟩ :=
    inspect.observed b.dimension model.2.2.1.2.2.2.1 fit here paid
  simp only [searchOperation,paths.try_known_given,input,bind_ok,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,getMember,vec_index_ok atIndex]
  rcases inspection with ⟨test,active,kept⟩ | ⟨reason,test,stop⟩
  case inr =>
    refine ⟨xs,by simpa using InputWrites.shape (.localInput .empty) checks,next,
      .inr ⟨reason,h,by simp [test,uncurry,WorldId.from_err],?_⟩⟩
    rcases stop with ⟨bytes,⟨rfl,failed⟩ | ⟨rfl,failed⟩⟩ <;> exact ⟨bytes,failed⟩
  simp only [test,uncurry,bind_ok]
  have first : InputWrites h.cells.val.length limit m.bits xs := by
    simpa using InputWrites.shape (bound := h.cells.val.length) (limit := limit)
      (.localInput .empty) checks
  cases shaped with
  | false =>
    simp only [given.reads_top,vec_index_ok atIndex,bind_ok,given.shape_top,inspect.direct,
      uncurry_apply_pair,given.direct_shape,Bool.false_eq_true,ite_false,given.wrong,copy_ty_ok,
      frame] at plain
    obtain ⟨⟨reported,dest⟩,raise,finish⟩ := (bind_eq_ok ..).mp plain
    cases ok_injective finish
    have setup := model.2.2.2.2.1
    have wellformed : decl.ty.WF w.ctx.prog π.frame.instance.definition :=
      setup.planned.htyped.member_wf (l := l) (by simp [Program.memberTy,hD,hm])
    have slack := (show HeapStepRoom h from room.1).slack
    obtain ⟨_,charge,t,report⟩ := b.raise_single width active kept model.1 model.2.1
      operand.1 (by omega) (.shape setup program typed wellformed) raise
    refine ⟨_,first.wrong charge,t,?_⟩
    rw [← List.append_assoc]
    rcases report with ⟨made,ready,grants⟩ | ⟨why,part,denied,_,_,stop⟩
    · exact .inl ⟨ready,grants,by simp [given.try_wrong,frame,made,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]⟩
    · exact .inr ⟨why,part,by simp [given.try_wrong,frame,denied,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err],stop⟩
  | true =>
    obtain ⟨_,charge,t,report⟩ := b.deliver width active kept model (side.pending l fallback form)
      node.nodup program requestIndex room.1 node.kept.2.2 hD hm lookup atIndex rep fit heapBound
      source (shape.mp rfl) pathsOk budget plain
    refine ⟨_,charge _ _ first,t,?_⟩
    rw [← List.append_assoc]
    rcases report with ⟨made,ready,grants⟩ | ⟨why,part,denied,_,_,stop⟩
    · exact .inl ⟨ready,grants,by simpa using made⟩
    · exact .inr ⟨why,part,by simpa using denied,stop⟩

theorem StrictHost.resume_given (b : StrictHost host m live)
    (width : m.bits = Usize.numBits)
    (P : SearchAt w A look initial ps R target π mode fixed F)
    (node : NodeAt P.loop fs h memo) (came : Came P.loop look target h memo cursor)
    {lu : Usize} {fb : Option Usize}
    (read : look.ctx.program.exprs.nodes.val[target.expr.val]? = some (.Given lu fb))
    (parts : π.expr.parts.length ≤ stepRoom)
    {limit : Nat} (program : planWork w.ctx.prog w.ctx.ann ≤ limit)
    (requestIndex : w.ctx.requestIndex ≤ limit)
    (capacity : h.cells.val.length + suppliedCost w.ctx π ≤ limit)
    (cells : (limit + 4) * 96 < 2 ^ (m.bits - 1))
    (items : max 65536 (limit + 1) * 16 < 2 ^ (m.bits - 1)) :
    ResumeAt (SearchStep.Blanket host) m live look target h memo cursor :=
  (b.resume_given_writes width P node came read parts program requestIndex capacity).mono
    fun _ charge => charge.layout (by omega) (le_refl _) cells items

end Lemma.Ir.Execution
