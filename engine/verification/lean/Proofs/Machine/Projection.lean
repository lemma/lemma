module
public import Proofs.Machine.References

/-! A projection suspends before writing either read. A receiver
violation records just the receiver. A completed member lookup records
the receiver first, then the member in its own frame. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.eval Lemma.Ir.Execution
open Lemma.Link Lemma.Ir HeapSpec PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {state : M} {prior : List Event} {h dst : heap.Heap} {memo : outcome.Memo}
    {ctx : context.Ctx} {p : stacks.Pending} {s : stacks.PlaceStack}
    {np : paths.NamedPaths} {keep : Bool} {result : outcome.Stepped}

theorem projected_pair (b : ForwardBuffer host m state prior)
    (width : m.bits = Usize.numBits) (paid : Passed m prior)
    {a q : outcome.Place} {reads : alloc.vec.Vec outcome.Place}
    (o : outcome.Outcome) (call : copies.two_places a q = ok reads) :
    b.Pays 0 2 (steps.try_pair host state a q o) (.Done reads o) := by
  unfold copies.two_places at call
  obtain ⟨one,first,second⟩ := (bind_eq_ok ..).mp call
  change (alloc.vec.Vec.new _).push a = ok one at first
  obtain ⟨mid,⟨idx,append,active⟩ | ⟨reason,append,denied⟩⟩ :=
    b.push width (b.start paid) first
  · have length : one.val.length = 1 := by rw [Replay.vec_push_ok_val first]; rfl
    obtain ⟨next,⟨_,finish,done⟩ | ⟨reason,finish,denied⟩⟩ :=
      b.push width (by rw [length]; exact active) second
    · rw [length] at done
      exact ⟨2,by decide,le_rfl,next,.inl ⟨by
        simp [steps.try_pair,append,finish,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch],done⟩⟩
    · rw [length] at denied
      exact ⟨2,by decide,le_rfl,next,.inr ⟨reason,by
        simp [steps.try_pair,append,finish,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],denied⟩⟩
  · exact ⟨1,by decide,by decide,mid,.inr ⟨reason,by
      simp [steps.try_pair,append,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],denied⟩⟩

variable {resume : M → List Event → Prop}

theorem forwarded_project (b : ReferenceSupply host m state prior h resume)
    (width : m.bits = Usize.numBits) (paid : Passed m prior)
    (valid : WfHeap ctx.program.exprs.nodes.val h)
    (room : h.cells.val.length + 2 ≤ Usize.max) {es : List Entry}
    (stored : Lists.MemoReads ctx.program.exprs.nodes.val h memo es)
    {e l : Usize} {ds ty} {x : Expr} {label defs kind}
    (node : ctx.program.exprs.nodes.val[p.place.expr.val]? = some (.Project e l ds ty))
    (run : steps.step_project ctx h memo p.place e l = ok (result,dst)) :
    Forwarded host m state prior s ctx h memo np p keep
      (.project x label defs kind) result dst resume := by
  obtain ⟨buf,ret⟩ := b.reads
  unfold steps.step_project at run
  obtain ⟨outcome,get,run⟩ := (bind_eq_ok ..).mp run
  cases outcome with
  | none =>
    cases ok_injective run
    refine ⟨_,.reads (limit := 2) (count := 0) rfl buf (by decide),state,.inl ⟨?_,?_⟩⟩
    · simp [referenceCall,stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
        vec_index_ok node,steps.try_step_project,get]
    · exact ⟨ret (buf.start paid).1,(buf.start paid).2⟩
  | some o =>
    cases o with
    | Violation v =>
      obtain ⟨reads,one,run⟩ := (bind_eq_ok ..).mp run
      cases ok_injective run
      have call : eval.reads.pass_with_reads memo {p.place with expr := e} true =
          ok (.Done reads (.Violation v)) := by
        simp [eval.reads.pass_with_reads,get,one]
      obtain ⟨count,lo,hi,next,charge⟩ := buf.pass width paid call
      refine forwarded_reads buf ret (limit := 2) rfl
        (call := steps.try_pass host memo {p.place with expr := e} true state)
        ⟨count,lo,by omega,next,charge⟩ ?_
      intro r t run
      simp [referenceCall,stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
        vec_index_ok node,steps.try_step_project,get,run,uncurry]
    | Val v =>
      obtain ⟨⟨j,expr⟩,target,run⟩ := (bind_eq_ok ..).mp run
      simp only [uncurry,cells.member_place,cells.make_frame,Std.bind_assoc] at run
      obtain ⟨⟨f,out⟩,made,readRun⟩ := (bind_eq_ok ..).mp run
      simp only [uncurry,bind_ok] at readRun
      rcases frame_origin (x := expr) valid room stored made with ⟨found,rfl⟩ | empty
      · have reuse : out.try_frame host j (some l) state = ok (.Ok f,out,state) := by
          simp [heap.Heap.try_frame,heap.Heap.try_bare,found]
        obtain ⟨answer,lookup,run⟩ := (bind_eq_ok ..).mp readRun
        cases answer with
        | none =>
          cases ok_injective run
          refine ⟨_,.reads (limit := 2) (count := 0) rfl buf (by decide),state,.inl ⟨?_,?_⟩⟩
          · simp [referenceCall,stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
              vec_index_ok node,steps.try_step_project,get,target,reuse,lookup,uncurry,
              core.result.Result.Insts.CoreOpsTry.branch]
          · exact ⟨ret (buf.start paid).1,(buf.start paid).2⟩
        | some answer =>
          obtain ⟨reads,pair,run⟩ := (bind_eq_ok ..).mp run
          cases ok_injective run
          refine forwarded_reads buf ret (limit := 2) rfl (projected_pair buf width paid answer pair) ?_
          intro r t call
          simp [referenceCall,stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
            vec_index_ok node,steps.try_step_project,get,target,reuse,lookup,uncurry,
            core.result.Result.Insts.CoreOpsTry.branch,call]
      · simp only [empty,bind_ok] at readRun
        cases ok_injective readRun
        obtain ⟨cell,back⟩ := b.cell (.FrameRoot j (some l)) (.inr ⟨_,_,rfl⟩)
        refine ⟨_,.address (.inr (.inr ⟨_,_,_,_,rfl⟩)) cell,?_⟩
        obtain ⟨next,⟨checked,alive,pass⟩ | ⟨reason,checked,stop⟩⟩ :=
          cell.checked width paid (.inr ⟨_,_,rfl⟩) made
        · exact ⟨next,.inl ⟨by
            simp [referenceCall,stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
              vec_index_ok node,steps.try_step_project,get,target,heap.Heap.try_frame,checked,
              uncurry,core.result.Result.Insts.CoreOpsTry.branch,empty],back alive,pass⟩⟩
        · exact ⟨next,.inr ⟨reason,by
            simp [referenceCall,stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
              vec_index_ok node,steps.try_step_project,get,target,heap.Heap.try_frame,checked,uncurry,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from],stop⟩⟩

end Lemma.Machine
