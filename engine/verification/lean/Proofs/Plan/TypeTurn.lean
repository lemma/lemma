module
public import Proofs.Plan.TypeBody

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec plan.typing plan.occurrences CopyTrace plan.premises

abbrev turnWith {M : Type} (host : eval.storage.Storage M) :=
  Typer.try_turn (InferenceBuffer.Blanket host)
    (Slot.Blanket ScopeNode host) (Slot.Blanket ir.syntax.Ty host) (Slot.Blanket Frame host)
    (Slot.Blanket (Usize × Option ir.syntax.Ty) host)
    (TableBuffer.Blanket Usize host) (TableBuffer.Blanket (Usize × I64) host)
    (TableBuffer.Blanket ir.syntax.KeyPart host)

def TurnResult {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (state : M) (history : List Event)
    (t : Typer) (index : Option eval.table.KeyTable) (rp : ir.program.Program)
    (stack : alloc.vec.Vec Frame) (top : Usize) (out : Typer) (frames : alloc.vec.Vec Frame)
    (cursor : Usize) (answer : Option ir.syntax.Ty) : Prop :=
  let call := turnWith host t index rp stack top state
  ∃ next, (call = ok (.Ok (cursor,answer),out,frames,next) ∧
      live next history ∧ Passed m history) ∨
    ∃ reason t' frames', call = ok (.Err reason,t',frames',next) ∧
      SC.WriteStop m history reason

structure TurnWrites (t : Typer) (index : Option eval.table.KeyTable) (rp : ir.program.Program)
    (stack : alloc.vec.Vec Frame) (top : Usize) (out : Typer) (frames : alloc.vec.Vec Frame)
    (cursor : Usize) (answer : Option ir.syntax.Ty) : Prop where
  scheduled : ∀ s : InferenceLayout, ∃ events : List Event,
    (s.Fits → Addressable 64 events) ∧
    ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop} {state : M} {prior : List Event},
    InferenceHost host m live s → live state prior → Passed m prior →
      TurnResult host m live state (prior ++ events) t index rp stack top out frames cursor answer
  observed : ∀ {s : InferenceLayout} {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop} {state : M} {prior : List Event},
    TurnHost host m live s → live state prior → Passed m prior →
    ∃ events : List Event, (s.Fits → Addressable 64 events) ∧
      TurnResult host m live state (prior ++ events) t index rp stack top out frames cursor answer

variable {index : Option eval.table.KeyTable} {rp : ir.program.Program}
  {t mid out : Typer} {x scope top cur : Usize} {f child : Frame}
  {stack frames : alloc.vec.Vec Frame} {value : Option ir.syntax.Ty}

structure TurnStart (t : Typer) (index : Option eval.table.KeyTable) (rp : ir.program.Program)
    (stack : alloc.vec.Vec Frame) (top cur : Usize) (f : Frame) (mid : Typer) (step : Step) : Prop where
  sub : top - 1#usize = ok cur
  get : stack.index_usize cur = ok f
  run : StepWrites (decideStep t index rp f) step mid

theorem TurnStart.finish {step : Step} {cursor : Usize}
    (start : TurnStart t index rp stack top cur f mid step)
    (parent : Frame) (cached : Option ir.syntax.Ty) (store : Bool) (events : InferenceLayout → List Event)
    (room : ∀ s, s.Fits → Addressable 64 (events s))
    (finish : ∀ (s : InferenceLayout) {M : Type} {host : eval.storage.Storage M}
        {m : Machine} {live : M → List Event → Prop} {state current : M} {prior : List Event},
      TurnSpace host m live s prior stack mid.memo f.expr parent cached store →
      Typer.try_step (InferenceBuffer.Blanket host) (Slot.Blanket ScopeNode host)
        (TableBuffer.Blanket Usize host) (TableBuffer.Blanket (Usize × I64) host)
        (TableBuffer.Blanket ir.syntax.KeyPart host) t index rp f state = ok (.Ok step,mid,current) →
      live current prior → Passed m prior →
      TurnResult host m live state (prior ++ events s) t index rp stack top out frames cursor value) :
    TurnWrites t index rp stack top out frames cursor value := by
  constructor
  · intro s
    obtain ⟨xs,layout,rule⟩ := start.run.scheduled s
    refine ⟨xs ++ events s,fun fit => (layout fit).append (room s fit),?_⟩
    intro M host m live state prior physical here passed
    rw [← List.append_assoc]
    obtain ⟨current,⟨run,ready,passStep⟩ | ⟨reason,stopped,run,deny⟩⟩ := rule physical here passed
    · exact finish s (physical.turn _ stack mid.memo f.expr parent cached store) run ready passStep
    · dsimp only [decideStep] at run
      exact ⟨current,.inr ⟨reason,stopped,stack,by simp [turnWith,Typer.try_turn,start.sub,
        start.get,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],deny.append _⟩⟩
  · intro s M host m live state prior physical here passed
    obtain ⟨xs,layout,current,⟨run,ready,passStep⟩ | ⟨reason,stopped,run,deny⟩⟩ :=
      start.run.observed physical.toStepHost here passed
    · obtain ⟨g,stk,kids,buffers⟩ := physical.held (prior ++ xs) stack mid.memo f.expr parent cached store
      let localLayout := { s with memo := g, stack := stk, children := fun _ _ => kids }
      refine ⟨xs ++ events localLayout,fun fit => (layout fit).append (room localLayout (by
        cases fit; constructor <;> assumption)),?_⟩
      rw [← List.append_assoc]
      exact finish localLayout buffers run ready passStep
    · dsimp only [decideStep] at run
      exact ⟨xs,layout,current,.inr ⟨reason,stopped,stack,by simp [turnWith,Typer.try_turn,start.sub,
        start.get,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],deny⟩⟩

theorem turn_enter (start : TurnStart t index rp stack top cur f mid (.Eval x scope))
    (depth : top.val ≤ Ir.nodeLimit)
    (miss : Typer.recorded mid x scope = ok none)
    (make : mid.frame rp x scope = ok child)
    (inside : top.val ≤ stack.val.length) (small : top.val < Usize.max)
    (direct : try_enter (Direct.Insts.Lemma_irPlanTypingSlot Frame) stack top child () =
      ok (.Ok (),frames,()))
    {cursor : Usize} (add : top + 1#usize = ok cursor) :
    TurnWrites t index rp stack top mid frames cursor none := by
  refine start.finish f none false (fun s => frameWrite s.stack s.frame.val stack.val.length top.val)
    (fun s fit => fit.frame depth) ?_
  intro s M host m live state current prior physical run ready passStep
  unfold TurnResult
  obtain ⟨next,⟨write,alive,pass⟩ | ⟨reason,write,deny⟩⟩ :=
    checked_enter (physical.frames ready) ready passStep physical.table.width inside small direct
  · exact ⟨next,.inl ⟨by simp [turnWith,Typer.try_turn,start.sub,start.get,run,
      Typer.try_recall,miss,make,write,add,uncurry,core.result.Result.Insts.CoreOpsTry.branch],alive,pass⟩⟩
  · exact ⟨next,.inr ⟨reason,mid,stack,by simp [turnWith,Typer.try_turn,start.sub,start.get,
      run,Typer.try_recall,miss,make,write,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from],deny⟩⟩

def childEvents (s : InferenceLayout) (f : Frame) (value : Option ir.syntax.Ty) :=
  operandWrite (s.children f.expr f.scope) s.operand.val f.kids.val.length value.isSome

theorem turn_hit (start : TurnStart t index rp stack top cur f mid (.Eval x scope))
    (copy : CachedRoom value) (count : f.kids.val.length ≤ Ir.nodeLimit)
    (hit : directRecall mid x scope () = ok (.Ok (some value),()))
    {back : Frame → alloc.vec.Vec Frame}
    (get : stack.index_mut_usize cur = ok (f,back))
    (small : f.kids.val.length < Usize.max)
    (direct : directDeliver f value () = ok (.Ok (),child,())) :
    TurnWrites t index rp stack top mid (back child) top none := by
  refine start.finish f value false (fun s => s.copies.sizes.cached value ++ childEvents s f value)
    (fun s fit => (copy s).append (fit.operand count _ _)) ?_
  intro s M host m live state current prior physical run ready passStep
  unfold TurnResult
  have width := physical.table.width
  rw [← List.append_assoc]
  obtain ⟨after,⟨read,alive,pass⟩ | ⟨reason,read,deny⟩⟩ :=
    checked_recall physical.copies ready passStep width mid x scope hit
  · obtain ⟨next,⟨write,valid,granted⟩ | ⟨reason,write,deny⟩⟩ :=
      checked_deliver (physical.operands alive) alive pass width small direct
    · exact ⟨next,.inl ⟨by simp [turnWith,Typer.try_turn,start.sub,start.get,run,
        read,get,write,uncurry,core.result.Result.Insts.CoreOpsTry.branch],valid,granted⟩⟩
    · exact ⟨next,.inr ⟨reason,mid,back f,by simp [turnWith,Typer.try_turn,start.sub,start.get,
        run,read,get,write,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],deny⟩⟩
  · exact ⟨after,.inr ⟨reason,mid,stack,by simp [turnWith,Typer.try_turn,start.sub,start.get,
      run,read,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from],SC.WriteStop.append deny _⟩⟩

end Lemma.Link.PlanRoom
