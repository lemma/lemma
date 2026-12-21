module
public import Proofs.Plan.TypeRemember
public import Proofs.Plan.TypeSlots

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec plan.typing plan.occurrences CopyTrace plan.premises

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {s : BinderLayout} {g : Growth} {stride : Usize}
  {index : Option eval.table.KeyTable} {rp : ir.program.Program}
  {t : Typer} {x scope : Usize}

abbrev inferWith (host : eval.storage.Storage M) :=
  Typer.try_least (InferenceBuffer.Blanket host)
    (Slot.Blanket ScopeNode host) (Slot.Blanket ir.syntax.Ty host) (Slot.Blanket Frame host)
    (Slot.Blanket (Usize × Option ir.syntax.Ty) host)
    (TableBuffer.Blanket Usize host) (TableBuffer.Blanket (Usize × I64) host)
    (TableBuffer.Blanket ir.syntax.KeyPart host)

/-- A saved negative answer bypasses the stack just like a saved positive
answer. A denial while copying leaves the original memo available. -/
theorem checked_inference_hit (physical : BinderHost host m live s)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    {value : Option ir.syntax.Ty}
    (hit : directRecall t x scope () = ok (.Ok (some value),())) :
    let history := prior ++ s.sizes.cached value
    let call := inferWith host t index rp scope x state
    ∃ next, (call = ok (.Ok value,t,next) ∧ live next history ∧ Passed m history) ∨
      ∃ reason, call = ok (.Err reason,t,next) ∧ SC.WriteStop m history reason := by
  obtain ⟨next,⟨read,alive,pass⟩ | ⟨reason,read,deny⟩⟩ :=
    checked_recall physical here passed width t x scope hit
  · exact ⟨next,.inl ⟨by simp [inferWith,Typer.try_least,read,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch],alive,pass⟩⟩
  · exact ⟨next,.inr ⟨reason,by simp [inferWith,Typer.try_least,read,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from],deny⟩⟩

abbrev inferLoopWith (host : eval.storage.Storage M) :=
  Typer.try_least_loop (InferenceBuffer.Blanket host)
    (Slot.Blanket ScopeNode host) (Slot.Blanket ir.syntax.Ty host) (Slot.Blanket Frame host)
    (Slot.Blanket (Usize × Option ir.syntax.Ty) host)
    (TableBuffer.Blanket Usize host) (TableBuffer.Blanket (Usize × I64) host)
    (TableBuffer.Blanket ir.syntax.KeyPart host)

/-- A miss enters the actual loop with a single active frame and the host
returned by its allocation. A refusal leaves the typer unchanged. -/
theorem checked_inference_miss
    (physical : g.At host m live stride state prior (alloc.vec.Vec.new Frame))
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    {f : Frame} (miss : Typer.recorded t x scope = ok none)
    (frame : t.frame rp x scope = ok f) :
    let history := prior ++ frameWrite g stride.val 0 0
    let call := inferWith host t index rp scope x state
    ∃ next, (∃ stack : alloc.vec.Vec Frame, stack.val = [f] ∧
        call = inferLoopWith host t index rp next stack 1#usize (.Ok none) ∧
        live next history ∧ Passed m history) ∨
      ∃ reason, call = ok (.Err reason,t,next) ∧ SC.WriteStop m history reason := by
  obtain ⟨stack,push,contents⟩ := Spec'.push (alloc.vec.Vec.new Frame) f (by simp; scalar_tac)
  have enter : try_enter (Direct.Insts.Lemma_irPlanTypingSlot Frame)
      (alloc.vec.Vec.new Frame) 0#usize f () = ok (.Ok (),stack,()) := by
    simp [try_enter,Direct.Insts.Lemma_irPlanTypingSlot.store,push,uncurry]
  obtain ⟨next,⟨write,alive,pass⟩ | ⟨reason,write,deny⟩⟩ :=
    checked_enter physical here passed width (by simp) (by scalar_tac) enter
  · exact ⟨next,.inl ⟨stack,by simpa using contents,by
      simp [inferWith,Typer.try_least,Typer.try_recall,miss,frame,write,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,inferLoopWith],alive,pass⟩⟩
  · exact ⟨next,.inr ⟨reason,by
      simp [inferWith,Typer.try_least,Typer.try_recall,miss,frame,write,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],deny⟩⟩

end Lemma.Link.PlanRoom
