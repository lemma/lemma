module
public import Proofs.Query.CandidateLoop

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions.WideRows

open Lemma.eval query.conditions PatternWitness PatternWitness.Work PlanRoom plan.occurrences.Direct.Insts

variable {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π g : Place}
  {M : Type} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {bound : Nat} {host : storage.Storage M}
  {nodes : List ir.program.Node} {solverHeap : heap.Heap} {W : query.world.World}
  {ms : query.machine.Requireds} {ps : List Place} {field : Nat × Bool}
  {word slot stride bit target guard : Usize} {b : Bool} {base : Place → Bool}
  {free same seeds : Slice Bool} [DecidableEq Place]

variable {label : Usize × Bool} {ids : Slice Usize} {guards : List Place}

theorem direct_retain_label
    (rows : WideRows c nodes W solverHeap ms ps)
    (within : rows.region.active π) (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ ¬ rows.region.active q ∨ ¬ WideCan c c.ann q))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards) :
    ∃ out, query.conditions.retain_label Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _)
      ctx h ⟨memo,target,ids⟩ seeds label () = ok (.Ok out,h,()) ∧
        (out = true ↔ LabelPass c c.ann π {g | g ∈ guards} (label.1.val,label.2)) := by
  obtain ⟨free,call,bits⟩ := direct_label_free input label
  have flags := label_flags (flags := free.deref.val) (by rwa [deref_val] : free.deref.val =
    (es.map Entry.place).map (labelBit c.prog (label.1.val,label.2)))
  obtain ⟨keep,run,first⟩ := rows.direct_possible (free := free.deref) within input required initial
    atTarget flags atTarget
  simp only [query.conditions.retain_label,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,run]
  let direct : Machine := ⟨Usize.numBits,by
    rw [Usize.numBits,UScalarTy.Usize_numBits_eq]
    have := System.Platform.numBits_eq
    omega,fun _ _ => true⟩
  have passed : Passed direct [] := by simp [Passed]
  have calls : CandidateRuns Lemma_irEvalCellsFrameBuffer (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanTypingSlot _) direct (fun _ _ => True) ctx h
      ⟨memo,seeds,free.deref,target⟩ c es π (label.1.val,label.2) := by
    intro i g s history pick alive grants
    obtain ⟨out,step,answer⟩ := rows.direct_possible (free := free.deref) within input required
      initial atTarget flags pick
    cases s
    rw [step,spec_ok]
    exact Verdict.finish alive grants answer
  obtain ⟨⟨r,next,⟨⟩⟩,rest,eq,writes,fit,result⟩ := spec_imp_exists
    (retain_start (state := ()) calls mapped first trivial passed)
  dsimp only at eq result
  subst next
  rcases result with ⟨_,_,out,rfl,answer⟩ | ⟨_,denied⟩
  · exact ⟨out,rest,answer⟩
  · obtain ⟨_,_,_,_,impossible⟩ := (denied.denied passed fit).2
    cases impossible

theorem checked_retain_label
    (rows : WideRows c nodes W solverHeap ms ps)
    (within : rows.region.active π) (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ ¬ rows.region.active q ∨ ¬ WideCan c c.ann q))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (ready : ActiveReady rows.region host m live word slot stride bit bound es)
    (active : live state prior) (paid : Passed m prior) :
    query.conditions.retain_label (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      ctx h ⟨memo,target,ids⟩ seeds label state ⦃ r =>
        Verdict m live prior h (LabelPass c c.ann π {g | g ∈ guards} (label.1.val,label.2)) r ⦄ := by
  obtain ⟨free,bits,out,next,run,t,status⟩ :=
    label_storage input label ready.bits ready.cost.width ready.marks active paid
  have fit : Addressable m.bits (freshEvents es.length bit.val) := by
    by_cases zero : es.length = 0 <;> simp [Addressable,freshEvents,zero,ready.marks]
  simp only [query.conditions.retain_label,run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rcases status with ⟨ok1,here,pass⟩ | ⟨bad,denied⟩
  case inr =>
    simp only [ok.injEq,Prod.mk.injEq] at bad
    simp only [bad.1,bad.2,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨rfl,_,fit,.inr ⟨rfl,denied⟩⟩
  simp only [ok.injEq,Prod.mk.injEq] at ok1
  simp only [ok1.1,ok1.2,bind_ok]
  refine Verdict.prepend fit ?_
  have flags := label_flags (flags := free.deref.val) (by rwa [deref_val] : free.deref.val =
    (es.map Entry.place).map (labelBit c.prog (label.1.val,label.2)))
  have calls : CandidateRuns (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.typing.Slot.Blanket _ host) m live ctx h
      ⟨memo,seeds,free.deref,target⟩ c es π (label.1.val,label.2) :=
    fun pick => rows.checked_possible within input required initial atTarget flags pick ready
  obtain ⟨⟨r,h1,s⟩,call,eq,writes,space,res⟩ := spec_imp_exists (calls atTarget here pass)
  dsimp only at eq res
  subst h1
  simp only [call,uncurry,bind_ok]
  rcases res with ⟨alive,grants,keep,rfl,first⟩ | ⟨rfl,stop⟩
  · simp only [bind_ok]
    exact Verdict.prepend space (retain_start calls mapped first alive grants)
  · simp only [bind_ok,WorldId.from_err,spec_ok]
    exact ⟨rfl,_,space,.inr ⟨rfl,stop⟩⟩

end Lemma.Ir.Execution.Conditions.WideRows
