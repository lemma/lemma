module
public import Proofs.Query.CandidateRetain
public import Proofs.Query.FieldStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions.WideRows

open Classical Lemma.eval query.machine query.conditions PatternWitness PatternWitness.Work PlanRoom plan.occurrences.Direct.Insts

variable {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π g : Place}
  {M : Type} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {bound : Nat} {host : storage.Storage M}
  {nodes : List ir.program.Node} {solverHeap : heap.Heap} {W : query.world.World}
  {ms : query.machine.Requireds} {ps : List Place} {field : Nat × Bool}
  {word slot stride bit target guard : Usize} {b : Bool} {base : Place → Bool}
  {free same seeds : Slice Bool} [DecidableEq Place]

variable {label : Usize × Bool} {ids : Slice Usize} {guards : List Place}

theorem direct_filter
    (rows : WideRows c nodes W solverHeap ms ps)
    (within : rows.region.active π) (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ ¬ rows.region.active q ∨ ¬ WideCan c c.ann q))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards) (gs : alloc.vec.Vec GivenAt) :
    ∃ out, query.conditions.filter Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanPremisesTableBuffer _) Lemma_irEvalTableIndexBuffer
      ctx h ⟨memo,target,ids⟩ seeds gs () = ok (.Ok out,h,()) ∧
        out.val = gs.val.filter fun g => decide (LabelPass c c.ann π {q | q ∈ guards} (fieldOf g)) := by
  let keep := LabelPass c c.ann π {q | q ∈ guards}
  let direct : Machine := ⟨Usize.numBits,by
    rw [Usize.numBits,UScalarTy.Usize_numBits_eq]
    have := System.Platform.numBits_eq
    omega,fun _ _ => true⟩
  have passed : Passed direct [] := by simp [Passed]
  have calls : FieldRuns Lemma_irEvalCellsFrameBuffer (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      Lemma_irEvalTableIndexBuffer direct (fun _ _ => True) ctx h
      ⟨memo,target,ids⟩ seeds keep Usize.max := by
    refine field_runs le_rfl direct_fields ?_
    intro label s history alive grants
    obtain ⟨out,step,answer⟩ := rows.direct_retain_label (label := label)
      within input required initial atTarget mapped
    cases s
    rw [step,spec_ok]
    exact Verdict.finish alive grants answer
  obtain ⟨t,start,cache⟩ := FieldCache.start keep
  obtain ⟨⟨r,next,⟨⟩⟩,rest,eq,writes,fit,result⟩ := spec_imp_exists
    (calls.filter_loop (state := ()) gs gs.property cache trivial passed)
  dsimp only at eq result
  subst next
  rcases result with ⟨_,_,out,rfl,answer⟩ | ⟨_,denied⟩
  · refine ⟨out,?_,answer⟩
    simp only [query.conditions.filter,Lemma_irEvalTableIndexBuffer.index,start,
      bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    exact rest
  · obtain ⟨_,_,_,_,impossible⟩ := (denied.denied passed fit).2
    cases impossible

theorem checked_filter
    (rows : WideRows c nodes W solverHeap ms ps)
    (within : rows.region.active π) (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ ¬ rows.region.active q ∨ ¬ WideCan c c.ann q))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (gs : alloc.vec.Vec GivenAt) (small : gs.val.length ≤ bound)
    (ready : ActiveReady rows.region host m live word slot stride bit bound es)
    (active : live state prior) (paid : Passed m prior) :
    query.conditions.filter (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      ctx h ⟨memo,target,ids⟩ seeds gs state ⦃ r =>
        Filtered m live prior h (LabelPass c c.ann π {g | g ∈ guards}) gs.val r ⦄ := by
  refine ready.cost.filter_start (field_runs (by have := ready.cost.room; omega) ready.cost.fields ?_)
    gs small active paid
  intro label s history alive grants
  exact rows.checked_retain_label (label := label) within input required initial atTarget mapped
    ready alive grants

end Lemma.Ir.Execution.Conditions.WideRows
