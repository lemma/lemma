module
public import Proofs.Query.ExclusionRun
public import Proofs.Query.LabelScanRun
public import Proofs.Query.ConditionMandatory
public import Proofs.Bounds.WideGuardRestrict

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

theorem checked_restrict_wide (rows : WideRows c nodes W solverHeap ms ps)
    (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ ¬ rows.region.active q ∨ ¬ WideCan c c.ann q))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (length : same.val.length = es.length) (marks : Aligned c.prog es g same.val)
    (ready : ActiveReady rows.region host m live word slot stride bit bound es)
    (active : live state prior) (paid : Passed m prior) :
    query.conditions.restrict (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) ctx h memo seeds same b state ⦃ r =>
        Returned m live prior h es (fun q => rows.region.active q → WideSplit c c.ann g (.decision b) q) r ⦄ := by
  have unseeded : ∀ q, HasEntry es q → base q = false → rows.region.active q := by
    intro q entry off
    by_contra absent
    have yes := (required q entry).mpr (.inl absent)
    simp [off] at yes
  refine spec_mono (restricted_closure (b := b) input unseeded (fun test aligned =>
    BlockedInputs.closure (aligned := test) ⟨input.total,required,aligned⟩) initial length marks
      ready.cost ready.rows ready.small ready.room ready.space active paid) ?_
  rintro r ⟨eq,writes,fit,result⟩
  refine ⟨eq,writes,fit,result.imp_left ?_⟩
  rintro ⟨alive,grants,out,answer,left,counts,correct⟩
  refine ⟨alive,grants,out,answer,left,counts,fun q entry => (correct q entry).trans ?_⟩
  constructor
  · intro hit inside
    exact (SplitBlocked.active_iff inside rows.closed).mp hit
  · intro hit
    by_cases inside : rows.region.active q
    · exact (SplitBlocked.active_iff inside rows.closed).mpr (hit inside)
    · exact .base (.inl inside)

abbrev survives (c : Ctx) (π g : Place) (field : Nat × Bool) (b : Bool) :=
  ¬ SourceExclusion c (WideSplit c c.ann g (.decision b)) g (.decision b)
    (fun q => ¬ LabelFree c.prog field q) π

omit [DecidableEq Place] in
private theorem nonzero {rows : WideRows c nodes W solverHeap ms ps} {n : Usize}
    (within : rows.region.active π)
    (decided : n = 0#usize ↔ rows.exclusion g b field π) :
    (n != 0#usize) = true ↔ survives c π g field b := by
  simp only [bne_iff_ne,ne_eq,decided,exclusion,survives,within,true_implies]

theorem direct_survives
    (rows : WideRows c nodes W solverHeap ms ps)
    (within : rows.region.active π) (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ ¬ rows.region.active q ∨ ¬ WideCan c c.ann q))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (bits : FlagsFor (es.map Entry.place) free.val (labelBit c.prog field))
    (length : same.val.length = es.length) (marks : Aligned c.prog es g same.val) :
    ∃ out, Candidate.survives Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanTypingSlot _) ⟨memo,seeds,free,target⟩ ctx h same b () = ok (.Ok out,h,()) ∧
        (out = true ↔ survives c π g field b) := by
  obtain ⟨blocked,first,decided⟩ := rows.restrict_wide (b := b) input required initial length marks
  obtain ⟨left,second,answers⟩ := rows.direct_exclude input bits label_detects decided length marks
  obtain ⟨n,get,iff⟩ := answers.read atTarget
  refine ⟨_,?_,nonzero within iff⟩
  simp only [Candidate.survives,first,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    second,vec_index_ok get]

theorem checked_survives
    (rows : WideRows c nodes W solverHeap ms ps)
    (within : rows.region.active π) (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ ¬ rows.region.active q ∨ ¬ WideCan c c.ann q))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (bits : FlagsFor (es.map Entry.place) free.val (labelBit c.prog field))
    (length : same.val.length = es.length) (marks : Aligned c.prog es g same.val)
    (ready : ActiveReady rows.region host m live word slot stride bit bound es)
    (active : live state prior) (paid : Passed m prior) :
    Candidate.survives (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) ⟨memo,seeds,free,target⟩ ctx h same b state ⦃ r =>
        Verdict m live prior h (survives c π g field b) r ⦄ := by
  obtain ⟨⟨r,h1,s⟩,call,eq,writes,space,res⟩ := spec_imp_exists
    (rows.checked_restrict_wide (b := b) input required initial length marks ready active paid)
  dsimp only at eq res
  subst h1
  simp only [Candidate.survives,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rcases res with ⟨here,pass,out,rfl,answers⟩ | ⟨rfl,stop⟩
  case inr =>
    simp only [bind_ok,WorldId.from_err,spec_ok]
    exact ⟨rfl,_,space,.inr ⟨rfl,stop⟩⟩
  refine Verdict.prepend space ?_
  obtain ⟨⟨r2,h2,t⟩,call2,eq2,more,room,res2⟩ := spec_imp_exists
    (rows.checked_exclude input bits label_detects answers length marks ready.cost ready.rows
      ready.small ready.room ready.space here pass)
  dsimp only at eq2 res2
  subst h2
  simp only [call2,uncurry,bind_ok]
  rcases res2 with ⟨alive,grants,left,rfl,decided⟩ | ⟨rfl,stop⟩
  · obtain ⟨n,get,iff⟩ := decided.read atTarget
    simp only [bind_ok,vec_index_ok get,spec_ok]
    exact ⟨rfl,_,room,.inl ⟨alive,grants,_,rfl,nonzero within iff⟩⟩
  · simp only [bind_ok,WorldId.from_err,spec_ok]
    exact ⟨rfl,_,room,.inr ⟨rfl,stop⟩⟩

end Lemma.Ir.Execution.Conditions.WideRows
