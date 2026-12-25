module
public import Proofs.Query.CandidateSurvives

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

abbrev possible (c : Ctx) (π : Place) (field : Nat × Bool) (g : Place) :=
  ∃ b, survives c π g field b

omit [DecidableEq Place] in
private theorem other_side (first : ¬ survives c π g field false) :
    survives c π g field true ↔ possible c π field g := by
  refine ⟨fun hit => ⟨true,hit⟩,?_⟩
  rintro ⟨b,hit⟩
  cases b
  · exact (first hit).elim
  · exact hit

theorem direct_possible
    (rows : WideRows c nodes W solverHeap ms ps)
    (within : rows.region.active π) (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ ¬ rows.region.active q ∨ ¬ WideCan c c.ann q))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (bits : FlagsFor (es.map Entry.place) free.val (labelBit c.prog field))
    (pick : (es.map Entry.place)[guard.val]? = some g) :
    ∃ out, Candidate.possible Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _)
      ⟨memo,seeds,free,target⟩ ctx h guard () = ok (.Ok out,h,()) ∧
        (out = true ↔ possible c π field g) := by
  obtain ⟨dst,size,aligned,call⟩ := align_loop (same := alloc.vec.Vec.new Bool) (i := 0#usize)
    input pick (by simp [Aligned,alloc.vec.Vec.new]) rfl (by simp) MemberReads.direct
  have move := fun b => rows.direct_survives (b := b) (same := dst.deref) within input required
    initial atTarget bits (by rwa [deref_val]) (g := g) (by rwa [deref_val])
  obtain ⟨out,run,first⟩ := move false
  simp only [Candidate.possible,query.conditions.flags,Lemma_irPlanPremisesTableBuffer.fresh,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,call,run]
  cases out
  · obtain ⟨next,run2,second⟩ := move true
    exact ⟨next,by simpa using run2,second.trans (other_side (by simpa using first.symm))⟩
  · exact ⟨true,rfl,iff_of_true rfl ⟨false,first.mp rfl⟩⟩

theorem checked_possible
    (rows : WideRows c nodes W solverHeap ms ps)
    (within : rows.region.active π) (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ ¬ rows.region.active q ∨ ¬ WideCan c c.ann q))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (bits : FlagsFor (es.map Entry.place) free.val (labelBit c.prog field))
    (pick : (es.map Entry.place)[guard.val]? = some g)
    (ready : ActiveReady rows.region host m live word slot stride bit bound es)
    (active : live state prior) (paid : Passed m prior) :
    Candidate.possible (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      ⟨memo,seeds,free,target⟩ ctx h guard state ⦃ r =>
        Verdict m live prior h (possible c π field g) r ⦄ := by
  obtain ⟨dst,size,aligned,out,next,run,t,status⟩ :=
    flag_storage input pick ready.bits ready.cost.width ready.marks active paid
  have fit : Addressable m.bits (freshEvents es.length bit.val) := by
    by_cases zero : es.length = 0 <;> simp [Addressable,freshEvents,zero,ready.marks]
  simp only [Candidate.possible,run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rcases status with ⟨ok1,here,pass⟩ | ⟨bad,denied⟩
  case inr =>
    simp only [ok.injEq,Prod.mk.injEq] at bad
    simp only [bad.1,bad.2,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨rfl,_,fit,.inr ⟨rfl,denied⟩⟩
  simp only [ok.injEq,Prod.mk.injEq] at ok1
  simp only [ok1.1,ok1.2,bind_ok]
  refine Verdict.prepend fit ?_
  have step := fun b {s history} (alive : live s history) (grants : Passed m history) =>
    rows.checked_survives (b := b) (same := dst.deref) within input required initial atTarget bits
      (by rwa [deref_val]) (g := g) (by rwa [deref_val]) ready alive grants
  obtain ⟨⟨r,h1,s⟩,call,eq,writes,space,res⟩ := spec_imp_exists (step false here pass)
  dsimp only at eq res
  subst h1
  simp only [call,uncurry,bind_ok]
  rcases res with ⟨alive,grants,left,rfl,first⟩ | ⟨rfl,stop⟩
  case inr =>
    simp only [bind_ok,WorldId.from_err,spec_ok]
    exact ⟨rfl,_,space,.inr ⟨rfl,stop⟩⟩
  cases left
  · simp only [bind_ok,Bool.false_eq_true,↓reduceIte]
    refine Verdict.prepend space ?_
    rw [← other_side (by simpa using first.symm : ¬ survives c π g field false)]
    exact step true alive grants
  · simp only [bind_ok,↓reduceIte,spec_ok]
    exact ⟨rfl,_,space,.inl ⟨alive,grants,true,rfl,iff_of_true rfl ⟨false,first.mp rfl⟩⟩⟩

end Lemma.Ir.Execution.Conditions.WideRows
