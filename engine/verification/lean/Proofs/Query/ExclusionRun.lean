module
public import Proofs.Query.ExclusionPass
public import Proofs.Query.ConditionBoth
public import Specification.Ir.LabelFree

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks QueryRequired PatternWitness PatternWitness.Work PlanRoom

variable {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π g : Place}
  {M : Type} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {parent : Usize} {bound : Nat}
  {users : Rows} {v : Votes} {row : outcome.Entry}
  {put : plan.typing.Slot M Usize} {frame : cells.FrameBuffer M}
  {cut : Cut} {facts : Facts} {has : Place → Bool} {Φ : Frame}
  [DecidableEq Place]

open plan.occurrences.Direct.Insts

variable {nodes : List ir.program.Node} {solverHeap : heap.Heap} {W : query.world.World}
  {ms : query.machine.Requireds} {ps : List Place} {field : Nat × Bool}
  {host : storage.Storage M} {word slot stride : Usize} {b : Bool} {blocked : Indices}
  {free same : Slice Bool} {bit : Place → Bool}

namespace WideRows

abbrev exclusion (rows : WideRows c nodes W solverHeap ms ps)
    (g : Place) (b : Bool) (field : Nat × Bool) (y : Place) :=
  rows.region.active y → SourceExclusion c (WideSplit c c.ann g (.decision b))
    g (.decision b) (fun q => ¬ LabelFree c.prog field q) y

private theorem exclusion_data (rows : WideRows c nodes W solverHeap ms ps)
    (input : QueryInputs ctx h c memo es root π)
    (initial : FlagsFor (es.map Entry.place) free.val bit)
    (detect : ∀ {y}, (!bit y) = true ↔ ¬ LabelFree c.prog field y)
    (decided : Decides es (fun q => rows.region.active q → WideSplit c c.ann g (.decision b) q) blocked)
    (length : same.val.length = es.length) (marks : Aligned c.prog es g same.val) :
    ∃ facts : Facts,
      ExclusionFlags es ⟨free,blocked.deref,same,b⟩ facts g (fun q => !bit q) ∧
      Closure es (facts.requires c.prog g b fun q => !bit q) (fun _ => 0) (rows.exclusion g b field) ∧
      ∀ q, HasEntry es q → early facts g b (fun q => !bit q) q = false → rows.region.active q := by
  classical
  let facts : Facts := ⟨fun q => if bit q then [] else [[.label field.1]],
    fun q => decide (WideCan c c.ann q),
    fun guard value q => decide (rows.region.active q → WideSplit c c.ann guard (.decision value) q),
    fun guard q => decide (ConditionAt c.prog guard q)⟩
  have align : ∀ q, HasEntry es q → (facts.aligned g q = true ↔ ConditionAt c.prog g q) :=
    fun _ _ => decide_eq_true_iff
  refine ⟨facts,⟨?_,aligned_inputs (c := c) length marks align,?_⟩,
    rows.exclusion_closure input.total (fun _ => detect) (fun _ => decide_eq_true_iff) (align _),?_⟩
  · intro j q key
    simpa using initial j q key
  · intro i y key
    obtain ⟨n,get,iff⟩ := decided.read key
    exact ⟨n,by simpa only [deref_val] using get,iff.trans decide_eq_true_iff.symm⟩
  · intro q _ off
    by_contra absent
    have yes : facts.blocked g b q = true := decide_eq_true (fun active => absurd active absent)
    simp [early,yes] at off

theorem direct_exclude (rows : WideRows c nodes W solverHeap ms ps)
    (input : QueryInputs ctx h c memo es root π)
    (initial : FlagsFor (es.map Entry.place) free.val bit)
    (detect : ∀ {y}, (!bit y) = true ↔ ¬ LabelFree c.prog field y)
    (decided : Decides es (fun q => rows.region.active q → WideSplit c c.ann g (.decision b) q) blocked)
    (length : same.val.length = es.length) (marks : Aligned c.prog es g same.val) :
    ∃ out, query.conditions.exclude Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanTypingSlot _) ctx h memo ⟨free,blocked.deref,same,b⟩ () = ok (.Ok out,h,()) ∧
      Decides es (rows.exclusion g b field) out := by
  obtain ⟨facts,flags,meaning,unseeded⟩ := rows.exclusion_data input initial detect decided length marks
  have count : memo.entries.len.val = es.length := input.memo.1.length_eq
  obtain ⟨⟨a,z⟩,call,init⟩ := spec_imp_exists (fill memo.entries.len 0#usize
    ⟨alloc.vec.Vec.new Indices,alloc.vec.Vec.new Usize⟩ ⟨rfl,rfl⟩ (by simp))
  rw [count] at init
  simp only [query.conditions.exclude,Votes.new,Lemma_irPlanPremisesTableBuffer.fresh,call,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  let direct : Machine := ⟨Usize.numBits,by
    rw [Usize.numBits,UScalarTy.Usize_numBits_eq]
    have := System.Platform.numBits_eq
    omega,fun _ _ => true⟩
  have passed : Passed direct [] := by simp [Passed]
  have finishDirect : ∀ {dst : Votes} {s : Unit} {history : List Event},
      Prefix (es.map Entry.place) (exclusionGate facts c.prog g b fun q => !bit q)
        (es.map Entry.place).length dst → True → Passed direct history →
      Votes.finish (Lemma_irPlanPremisesTableBuffer _) dst s ⦃ r =>
        Returned direct (fun _ _ => True) history h es (rows.exclusion g b field) (r.1,h,r.2) ⦄ := by
    intro dst s history built _ paid
    obtain ⟨reg,counts⟩ := built.complete
    obtain ⟨out,run,correct⟩ := direct_finish input.total.1.1 reg counts meaning
    cases s
    rw [run,spec_ok]
    exact ⟨rfl,[],by simp [Addressable],.inl ⟨trivial,by simpa using paid,out,rfl,correct⟩⟩
  obtain ⟨⟨r,next,⟨⟩⟩,run,eq,writes,fit,result⟩ := spec_imp_exists
    ((VoteWrites.direct direct).exclude_loop_rows (i := 0#usize) (v := ⟨a,z⟩) (state := ()) input flags
      (fun i y key _ q => rows.index_space input unseeded i y key q) finishDirect
      (by simp) (begin_prefix (by simpa using init)) trivial passed)
  dsimp only at eq result
  subst next
  rcases result with ⟨_,_,out,rfl,correct⟩ | ⟨_,denied⟩
  · exact ⟨out,run,correct⟩
  · obtain ⟨_,_,_,_,impossible⟩ := (denied.denied passed fit).2
    cases impossible

theorem checked_exclude (rows : WideRows c nodes W solverHeap ms ps)
    (input : QueryInputs ctx h c memo es root π)
    (initial : FlagsFor (es.map Entry.place) free.val bit)
    (detect : ∀ {y}, (!bit y) = true ↔ ¬ LabelFree c.prog field y)
    (decided : Decides es (fun q => rows.region.active q → WideSplit c c.ann g (.decision b) q) blocked)
    (length : same.val.length = es.length) (marks : Aligned c.prog es g same.val)
    (cost : Budget host m live word slot bound)
    (outer : FreshHost Indices host m live stride)
    (small : activeTraffic rows.region es ≤ bound)
    (room : es.length * word.val < 2 ^ (m.bits - 1))
    (space : es.length * stride.val < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    query.conditions.exclude (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) ctx h memo ⟨free,blocked.deref,same,b⟩ state ⦃ r =>
        Returned m live prior h es (rows.exclusion g b field) r ⦄ := by
  obtain ⟨facts,flags,meaning,unseeded⟩ := rows.exclusion_data input initial detect decided length marks
  have count : memo.entries.len.val = es.length := input.memo.1.length_eq
  obtain ⟨v,init,s,status⟩ := create memo.entries.len outer cost.merge.slots cost.width
    (by rwa [count]) (by rwa [count]) active paid
  have fit : Addressable m.bits (freshEvents es.length stride.val ++ freshEvents es.length word.val) := by
    by_cases zero : es.length = 0 <;> simp [Addressable,freshEvents,zero,room,space]
  rw [count] at init
  rw [count,List.append_assoc] at status
  unfold query.conditions.exclude
  rcases status with ⟨call,here,pass⟩ | ⟨call,denied⟩
  · simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine Returned.prepend fit ?_
    refine (VoteWrites.checked cost).exclude_loop_rows input flags
      (fun j y key off q => (active_index_space_of_active key off unseeded q).trans small)
      ?_ (by simp) (begin_prefix (by simpa using init)) here pass
    intro dst t history built alive grants
    obtain ⟨reg,counts⟩ := built.complete
    obtain ⟨out,correct,next,result⟩ := finish input.total.1.1 reg counts meaning
      cost.merge.slots cost.width room alive grants
    have cap : Addressable m.bits (freshEvents es.length word.val) := by
      by_cases zero : es.length = 0 <;> simp [Addressable,freshEvents,zero,room]
    rcases result with ⟨run,ok,good⟩ | ⟨run,failed⟩
    · rw [run,spec_ok]
      exact ⟨rfl,_,cap,.inl ⟨ok,good,out,rfl,correct⟩⟩
    · rw [run,spec_ok]
      exact ⟨rfl,_,cap,.inr ⟨rfl,failed⟩⟩
  · simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact ⟨rfl,_,fit,.inr ⟨rfl,denied⟩⟩

end WideRows
end Lemma.Ir.Execution.Conditions
