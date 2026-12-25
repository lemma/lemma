module
public import Proofs.Query.WideColumnsLoop

/-! Widening appends one outside slot and reserves two vectors of memo
length. Their fills do not allocate. Every refusal is located in the
actual prefix ending at the corresponding request. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions query.machine PlanRoom plan.occurrences.Direct.Insts

variable {c : Ctx} {es : List Entry} {ctx : context.Ctx} {memo : outcome.Memo}
  {W : query.world.World} {h : heap.Heap} {ms : Requireds} {ps : List Place}
  {root : outcome.Place} {π : Place} {M : Type} {host : storage.Storage M}
  {m : Machine} {live : M → List Event → Prop} {state : M} {prior : List Event}
  {stride word flag : Usize}

abbrev WideningOutput (M : Type) := core.result.Result (Answers × alloc.vec.Vec Bool) storage.Stop × M

def WideningResult (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (d : Region c) (es : List Entry) (direct : Result (WideningOutput Unit)) (r : WideningOutput M) : Prop :=
  ∃ writes, Addressable m.bits writes ∧
    ((live r.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧ direct = ok (r.1,()) ∧
      ∃ a bits, r.1 = .Ok (a,bits) ∧ WideColumns d es a bits) ∨
    (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused))

set_option maxHeartbeats 600000 in
theorem WideRows.checked_widening (rows : WideRows c ctx.program.exprs.nodes.val W h ms ps)
    (input : QueryInputs ctx h c memo es root π)
    (slots : SlotsAt KeySet host m live stride) (words : FreshHost Usize host m live word)
    (flags : FreshHost Bool host m live flag) (width : m.bits = Usize.numBits)
    (sets : (ms.sets.val.length + 1) * stride.val < 2 ^ (m.bits - 1))
    (indices : es.length * word.val < 2 ^ (m.bits - 1))
    (marks : es.length * flag.val < 2 ^ (m.bits - 1))
    (here : live state prior) (paid : Passed m prior) :
    Answers.widening (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      W.table ms.finished.slice memo ms.sets state
      ⦃ WideningResult m live prior rows.region es (directWidening W ms memo) ⦄ := by
  obtain ⟨g,next,status⟩ := SlotsAt.write slots width here paid (v := ms.sets) .All rows.small.1
  have fit := g.push_layout sets
  unfold directWidening Answers.widening
  rcases status with ⟨dst,store,push,alive,grants⟩ | ⟨reason,store,failed⟩
  case inr =>
    obtain rfl := (failed.denied paid fit).1
    simp only [store,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact ⟨_,fit,.inr ⟨rfl,failed⟩⟩
  simp only [store,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,Lemma_irPlanPremisesTableBuffer.fresh]
  have count : memo.entries.len.val = es.length := input.memo.1.length_eq
  have address : ∀ s : Usize, es.length * s.val < 2 ^ (m.bits - 1) →
      Addressable m.bits (freshEvents memo.entries.len.val s.val) := by
    intro s bytes
    rw [count]
    by_cases zero : es.length = 0 <;> simp [Addressable,freshEvents,zero,bytes]
  have ids := fit.append (address word indices)
  obtain ⟨later,fresh⟩ := supply_row words alive grants width memo.entries.len
    (by rwa [← width,count])
  rcases fresh with ⟨supply,active,pass⟩ | ⟨supply,denied⟩
  case inr =>
    simp only [supply,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨_,ids,.inr ⟨rfl,by rw [← List.append_assoc]; exact denied⟩⟩
  simp only [supply,uncurry,bind_ok]
  have total := ids.append (address flag marks)
  obtain ⟨last,reserved⟩ := supply_row flags active pass width memo.entries.len
    (by rwa [← width,count])
  rcases reserved with ⟨ready,done,passed⟩ | ⟨ready,denied⟩
  case inr =>
    simp only [ready,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨_,total,.inr ⟨rfl,by rw [← List.append_assoc,← List.append_assoc]; exact denied⟩⟩
  obtain ⟨v,b,call,full⟩ := rows.widening_loop (i := 0#usize) (v := alloc.vec.Vec.new Usize)
    (bits := alloc.vec.Vec.new Bool) input (Replay.vec_push_ok_val push) ⟨rfl,by simp⟩ rfl (by simp)
  simp only [ready,uncurry,bind_ok,call,spec_ok]
  refine ⟨_,total,.inl ?_⟩
  rw [← List.append_assoc,← List.append_assoc]
  exact ⟨done,passed,rfl,_,_,rfl,full⟩

end Lemma.Ir.Execution.Conditions
