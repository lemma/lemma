module
public import Proofs.Query.ConditionGuardLoop
public import Proofs.Veto.ScalarScheduleLog

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks QueryRequired PatternWitness ScalarSchedule PlanRoom QueryTable

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π : Place} {d : Region c}
  {M : Type} {host : storage.Storage M} {state : M}
  {parent : Usize} {ids : Indices} {answers : Answers}
  {row : outcome.Entry} {node : ir.program.Node} {e : Entry}

variable {m : Machine} {live : M → List Event → Prop} {prior : List Event} {word slot : Usize}
  {bound : Nat} {v : query.conditions.Occurrences} {i : Usize} {log : List Nat}

theorem empty_guard_set {s : query.table.IdSet}
    (call : query.table.IdSet.new = ok s) : IdSetRep s [] := by
  obtain ⟨dst,run,wf⟩ := spec_imp_exists idSet_new_spec
  rw [call] at run
  cases ok_injective run
  exact wf

set_option maxHeartbeats 650000 in
theorem guard_storage_rows (input : QueryInputs ctx h c memo es root π)
    (mapped : RowIndices es answers) (current : Indexed d es answers)
    (cost : Budget host m live word slot bound) (space : es.length ≤ bound)
    (room : es.length * word.val < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    answers.guards (table.IndexBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket _ host) ctx h memo state ⦃ r =>
      r.2.1 = h ∧ SelectionResult d es m live prior (r.1,r.2.2) ⦄ := by
  obtain ⟨ids,len,roots,out,next,run,t,status⟩ :=
    anchor_storage input cost.merge.slots cost.width room active paid
  have fit : Addressable m.bits (freshEvents es.length word.val) := by
    by_cases zero : es.length = 0 <;> simp [Addressable,freshEvents,zero,room]
  unfold Answers.guards
  simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rcases status with ⟨ok1,here,pass⟩ | ⟨bad,denied⟩
  case inr =>
    simp only [ok.injEq,Prod.mk.injEq] at bad
    simp only [bad.1,bad.2,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨True.intro,_,fit,.inr ⟨rfl,denied⟩⟩
  simp only [ok.injEq,Prod.mk.injEq] at ok1
  simp only [ok1.1,ok1.2,bind_ok]
  have budget := (MergeWrites.start (bound := bound) cost.merge.wordSize).layout cost.layout cost.items
  obtain ⟨s,first⟩ := cost.merge.empty_decision cost.width here pass
  rcases first with ⟨seen,one,live₁,paid₁,empty⟩ | ⟨reason,one,stop⟩
  case inr =>
    obtain rfl := (stop.denied pass budget).1
    simp only [one,uncurry,bind_ok,WorldId.from_err,spec_ok]
    rw [List.append_assoc] at stop
    exact ⟨True.intro,_,fit.append budget,.inr ⟨rfl,stop⟩⟩
  simp only [one,uncurry,bind_ok]
  obtain ⟨u,second⟩ := cost.merge.empty_decision cost.width live₁ paid₁
  rcases second with ⟨repeated,two,live₂,paid₂,blank⟩ | ⟨reason,two,stop⟩
  case inr =>
    obtain rfl := (stop.denied paid₁ budget).1
    simp only [two,uncurry,bind_ok,WorldId.from_err,spec_ok]
    rw [List.append_assoc,List.append_assoc] at stop
    exact ⟨True.intro,_,fit.append (budget.append budget),.inr ⟨rfl,stop⟩⟩
  simp only [two,uncurry,bind_ok]
  have seen0 : Recorded d es (0#usize).val [] := by
    constructor <;> simp
  have both : Occurs ⟨seen,repeated⟩ [] :=
    ⟨[],[],empty_guard_set empty,empty_guard_set blank,by simp,by simp,by simp,by simp⟩
  obtain ⟨⟨r,z⟩,call,post⟩ := spec_imp_exists (SelectionResult.prepend fit
    (SelectionResult.prepend budget (SelectionResult.prepend budget
      (guards_loop_rows input mapped current roots len cost space (by simp) seen0
        Authentic.empty both live₂ paid₂))))
  simp only [call,uncurry,bind_ok,spec_ok]
  exact ⟨True.intro,post⟩

theorem guard_storage (input : QueryInputs ctx h c memo es root π)
    (mapped : Columns d h es answers) (current : Indexed d es answers)
    (cost : Budget host m live word slot bound) (space : es.length ≤ bound)
    (room : es.length * word.val < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    answers.guards (table.IndexBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket _ host) ctx h memo state ⦃ r =>
      r.2.1 = h ∧ SelectionResult d es m live prior (r.1,r.2.2) ⦄ :=
  guard_storage_rows input mapped.indices current cost space room active paid

end Lemma.Ir.Execution.Conditions
