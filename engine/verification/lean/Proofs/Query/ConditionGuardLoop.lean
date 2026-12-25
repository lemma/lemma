module
public import Proofs.Query.ConditionGuardStep
public import Proofs.Veto.ScalarScheduleLog

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks QueryRequired PatternWitness ScalarSchedule PlanRoom

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π : Place} {d : Region c}
  {M : Type} {host : storage.Storage M} {state : M}
  {parent : Usize} {ids : Indices} {answers : Answers}
  {row : outcome.Entry} {node : ir.program.Node} {e : Entry}

variable {m : Machine} {live : M → List Event → Prop} {prior : List Event} {word slot : Usize}
  {bound : Nat} {v : query.conditions.Occurrences} {i : Usize} {log : List Nat}

def Selected (d : Region c) (es : List Entry) (ids : Indices) :=
  ∃ (v : query.conditions.Occurrences) (log : List Nat), ids = v.repeated.items ∧
    Recorded d es es.length log ∧ Authentic d es es.length log ∧ Occurs v log

def SelectionResult (d : Region c) (es : List Entry) (m : Machine)
    (live : M → List Event → Prop) (prior : List Event)
    (r : core.result.Result Indices storage.Stop × M) : Prop :=
  ∃ writes, Addressable m.bits writes ∧
    ((live r.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
      ∃ v, r.1 = .Ok v ∧ Selected d es v) ∨
      (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused))

theorem SelectionResult.prepend {writes : List Event}
    {call : Result (core.result.Result Indices storage.Stop × M)}
    (fit : Addressable m.bits writes)
    (tail : call ⦃ r => SelectionResult d es m live (prior ++ writes) r ⦄) :
    call ⦃ r => SelectionResult d es m live prior r ⦄ := by
  refine spec_mono tail ?_
  rintro r ⟨more,space,answer⟩
  rw [List.append_assoc] at answer
  exact ⟨_,fit.append space,answer⟩

set_option maxHeartbeats 650000 in
theorem guards_loop_rows {i : Usize} {v : query.conditions.Occurrences} {log : List Nat}
    {state : M} {prior : List Event}
    (input : QueryInputs ctx h c memo es root π)
    (mapped : RowIndices es answers) (current : Indexed d es answers)
    (roots : Rooted c.prog es ids.val) (len : ids.val.length = es.length)
    (cost : Budget host m live word slot bound) (space : es.length ≤ bound)
    (count : i.val ≤ es.length) (scan : Recorded d es i.val log)
    (auth : Authentic d es i.val log) (tracked : Occurs v log)
    (active : live state prior) (paid : Passed m prior) :
    Answers.guards_loop (table.IndexBuffer.Blanket host) answers ctx.program memo state ids v i
      ⦃ r => SelectionResult d es m live prior r ⦄ := by
  have n : memo.entries.val.length = es.length := input.memo.1.length_eq
  unfold Answers.guards_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < memo.entries.len
  case neg =>
    have eq : i.val = es.length := by scalar_tac
    rw [eq] at scan auth
    simp only [Answers.guards_loop.body,lt,↓reduceIte,bind_ok,spec_ok]
    refine ⟨[],by simp [Addressable],.inl ?_⟩
    rw [List.append_nil]
    exact ⟨active,paid,_,rfl,v,log,rfl,scan,auth,tracked⟩
  have inside : i.val < es.length := by scalar_tac
  have cap := memo.entries.property
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  obtain ⟨e,get⟩ : ∃ e, es[i.val]? = some e := ⟨_,List.getElem?_eq_getElem inside⟩
  obtain ⟨pick,step,call⟩ := read_guard_rows input mapped current roots len get add (table.IndexBuffer.Blanket host) state v
  have after := scan.advance step
  have real := auth.advance step
  rw [← succ] at after real
  rw [call]
  cases pick with
  | none =>
    simp only [guardAction,bind_ok]
    exact guards_loop_rows input mapped current roots len cost space (by omega) after real tracked active paid
  | some g =>
    obtain ⟨writes,fit,dst,next,success | denial⟩ :=
      record g cost tracked (scan.length.trans_lt (inside.trans_le space)) active paid
    · obtain ⟨recorded,here,pass,tally⟩ := success
      simp only [guardAction,recorded,bind_ok,uncurry]
      exact SelectionResult.prepend fit
        (guards_loop_rows input mapped current roots len cost space (by omega) after real tally here pass)
    · simp only [guardAction,denial.1,bind_ok,uncurry,spec_ok]
      exact ⟨_,fit,.inr ⟨rfl,denial.2⟩⟩
termination_by es.length - i.val
decreasing_by all_goals omega

theorem guards_loop {i : Usize} {v : query.conditions.Occurrences} {log : List Nat}
    {state : M} {prior : List Event}
    (input : QueryInputs ctx h c memo es root π)
    (mapped : Columns d h es answers) (current : Indexed d es answers)
    (roots : Rooted c.prog es ids.val) (len : ids.val.length = es.length)
    (cost : Budget host m live word slot bound) (space : es.length ≤ bound)
    (count : i.val ≤ es.length) (scan : Recorded d es i.val log)
    (auth : Authentic d es i.val log) (tracked : Occurs v log)
    (active : live state prior) (paid : Passed m prior) :
    Answers.guards_loop (table.IndexBuffer.Blanket host) answers ctx.program memo state ids v i
      ⦃ r => SelectionResult d es m live prior r ⦄ :=
  guards_loop_rows input mapped.indices current roots len cost space count scan auth tracked active paid

end Lemma.Ir.Execution.Conditions
