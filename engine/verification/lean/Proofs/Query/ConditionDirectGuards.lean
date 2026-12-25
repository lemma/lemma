module
public import Proofs.Query.ConditionGuards
public import Proofs.Veto.ScalarScheduleLog

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks QueryRequired PatternWitness ScalarSchedule PlanRoom QueryTable plan.occurrences.Direct.Insts

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π : Place} {d : Region c}
  {M : Type} {host : storage.Storage M} {state : M}
  {parent : Usize} {ids : Indices} {answers : Answers}
  {row : outcome.Entry} {node : ir.program.Node} {e : Entry}

variable {v : query.conditions.Occurrences} {log : List Nat}

theorem direct_record (g : Usize) (rep : Occurs v log)
    (room : log.length + 2 ≤ Usize.max) :
    ∃ dst, v.record directIds g () = ok (.Ok (),dst,()) ∧ Occurs dst (g.val :: log) := by
  obtain ⟨xs,ys,seen,again,lx,ly,first,second⟩ := rep.tracked
  obtain ⟨⟨b,s⟩,call,eq,r⟩ := spec_imp_exists (idSet_insert_spec seen g (by omega))
  change b = decide _ at eq
  subst b
  have len : (remember xs g.val).length ≤ (g.val :: log).length :=
    (remember_length _ _).trans (by simp [lx])
  have same : ∀ x, x ∈ remember xs g.val ↔ x ∈ g.val :: log := by simp [first]
  simp only [query.conditions.Occurrences.record,direct_insert_id,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  by_cases hit : g.val ∈ xs
  · obtain ⟨⟨added,t⟩,two,_,rep₂⟩ := spec_imp_exists (idSet_insert_spec again g (by omega))
    refine ⟨⟨s,t⟩,by simp [hit,two,uncurry],⟨_,_,r,rep₂,len,
      (remember_length _ _).trans (by simp [ly]),same,?_⟩⟩
    intro x
    change x ∈ remember ys g.val ↔ _
    by_cases eq : x = g.val
    · subst x
      simp [(first _).mp hit]
    · simp [eq,Ne.symm eq,second]
  · refine ⟨{v with seen := s},by simp [hit],
      ⟨_,_,r,again,len,by simp; omega,same,?_⟩⟩
    intro x
    by_cases eq : x = g.val
    · subst x
      have absent : g.val ∉ log := mt (first _).mpr hit
      simp [second,List.count_eq_zero_of_not_mem absent]
    · simp [Ne.symm eq,second]

theorem direct_guards_loop_rows {i : Usize} {v : query.conditions.Occurrences} {log : List Nat}
    (input : QueryInputs ctx h c memo es root π)
    (mapped : RowIndices es answers) (current : Indexed d es answers)
    (roots : Rooted c.prog es ids.val) (len : ids.val.length = es.length)
    (space : ∀ n xs, Authentic d es n xs → xs.length + 2 ≤ Usize.max)
    (count : i.val ≤ es.length) (scan : Recorded d es i.val log)
    (auth : Authentic d es i.val log) (tracked : Occurs v log) :
    ∃ out, Answers.guards_loop directIds answers ctx.program memo () ids v i = ok (.Ok out,()) ∧
      Selected d es out := by
  have n : memo.entries.val.length = es.length := input.memo.1.length_eq
  unfold Answers.guards_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < memo.entries.len
  case neg =>
    have eq : i.val = es.length := by scalar_tac
    rw [eq] at scan auth
    simp only [Answers.guards_loop.body,lt,↓reduceIte,bind_ok]
    exact ⟨_,rfl,v,log,rfl,scan,auth,tracked⟩
  have inside : i.val < es.length := by scalar_tac
  have cap := memo.entries.property
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  obtain ⟨e,get⟩ : ∃ e, es[i.val]? = some e := ⟨_,List.getElem?_eq_getElem inside⟩
  obtain ⟨pick,step,call⟩ := read_guard_rows input mapped current roots len get add directIds () v
  have after := scan.advance step
  have real := auth.advance step
  rw [← succ] at after real
  rw [call]
  cases pick with
  | none =>
    simp only [guardAction,bind_ok]
    exact direct_guards_loop_rows input mapped current roots len space (by omega) after real tracked
  | some g =>
    obtain ⟨dst,success,tally⟩ := direct_record g tracked (space _ _ auth)
    simp only [guardAction,success,bind_ok,uncurry]
    exact direct_guards_loop_rows input mapped current roots len space (by omega) after real tally
termination_by es.length - i.val
decreasing_by all_goals omega

theorem direct_guards_rows (input : QueryInputs ctx h c memo es root π)
    (mapped : RowIndices es answers) (current : Indexed d es answers)
    (space : ∀ n xs, Authentic d es n xs → xs.length + 2 ≤ Usize.max) :
    ∃ out, answers.guards directIds Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) ctx h memo () = ok (.Ok out,h,()) ∧
      Selected d es out := by
  obtain ⟨ids,len,roots,call⟩ := anchors_complete (same := alloc.vec.Vec.new Usize) (i := 0#usize)
    input (by simp [Rooted,alloc.vec.Vec.new]) rfl (by simp) MemberReads.direct
  obtain ⟨empty,new,valid⟩ := spec_imp_exists idSet_new_spec
  have seen0 : Recorded d es (0#usize).val [] := by
    constructor <;> simp
  have both : Occurs ⟨empty,empty⟩ [] :=
    ⟨[],[],valid,valid,by simp,by simp,by simp,by simp⟩
  obtain ⟨out,run,picks⟩ := direct_guards_loop_rows input mapped current roots len space
      (by simp) seen0 Authentic.empty both
  refine ⟨out,?_,picks⟩
  simp only [Answers.guards,anchors,Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,call,direct_new_ids,new,run]

theorem direct_guards_loop {i : Usize} {v : query.conditions.Occurrences} {log : List Nat}
    (input : QueryInputs ctx h c memo es root π)
    (mapped : Columns d h es answers) (current : Indexed d es answers)
    (roots : Rooted c.prog es ids.val) (len : ids.val.length = es.length)
    (space : ∀ n xs, Authentic d es n xs → xs.length + 2 ≤ Usize.max)
    (count : i.val ≤ es.length) (scan : Recorded d es i.val log)
    (auth : Authentic d es i.val log) (tracked : Occurs v log) :
    ∃ out, Answers.guards_loop directIds answers ctx.program memo () ids v i = ok (.Ok out,()) ∧
      Selected d es out :=
  direct_guards_loop_rows input mapped.indices current roots len space count scan auth tracked

theorem direct_guards (input : QueryInputs ctx h c memo es root π)
    (mapped : Columns d h es answers) (current : Indexed d es answers)
    (space : ∀ n xs, Authentic d es n xs → xs.length + 2 ≤ Usize.max) :
    ∃ out, answers.guards directIds Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) ctx h memo () = ok (.Ok out,h,()) ∧
      Selected d es out :=
  direct_guards_rows input mapped.indices current space

end Lemma.Ir.Execution.Conditions
