module
public import Proofs.Query.ConditionColumn
public import Proofs.Query.ConditionObserve

@[expose] public section

open Aeneas Aeneas.Std Result WP ControlFlow Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks QueryRequired PatternWitness ScalarSchedule

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π : Place} {d : Region c}
  {M : Type} {host : storage.Storage M} {state : M}
  {parent : Usize} {ids : Indices} {answers : Answers}
  {row : outcome.Entry} {node : ir.program.Node} {e : Entry}

variable {v : query.conditions.Occurrences} {i j : Usize}

abbrev GuardAction (M : Type) := ControlFlow (M × query.conditions.Occurrences × Usize)
    (core.result.Result Indices storage.Stop × M)

def guardAction (index : table.IndexBuffer M) (state : M) (v : query.conditions.Occurrences)
    (j : Usize) (pick : Option Usize) : Result (GuardAction M) := do
  match pick with
  | none => ok (cont (state,v,j))
  | some g =>
    let (r,u,t) ← v.record index g state
    match r with
    | .Ok _ => ok (cont (t,u,j))
    | .Err reason => ok (ControlFlow.done (.Err reason,t))

set_option maxHeartbeats 850000 in
theorem guard_read {slot outside : Usize}
    (lt : i < memo.entries.len)
    (atSlot : answers.rows.val[i.val]? = some slot)
    (sub : answers.sets.len - 1#usize = ok outside)
    (add : i + 1#usize = ok j)
    (inside : slot ≠ outside)
    (raw : memo.entries.val[i.val]? = some row)
    (form : ctx.program.exprs.nodes.val[row.place.expr.val]? = some node)
    (index : table.IndexBuffer M) (state : M) (v : query.conditions.Occurrences) (ids : Indices) :
    Answers.guards_loop.body index answers ctx.program memo ids state v i =
      (do let pick ← observe memo ids row.place.frame node
          guardAction index state v j pick) := by
  unfold Answers.guards_loop.body
  simp only [lt,↓reduceIte,vec_index_ok atSlot,bind_ok,sub,bne_iff_ne.mpr inside,
    vec_index_ok raw,vec_index_ok form]
  cases node <;> simp only [observe,bind_ok,guardAction,add]
  case Choose =>
    split
    · simp only [Std.bind_assoc,bind_ok]
      congr 1
      funext a
      congr 1
      funext b
      congr 1
      funext g
      congr 1
      funext ⟨r,u,t⟩
      cases r <;> simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok]
    · simp_all only [bind_ok]

def Indexed (d : Region c) (es : List Entry) (answers : Answers) : Prop :=
  ∀ (i : Nat) y (id : Usize), (es.map Entry.place)[i]? = some y → answers.rows.val[i]? = some id →
    (id.val ≠ answers.sets.val.length - 1 ↔ d.active y)

/-- Guard selection needs valid row addresses but does not inspect the sets. -/
def RowIndices (es : List Entry) (answers : Answers) : Prop :=
  ∀ (i : Nat) y, (es.map Entry.place)[i]? = some y →
    ∃ (j : Usize) (ks : query.machine.KeySet), answers.rows.val[i]? = some j ∧
      answers.sets.val[j.val]? = some ks

theorem Columns.indices (mapped : Columns d h es answers) : RowIndices es answers := by
  intro i y get
  obtain ⟨j,ks,row,slot,_⟩ := mapped.row i y get
  exact ⟨j,ks,row,slot⟩

theorem read_guard_rows (input : QueryInputs ctx h c memo es root π)
    (mapped : RowIndices es answers) (current : Indexed d es answers)
    (roots : Rooted c.prog es ids.val) (len : ids.val.length = es.length)
    (get : es[i.val]? = some e) (add : i + 1#usize = ok j)
    (index : table.IndexBuffer M) (state : M) (v : query.conditions.Occurrences) :
    ∃ pick, NextGuard d es i.val pick ∧
      Answers.guards_loop.body index answers ctx.program memo ids state v i =
        guardAction index state v j pick := by
  have atPlace : (es.map Entry.place)[i.val]? = some e.place := by simp [get]
  obtain ⟨id,ks,atId,atSet⟩ := mapped _ _ atPlace
  have count : memo.entries.val.length = es.length := input.memo.1.length_eq
  have lt : i < memo.entries.len := by
    have := (List.getElem?_eq_some_iff.mp get).1
    scalar_tac
  have := (List.getElem?_eq_some_iff.mp atSet).1
  obtain ⟨last,sub,val⟩ := usize_sub_ok (x := answers.sets.len) (y := 1#usize) (by simp; omega)
  have lastVal : last.val = answers.sets.val.length - 1 := by simpa using val
  have active := current _ _ _ atPlace atId
  rw [← lastVal] at active
  by_cases same : id = last
  · refine ⟨none,?_,?_⟩
    · intro k
      simp only [Option.map_none,reduceCtorEq,iff_false]
      rintro ⟨x,_,loc,inside,_⟩
      rw [atPlace] at loc
      cases loc
      exact (active.mpr inside) (congrArg UScalar.val same)
    · simp only [Answers.guards_loop.body,lt,↓reduceIte,vec_index_ok atId,sub,same,bne_iff_ne,ne_eq,not_true_eq_false,
         bind_ok,add,guardAction]
  · obtain ⟨r,raw,rep⟩ := (Lemma.Machine.memoRep_get input.memo).2 _ _ get
    obtain ⟨n,pick,form,call,spec⟩ := observe_entry (row := r) input get rep.1
      (active.mp (mt UScalar.eq_of_val_eq same)) len roots
    refine ⟨pick,spec,?_⟩
    rw [guard_read (ctx := ctx) lt atId sub add same raw form,call,bind_ok]

theorem read_guard (input : QueryInputs ctx h c memo es root π)
    (mapped : Columns d h es answers) (current : Indexed d es answers)
    (roots : Rooted c.prog es ids.val) (len : ids.val.length = es.length)
    (get : es[i.val]? = some e) (add : i + 1#usize = ok j)
    (index : table.IndexBuffer M) (state : M) (v : query.conditions.Occurrences) :
    ∃ pick, NextGuard d es i.val pick ∧
      Answers.guards_loop.body index answers ctx.program memo ids state v i =
        guardAction index state v j pick :=
  read_guard_rows input mapped.indices current roots len get add index state v

end Lemma.Ir.Execution.Conditions
