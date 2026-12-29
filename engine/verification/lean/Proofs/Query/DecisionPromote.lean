module
public import Proofs.Query.DecisionIndex

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryTable

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec eval.query.table

/-- Reindexing consumes an ordered prefix. The unused suffix is read from
the same immutable slice for the whole traversal. -/
theorem index_next {items : Slice Usize} {i : Usize} {t : eval.table.KeyTable}
    (lt : i.val < items.val.length)
    (inv : IdIndex t ((items.val.take i.val).map (·.val))) :
    ∃ added t', t.insert (items.val[i.val],0#usize,0#usize) i =
      ok (added,t') ∧ IdIndex t' ((items.val.take (i.val+1)).map (·.val)) := by
  obtain ⟨⟨added,t'⟩,call,ans⟩ := spec_imp_exists (index_push inv items.val[i.val] i
    (fun _ => by simp only [List.length_map,List.length_take]; scalar_tac))
  refine ⟨added,t',call,?_⟩
  rw [List.take_succ_eq_append_getElem lt, List.map_append, List.map_singleton]
  rcases ans with ⟨_,_,done⟩ | ⟨_,present,rfl⟩
  · exact done
  · refine ⟨inv.1,fun a b c => ?_⟩
    rw [inv.2, List.mem_append, List.mem_singleton]
    refine and_congr ?_ Iff.rfl
    exact ⟨Or.inl, fun h => h.elim id fun e => e.symm ▸ present⟩

abbrev directIds := plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer

theorem promote_rows (items : Slice Usize)
    (t : eval.table.KeyTable) (i : Usize)
    (inv : IdIndex t ((items.val.take i.val).map (·.val))) :
    ∃ dst, IdSet.promote_loop directIds items () t i = ok (.Ok dst,()) ∧
      IdIndex dst (items.val.map (·.val)) := by
  unfold IdSet.promote_loop
  rw [loop.eq_1]
  simp only [IdSet.promote_loop.body]
  by_cases done : ¬ i < items.len
  · have le : items.val.length ≤ i.val := by scalar_tac
    exact ⟨t,by simp [done], by simpa [List.take_of_length_le le] using inv⟩
  have lt : i.val < items.val.length := by scalar_tac
  obtain ⟨added,t',call,next⟩ := index_next lt inv
  obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have hj : j.val = i.val + 1 := by simpa using eq
  rw [← hj] at next
  obtain ⟨dst,run,final⟩ := promote_rows items t' j next
  refine ⟨dst,?_,final⟩
  simp only [not_not.mp done,ite_true,slice_index_ok (List.getElem?_eq_getElem lt),
    plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,
    call,inc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact run
termination_by items.val.length - i.val
decreasing_by omega

theorem promote_spec (items : Slice Usize) :
    ∃ dst, IdSet.promote directIds items () = ok (.Ok dst,()) ∧
      IdIndex dst (items.val.map (·.val)) := by
  obtain ⟨t,start,inv⟩ := spec_imp_exists index_start
  obtain ⟨dst,run,final⟩ := promote_rows items t 0#usize (by simpa using inv)
  refine ⟨dst,?_,final⟩
  simp only [IdSet.promote,plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,
    start,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,run]

end Lemma.Link.QueryTable
