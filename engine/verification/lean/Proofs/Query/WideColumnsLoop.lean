module
public import Proofs.Query.WideColumns
public import Proofs.Query.ConditionDirectGuards

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions query.machine plan.occurrences.Direct.Insts

variable {c : Ctx} {es : List Entry} {ctx : context.Ctx} {memo : outcome.Memo}
  {W : query.world.World} {h : heap.Heap} {ms : Requireds} {ps : List Place}
  {root : outcome.Place} {π : Place}
  {sets : alloc.vec.Vec KeySet}

theorem WideRows.widening_loop {i : Usize} {v : Indices} {bits : alloc.vec.Vec Bool}
    (rows : WideRows c ctx.program.exprs.nodes.val W h ms ps)
    (input : QueryInputs ctx h c memo es root π)
    (stored : sets.val = ms.sets.val ++ [.All])
    (prefixRows : WidePrefix rows.region ps ms.sets.val.length es i.val v)
    (flags : bits.val = (es.take i.val).map fun e => wideBit rows.region e.place)
    (limit : i.val ≤ es.length) :
    ∃ dst marks, Answers.widening_loop W.table ms.finished.slice memo.entries sets
      ms.sets.len v bits i = ok (dst,marks) ∧ WideColumns rows.region es ⟨sets,dst⟩ marks := by
  have count : memo.entries.val.length = es.length := input.memo.1.length_eq
  have entries := memo.entries.property
  unfold Answers.widening_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < memo.entries.len
  case neg =>
    have done : i.val = es.length := by scalar_tac
    rw [done] at flags prefixRows
    refine ⟨v,bits,by simp only [Answers.widening_loop.body,lt,↓reduceIte,bind_ok],?_⟩
    exact rows.finish stored prefixRows (by simpa [Function.comp_def] using flags)
  have inside : i.val < es.length := by scalar_tac
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  have get := List.getElem?_eq_getElem inside
  obtain ⟨row,raw,rep⟩ := (Lemma.Machine.memoRep_get input.memo).2 i.val _ get
  obtain ⟨id,call,slot⟩ := spec_imp_exists (rows.slot rep.1)
  obtain ⟨ks,read,bit⟩ := rows.bit stored slot
  obtain ⟨u,push,eq⟩ := gv_push_ok v id (by rw [prefixRows.length]; omega)
  have len : bits.val.length = i.val := by simp [flags,Nat.min_eq_left limit]
  obtain ⟨t,record,vals⟩ := gv_push_ok bits (wideBit rows.region es[i.val].place) (by omega)
  have next := prefixRows.push (by simp [get]) slot eq
  rw [← succ] at next
  have more : t.val = (es.take j.val).map fun e => wideBit rows.region e.place := by
    rw [vals,flags,succ,List.take_succ_eq_append_getElem inside,List.map_append]
    rfl
  obtain ⟨dst,marks,rest,full⟩ := rows.widening_loop (i := j) input stored next more (by omega)
  refine ⟨dst,marks,?_,full⟩
  simp only [Answers.widening_loop.body,lt,↓reduceIte,vec_index_ok raw,call,bind_ok,
    push,vec_index_ok read,bit,record,add]
  exact rest
termination_by es.length - i.val
decreasing_by omega

abbrev directWidening (W : query.world.World) (ms : Requireds) (memo : outcome.Memo) :=
  Answers.widening (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
    (Lemma_irPlanTypingSlot _) W.table ms.finished.slice memo ms.sets ()

theorem WideRows.direct_widening (rows : WideRows c ctx.program.exprs.nodes.val W h ms ps)
    (input : QueryInputs ctx h c memo es root π) :
    ∃ a bits, directWidening W ms memo = ok (.Ok (a,bits),()) ∧ WideColumns rows.region es a bits := by
  obtain ⟨dst,push,eq⟩ := gv_push_ok ms.sets .All rows.small.1
  obtain ⟨v,b,call,full⟩ := rows.widening_loop (i := 0#usize) (v := alloc.vec.Vec.new Usize)
    (bits := alloc.vec.Vec.new Bool) input eq ⟨rfl,by simp⟩ rfl (by simp)
  refine ⟨_,_,?_,full⟩
  simp only [directWidening,Answers.widening,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,Lemma_irPlanPremisesTableBuffer.fresh,call]

end Lemma.Ir.Execution.Conditions
