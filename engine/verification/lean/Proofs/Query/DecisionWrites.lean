module
public import Proofs.Query.RustIdSet
public import Proofs.ExecutionMerge

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable TableSpec eval.query.table

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}

/-- A duplicate succeeds with an unchanged host even if the host would
refuse its very first allocation. No spare capacity is required. -/
theorem decision_hit {s : IdSet} {xs : List Nat} (rep : IdSetRep s xs)
    {id : Usize} (present : id.val ∈ xs) (host : storage.Storage M) (state : M) :
    IdSet.try_insert (table.IndexBuffer.Blanket host) s id state = ok (.Ok false,s,state) := by
  obtain ⟨r,call,eq⟩ := spec_imp_exists (idSet_contains_spec rep id)
  simp only [present,decide_true] at eq
  subst r
  unfold IdSet.contains table.KeyTable.get at call
  simp only [Std.bind_assoc] at call
  obtain ⟨pos,find,rest⟩ := (bind_eq_ok ..).mp call
  cases pos
  · simp [core.option.Option.is_some] at rest
  · simp [IdSet.try_insert,table.IndexBuffer.Blanket.remember,table.KeyTable.try_insert,
      find,core.option.Option.is_some,uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem MergeHost.empty_decision (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior) :
    ∃ next, let events := prior ++ typeStart word.val
      (∃ dst, IdSet.try_new (table.IndexBuffer.Blanket host) state =
        ok (.Ok dst,next) ∧ live next events ∧ Passed m events ∧ IdSet.new = ok dst) ∨
      ∃ reason, IdSet.try_new (table.IndexBuffer.Blanket host) state =
        ok (.Err reason,next) ∧ GrowthStop m events reason := by
  obtain ⟨t,start,_⟩ := spec_imp_exists TableSpec.new_spec
  obtain ⟨mid,⟨call,active,pass⟩ | ⟨reason,call,bytes,denied⟩⟩ :=
    checked_new_index b.slots here paid width start
  · exact ⟨mid,.inl ⟨{ items := alloc.vec.Vec.new Usize, index := t },
      by simp [IdSet.try_new,table.IndexBuffer.Blanket.index,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],active,pass,by rw [new_ids,start,bind_ok]⟩⟩
  · refine ⟨mid,.inr ⟨reason,?_,?_⟩⟩
    · simp [IdSet.try_new,table.IndexBuffer.Blanket.index,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

/-- On refusal the caller abandons the unfinished set. The host still
sees every growth up to and including the refused buffer. -/
theorem MergeHost.decision_insert (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {s : IdSet} {xs : List Nat} (rep : IdSetRep s xs)
    (few : xs.length < bound) (room : xs.length + 2 ≤ Usize.max) (id : Usize) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (∃ added dst, IdSet.try_insert (table.IndexBuffer.Blanket host) s id state =
        ok (.Ok added,dst,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        IdSet.insert s id = ok (added,dst)) ∨
      ∃ reason dst, IdSet.try_insert (table.IndexBuffer.Blanket host) s id state =
        ok (.Err reason,dst,next) ∧ GrowthStop m (prior ++ writes) reason := by
  have n := idSetRep_length rep
  have k := idSetRep_entries rep
  obtain ⟨⟨added,t⟩,ins,_⟩ := spec_imp_exists (TableSpec.insert_spec s.index (id,0#usize,0#usize)
    (alloc.vec.Vec.len s.items) rep.2.2.1 (fun _ => by omega))
  obtain ⟨writes,charge,mid,⟨call,active,pass⟩ | ⟨reason,call,stop⟩⟩ :=
    b.mark width here paid (k.trans_lt few) ins
  case inr =>
    refine ⟨_,charge,mid,.inr ⟨reason,s,?_,stop⟩⟩
    simp [IdSet.try_insert,table.IndexBuffer.Blanket.remember,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [IdSet.try_insert,table.IndexBuffer.Blanket.remember,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,insert_id,ins]
  cases added
  · exact ⟨_,charge,mid,.inl ⟨false,{s with index := t},by simp,active,pass,by simp⟩⟩
  obtain ⟨g,next,⟨dst,store,push,ready,passed⟩ | ⟨reason,store,stop⟩⟩ :=
    SlotsAt.write b.ids width active pass (v := s.items) id (by omega)
  · refine ⟨_,.append charge (.push (g := g) b.wordSize (show s.items.val.length < bound by omega)),
      next,.inl ⟨true,{items := dst,index := t},?_,?_,?_,?_⟩⟩
    · simp [store,uncurry]
    · rwa [← List.append_assoc]
    · rwa [← List.append_assoc]
    · simp [push]
  · refine ⟨_,.append charge (.push (g := g) b.wordSize (show s.items.val.length < bound by omega)),
      next,.inr ⟨reason,{s with index := t},?_,?_⟩⟩
    · simp [store,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rwa [← List.append_assoc]

end Lemma.Ir.Execution
