module
public import Proofs.Query.RecordWrites
public import Proofs.Query.RustPlaceTable
public import Proofs.Query.RustSearchGather

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable TableSpec eval.query.table

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}

open eval.query.astep QuerySearch

/-- Each constructor asks for its own initial index, even for an empty table. -/
theorem MergeHost.empty_places (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) :
    MergeRun m live bound (PlaceTable.try_new (table.IndexBuffer.Blanket host))
      (PlaceTable.try_new directIds) := by
  intro state prior here paid
  obtain ⟨t,start,_⟩ := spec_imp_exists TableSpec.new_spec
  obtain ⟨mid,⟨call,active,pass⟩ | ⟨reason,call,bytes,denied⟩⟩ :=
    checked_new_index b.slots here paid width start
  · exact ⟨_,.start b.wordSize,mid,.inl ⟨⟨alloc.vec.Vec.new outcome.Place,alloc.vec.Vec.new Record,t⟩,
      by simp [PlaceTable.try_new,table.IndexBuffer.Blanket.index,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],active,pass,by
        simp [PlaceTable.try_new,plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,
          start,uncurry,core.result.Result.Insts.CoreOpsTry.branch]⟩⟩
  · refine ⟨_,.start b.wordSize,mid,.inr ⟨reason,?_,?_⟩⟩
    · simp [PlaceTable.try_new,table.IndexBuffer.Blanket.index,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

theorem MergeHost.empty_reads (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (followed : paths.Followed) :
    MergeRun m live bound (ReadReps.try_with_followed (table.IndexBuffer.Blanket host) followed)
      (ReadReps.try_with_followed directIds followed) := by
  intro state prior here paid
  obtain ⟨t,start,_⟩ := spec_imp_exists TableSpec.new_spec
  obtain ⟨mid,⟨call,active,pass⟩ | ⟨reason,call,bytes,denied⟩⟩ :=
    checked_new_index b.slots here paid width start
  · exact ⟨_,.start b.wordSize,mid,.inl ⟨⟨alloc.vec.Vec.new outcome.Place,alloc.vec.Vec.new Rep,t,followed⟩,
      by simp [ReadReps.try_with_followed,table.IndexBuffer.Blanket.index,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],active,pass,by
        simp [ReadReps.try_with_followed,plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,
          start,uncurry,core.result.Result.Insts.CoreOpsTry.branch]⟩⟩
  · refine ⟨_,.start b.wordSize,mid,.inr ⟨reason,?_,?_⟩⟩
    · simp [ReadReps.try_with_followed,table.IndexBuffer.Blanket.index,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

variable {nodes : List ir.program.Node} {h : heap.Heap} {ps : List Place}
    {p : outcome.Place} {π : Place} {place stride : Usize}

/-- A fresh operand extends the index and its two parallel vectors in order.
    The index and either vector can have retained capacity. -/
theorem MergeHost.give_read (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place) (reps : SlotsAt Rep host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) {rr : ReadReps} {R : Place → ARec}
    (seen : ReadRepsRep nodes h rr ps R) (hp : PlaceRep nodes h p π) (fresh : π ∉ ps)
    (rep : Rep) (few : ps.length < bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    (payload : bound * stride.val < 2 ^ (m.bits - 1)) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ dst, ReadReps.try_give (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) (plan.typing.Slot.Blanket Rep host)
        rr p rep state = ok (.Ok (),dst,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes) ∧ rr.give p rep = ok dst) ∨
      ∃ reason discarded, ReadReps.try_give (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) (plan.typing.Slot.Blanket Rep host)
        rr p rep state = ok (.Err reason,discarded,next) ∧ GrowthStop m (prior ++ writes) reason := by
  have lp : rr.places.val.length = ps.length := seen.1.1.length_eq
  have lr : rr.reps.val.length = ps.length := seen.2.length_eq
  obtain ⟨⟨added,t⟩,ins,_,new⟩ := spec_imp_exists (seen_insert_spec hn hw seen.1 hp
    (alloc.vec.Vec.len rr.places) (by simp) (by omega))
  obtain ⟨rfl,_⟩ := new fresh
  obtain ⟨writes,charge,mid,⟨call,active,pass⟩ | ⟨reason,call,stop⟩⟩ :=
    b.mark width here paid ((seenRep_entries seen.1).trans_lt few) ins
  case inr =>
    refine ⟨_,charge.layout cells start,mid,.inr ⟨reason,rr,?_,stop⟩⟩
    simp [ReadReps.try_give,table.IndexBuffer.Blanket.remember,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [ReadReps.try_give,table.IndexBuffer.Blanket.remember,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,reads_give,ins,massert,↓reduceIte]
  have fits : (rr.places.val.length + 1) * place.val < 2 ^ (m.bits - 1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bytes
  obtain ⟨growth,next,⟨dst,store,push,ready,passed⟩ | ⟨reason,store,stop⟩⟩ :=
    slots.write width active pass (v := rr.places) p (by omega)
  case inr =>
    refine ⟨_,(charge.layout cells start).append (growth.push_layout fits),
      next,.inr ⟨reason,{rr with index := t},?_,?_⟩⟩
    · simp [store,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rwa [← List.append_assoc]
  have first := (charge.layout cells start).append (growth.push_layout fits)
  have size : (rr.reps.val.length + 1) * stride.val < 2 ^ (m.bits - 1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) payload
  obtain ⟨last,out,⟨values,write,append,done,okays⟩ | ⟨reason,write,stop⟩⟩ :=
    reps.write width ready passed (v := rr.reps) rep (by omega)
  · refine ⟨_,first.append (last.push_layout size),out,
      .inl ⟨{rr with places := dst,reps := values,index := t},?_,?_,?_,?_⟩⟩
    · simp [store,write,uncurry]
    · simpa only [List.append_assoc] using done
    · simpa only [List.append_assoc] using okays
    · simp [push,append]
  · refine ⟨_,first.append (last.push_layout size),out,
      .inr ⟨reason,{rr with places := dst,index := t},?_,?_⟩⟩
    · simp [store,write,uncurry]
    · simpa only [List.append_assoc] using stop

/-- Interning an existing place has an empty allocation history. A new
    place gets an independent empty record before its slot is filled. -/
theorem MergeHost.place_add (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place) (records : SlotsAt Record host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) {t : PlaceTable}
    (seen : PlaceTableRep nodes h t ps) (hp : PlaceRep nodes h p π)
    (few : ps.length < bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    (payload : bound * stride.val < 2 ^ (m.bits - 1)) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ id dst, PlaceTable.try_add (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) (plan.typing.Slot.Blanket Record host)
        t p state = ok (.Ok id,dst,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes) ∧ t.add p = ok (id,dst)) ∨
      ∃ reason discarded, PlaceTable.try_add (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) (plan.typing.Slot.Blanket Record host)
        t p state = ok (.Err reason,discarded,next) ∧ GrowthStop m (prior ++ writes) reason := by
  have lp := seen.1.length_eq
  have count := placeTable_entries seen
  have lr := seen.2.2.1
  obtain ⟨o,lookup,-⟩ := spec_imp_exists (placeTable_id_of_spec hn hw seen hp)
  simp only [PlaceTable.try_add,places_add,lookup,bind_ok]
  cases o
  case some id => exact ⟨[],by simp [Addressable],state,
    .inl ⟨id,t,rfl,by simpa using here,by simpa using paid,rfl⟩⟩
  obtain ⟨⟨added,kt⟩,ins,_⟩ := spec_imp_exists (insert_spec t.index
    (p.frame,p.expr,0#usize) (alloc.vec.Vec.len t.places) seen.2.2.2.1 (fun _ => by omega))
  obtain ⟨writes,charge,mid,⟨call,active,pass⟩ | ⟨reason,call,stop⟩⟩ :=
    b.mark width here paid (count.trans_lt few) ins
  case inr =>
    refine ⟨_,charge.layout cells start,mid,.inr ⟨reason,t,?_,stop⟩⟩
    simp [table.IndexBuffer.Blanket.remember,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [table.IndexBuffer.Blanket.remember,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,ins]
  have fits : (t.places.val.length + 1) * place.val < 2 ^ (m.bits - 1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bytes
  obtain ⟨growth,next,⟨dst,store,push,ready,passed⟩ | ⟨reason,store,stop⟩⟩ :=
    slots.write width active pass (v := t.places) p (by omega)
  case inr =>
    refine ⟨_,(charge.layout cells start).append (growth.push_layout fits),
      next,.inr ⟨reason,{t with index := kt},?_,?_⟩⟩
    · simp [store,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rwa [← List.append_assoc]
  have first := (charge.layout cells start).append (growth.push_layout fits)
  obtain ⟨extra,init,now,⟨r,create,funded,accepted,direct⟩ | ⟨reason,create,stop⟩⟩ :=
    b.empty_record_run (bound := bound) width ready passed
  case inr =>
    refine ⟨_,first.append (init.layout cells start),now,
      .inr ⟨reason,{t with places := dst,index := kt},?_,?_⟩⟩
    · simp [store,create,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · simpa only [List.append_assoc] using stop
  have ordinary : Record.empty = ok r := by
    simp only [Record.empty,direct,uncurry,bind_ok,plan.types.copied]
  have pref := first.append (init.layout cells start)
  have size : (t.records.val.length + 1) * stride.val < 2 ^ (m.bits - 1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) payload
  obtain ⟨last,out,⟨values,write,append,done,okays⟩ | ⟨reason,write,stop⟩⟩ :=
    records.write width funded accepted (v := t.records) r (by omega)
  · refine ⟨_,pref.append (last.push_layout size),out,
      .inl ⟨alloc.vec.Vec.len t.places,⟨dst,values,kt⟩,?_,?_,?_,?_⟩⟩
    · simp [store,create,write,uncurry]
    · simpa only [List.append_assoc] using done
    · simpa only [List.append_assoc] using okays
    · simp [push,ordinary,append]
  · refine ⟨_,pref.append (last.push_layout size),out,
      .inr ⟨reason,{t with places := dst,index := kt},?_,?_⟩⟩
    · simp [store,create,write,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · simpa only [List.append_assoc] using stop

end Lemma.Ir.Execution
