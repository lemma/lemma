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
  by_cases small : s.items.len ≤ 8#usize
  · simp [IdSet.try_insert,DIRECT_IDS,small,call]
  unfold IdSet.contains at call
  simp only [DIRECT_IDS,small,↓reduceIte] at call
  unfold table.KeyTable.get at call
  simp only [Std.bind_assoc] at call
  obtain ⟨pos,find,rest⟩ := (bind_eq_ok ..).mp call
  cases pos
  · simp [core.option.Option.is_some] at rest
  · simp [IdSet.try_insert,DIRECT_IDS,small,table.IndexBuffer.Blanket.remember,table.KeyTable.try_insert,
      find,core.option.Option.is_some,uncurry,core.result.Result.Insts.CoreOpsTry.branch]

/-- A copy can reserve its entire ordered buffer at once. The empty set
has no writes, and promotion pays for the separate key table later. -/
theorem MergeHost.sized_decision (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (n : Usize) :
    ∃ next, let events := prior ++ freshEvents n.val word.val
      (∃ dst, IdSet.try_sized (table.IndexBuffer.Blanket host) n state =
        ok (.Ok dst,next) ∧ live next events ∧ Passed m events ∧ IdSet.new = ok dst) ∨
      ∃ reason, IdSet.try_sized (table.IndexBuffer.Blanket host) n state =
        ok (.Err reason,next) ∧ GrowthStop m events reason := by
  obtain ⟨⟨decision,next,row⟩,call,rfl,post⟩ := spec_imp_exists
    (fresh_reserve_checked b.slots n here paid width)
  refine ⟨next,?_⟩
  simp only [IdSet.try_sized,plan.premises.TableBuffer.Blanket.fresh,call,bind_ok,uncurry]
  cases decision with
  | Ok =>
    refine .inl ⟨_,?_,post.1,post.2.1,new_ids⟩
    simp [blankIds,core.result.Result.Insts.CoreOpsTry.branch]
  | Err reason =>
    obtain ⟨kind,fail⟩ := post
    have denied := fail []
    rw [List.append_nil] at denied
    exact .inr ⟨reason,by simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from],growthStop_of kind denied⟩

theorem MergeHost.empty_decision (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior) :
    ∃ next, let events := prior ++ []
      (∃ dst, IdSet.try_new (table.IndexBuffer.Blanket host) state =
        ok (.Ok dst,next) ∧ live next events ∧ Passed m events ∧ IdSet.new = ok dst) ∨
      ∃ reason, IdSet.try_new (table.IndexBuffer.Blanket host) state =
        ok (.Err reason,next) ∧ GrowthStop m events reason := by
  simpa only [IdSet.try_new, freshEvents, show (0#usize).val = 0 by rfl, ↓reduceIte] using
    b.sized_decision width here paid 0#usize

theorem MergeHost.promote_rows_checked {state : M} {prior : List Event} (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (items : Slice Usize) (few : items.val.length < bound)
    (t : table.KeyTable) (i : Usize)
    (inv : IdIndex t ((items.val.take i.val).map (·.val))) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (∃ dst, IdSet.promote_loop (table.IndexBuffer.Blanket host) items state t i =
        ok (.Ok dst,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        IdSet.promote_loop directIds items () t i = ok (.Ok dst,())) ∨
      ∃ reason, IdSet.promote_loop (table.IndexBuffer.Blanket host) items state t i =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold IdSet.promote_loop
  rw [loop.eq_1]
  simp only [IdSet.promote_loop.body]
  by_cases more : i < items.len
  case neg =>
    refine ⟨[],.empty,state,.inl ⟨t,by simp [more],by simpa using here,by simpa using paid,?_⟩⟩
    rw [loop.eq_1]
    simp [more]
  have lt : i.val < items.val.length := by scalar_tac
  obtain ⟨added,t',ins,ix⟩ := index_next lt inv
  have limit := index_entries inv
  simp only [List.length_map,List.length_take] at limit
  obtain ⟨xs,charge,mid,⟨call,active,pass⟩ | ⟨reason,call,stop⟩⟩ :=
    b.mark (bound := bound) width here paid (by omega) ins
  case inr =>
    refine ⟨_,charge,mid,.inr ⟨reason,?_,stop⟩⟩
    simp [more,slice_index_ok (List.getElem?_eq_getElem lt),
      table.IndexBuffer.Blanket.remember,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have hj : j.val = i.val + 1 := by simpa using eq
  rw [← hj] at ix
  obtain ⟨ys,bill,last,run⟩ := b.promote_rows_checked width active pass items few t' j ix
  refine ⟨_,.append charge bill,last,?_⟩
  rw [← List.append_assoc]
  simp only [more,ite_true,slice_index_ok (List.getElem?_eq_getElem lt),inc,bind_ok,uncurry,
    table.IndexBuffer.Blanket.remember,call,core.result.Result.Insts.CoreOpsTry.branch]
  rcases run with ⟨dst,checked,alive,passed,ordinary⟩ | failed
  · refine .inl ⟨dst,checked,alive,passed,?_⟩
    rw [loop.eq_1]
    simp only [more,ite_true,slice_index_ok (List.getElem?_eq_getElem lt),
      plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,ins,inc,uncurry,
      bind_ok]
    exact ordinary
  · exact .inr failed
termination_by items.val.length - i.val
decreasing_by omega

theorem MergeHost.promote_checked (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (items : Slice Usize) (few : items.val.length < bound) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (∃ dst, IdSet.promote (table.IndexBuffer.Blanket host) items state =
        ok (.Ok dst,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        IdSet.promote directIds items () = ok (.Ok dst,())) ∨
      ∃ reason, IdSet.promote (table.IndexBuffer.Blanket host) items state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨t,start,inv⟩ := spec_imp_exists index_start
  obtain ⟨mid,⟨call,active,pass⟩ | ⟨reason,call,bytes,denied⟩⟩ :=
    checked_new_index b.slots here paid width start
  case inr =>
    refine ⟨_,.start b.wordSize,mid,.inr ⟨reason,?_,?_⟩⟩
    · simp [IdSet.promote,table.IndexBuffer.Blanket.index,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  obtain ⟨writes,charge,next,run⟩ :=
    b.promote_rows_checked width active pass items few t 0#usize (by simpa using inv)
  refine ⟨_,.append (.start b.wordSize) charge,next,?_⟩
  rw [← List.append_assoc]
  simp only [IdSet.promote,table.IndexBuffer.Blanket.index,
    plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,
    call,start,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact run


/-- Shared suffix of promotion and ordinary indexed insertion. -/
private def indexedCall (host : storage.Storage M) (s : IdSet) (id : Usize) (state : M) :
    Result (core.result.Result Bool storage.Stop × IdSet × M) := do
  let (r,mid,t) ← table.IndexBuffer.Blanket.remember host state s.index
    (id,0#usize,0#usize) s.items.len
  let flow ← core.result.Result.Insts.CoreOpsTry.branch r
  match flow with
  | .Continue added =>
    if added then
      let (write,next,v) ← plan.typing.Slot.Blanket.store host mid s.items id
      let done ← core.result.Result.Insts.CoreOpsTry.branch write
      match done with
      | .Continue _ => ok (.Ok added,{items := v,index := t},next)
      | .Break e =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Bool (core.convert.FromSame storage.Stop) e
        ok (err,{items := v,index := t},next)
    else ok (.Ok added,{s with index := t},mid)
  | .Break e =>
    let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Bool (core.convert.FromSame storage.Stop) e
    ok (err,{s with index := t},mid)

/-- On refusal the caller abandons the unfinished set. The host still
sees every growth up to and including the refused buffer. -/
private theorem MergeHost.indexed_insert (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {s : IdSet} {xs : List Nat} (ix : IdIndex s.index xs)
    (n : s.items.val.length = xs.length)
    (few : xs.length < bound) (room : xs.length + 2 ≤ Usize.max) (id : Usize) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (∃ added dst, indexedCall host s id state =
        ok (.Ok added,dst,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        putIndexed s.items s.index id = ok (added,dst)) ∨
      ∃ reason dst, indexedCall host s id state =
        ok (.Err reason,dst,next) ∧ GrowthStop m (prior ++ writes) reason := by
  have k := index_entries ix
  obtain ⟨⟨added,t⟩,ins,_⟩ := spec_imp_exists (TableSpec.insert_spec s.index (id,0#usize,0#usize)
    (alloc.vec.Vec.len s.items) ix.1 (fun _ => by omega))
  obtain ⟨writes,charge,mid,⟨call,active,pass⟩ | ⟨reason,call,stop⟩⟩ :=
    b.mark width here paid (k.trans_lt few) ins
  case inr =>
    refine ⟨_,charge,mid,.inr ⟨reason,s,?_,stop⟩⟩
    simp [indexedCall,table.IndexBuffer.Blanket.remember,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [indexedCall,table.IndexBuffer.Blanket.remember,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,putIndexed,ins]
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
  have sm : (s.items.len ≤ 8#usize) ↔ xs.length ≤ 8 := by scalar_tac
  have lt : (s.items.len < 8#usize) ↔ xs.length < 8 := by scalar_tac
  by_cases small : xs.length ≤ 8
  case neg =>
    have ix := rep.2.2
    rw [ite_eq_right small] at ix
    simp only [IdSet.try_insert, DIRECT_IDS, sm, small, ↓reduceIte,insert_id,putId,n]
    exact b.indexed_insert width here paid ix n few room id
  obtain ⟨r,call,eq⟩ := spec_imp_exists (idSet_contains_spec rep id)
  subst r
  simp only [IdSet.try_insert,DIRECT_IDS,sm,lt,small,↓reduceIte,insert_id,putId,n,call,bind_ok]
  by_cases present : id.val ∈ xs
  · exact ⟨[],.empty,state,.inl ⟨false,s,by simp [present],by simpa using here,
      by simpa using paid,by simp [present]⟩⟩
  simp only [present,decide_false,Bool.false_eq_true,↓reduceIte]
  by_cases short : xs.length < 8
  · obtain ⟨g,next,⟨dst,store,push,ready,passed⟩ | ⟨reason,store,stop⟩⟩ :=
      SlotsAt.write b.ids width here paid (v := s.items) id (by omega)
    · refine ⟨_,.push (g := g) b.wordSize (show s.items.val.length < bound by omega),
        next,.inl ⟨true,{s with items := dst},?_,ready,passed,?_⟩⟩
      · simp [short,store,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · simp [short,push]
    · refine ⟨_,.push (g := g) b.wordSize (show s.items.val.length < bound by omega),
        next,.inr ⟨reason,s,?_,stop⟩⟩
      simp [short,store,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  obtain ⟨xs',charge,mid,⟨t,run,active,pass,direct⟩ | ⟨reason,run,stop⟩⟩ :=
    b.promote_checked width here paid s.items.deref (by rw [deref_val,n]; exact few)
  case inr =>
    refine ⟨_,charge,mid,.inr ⟨reason,s,?_,stop⟩⟩
    simp [short,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨t',unique,ix⟩ := promote_spec s.items.deref
  rw [direct] at unique
  simp at unique
  subst t'
  rw [deref_val,rep.1] at ix
  obtain ⟨ys,bill,last,result⟩ := b.indexed_insert (s := {s with index := t})
    width active pass ix n few room id
  refine ⟨_,.append charge bill,last,?_⟩
  rw [← List.append_assoc]
  simp only [short,↓reduceIte,run,direct,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
  exact result

end Lemma.Ir.Execution
