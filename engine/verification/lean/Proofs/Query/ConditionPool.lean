module
public import Proofs.Query.ConditionColumn
public import Proofs.Query.ConditionAdd
public import Proofs.Query.WayPlaceWrites
public import Proofs.Memo.Denial

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions QueryRequired QueryTable PlanRoom

variable {h : heap.Heap} {es : List Entry} {c : Ctx} {region : Region c} {answers : Answers} {π : Place}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word slot : Usize} {bound : Nat}
  {keys : query.table.IdSet} {xs : List Nat} {target i : Usize}

/-- Universal rows require the empty key. All other reported keys have
    a path identifier in the shared candidate vector. -/
structure Pool {c : Ctx} (region : Region c) (h : heap.Heap) (es : List Entry) (v : Indices) : Prop where
  unique : (v.val.map (·.val)).Nodup
  paths : ∀ i ∈ v.val, ∃ k, PathRep h i.val k
  length : v.val.length ≤ h.cells.val.length
  cover : ∀ y, HasEntry es y → ∀ k, region.seed y k →
    region.seed y [] ∨ ∃ i ∈ v.val, PathRep h i.val k

def PoolResult (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    {c : Ctx} (region : Region c) (h : heap.Heap) (es : List Entry)
    (r : core.result.Result Indices storage.Stop × M) (goal : Indices → Prop := Pool region h es) : Prop :=
  ∃ writes, Addressable m.bits writes ∧
    ((live r.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
      ∃ v, r.1 = .Ok v ∧ goal v) ∨
      (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused))

theorem PoolResult.prepend_with {goal : Indices → Prop} {writes : List Event}
    {call : Result (core.result.Result Indices storage.Stop × M)}
    (fit : Addressable m.bits writes)
    (tail : call ⦃ r => PoolResult m live (prior ++ writes) region h es r goal ⦄) :
    call ⦃ r => PoolResult m live prior region h es r goal ⦄ := by
  refine spec_mono tail ?_
  rintro r ⟨more,space,answer⟩
  rw [List.append_assoc] at answer
  exact ⟨_,fit.append space,answer⟩

theorem PoolResult.prepend {writes : List Event}
    {call : Result (core.result.Result Indices storage.Stop × M)}
    (fit : Addressable m.bits writes)
    (tail : call ⦃ r => PoolResult m live (prior ++ writes) region h es r ⦄) :
    call ⦃ r => PoolResult m live prior region h es r ⦄ :=
  PoolResult.prepend_with fit tail

theorem PoolResult.forget {extra : Indices → Prop} {r : core.result.Result Indices storage.Stop × M}
    (result : PoolResult m live prior region h es r (fun v => extra v ∧ Pool region h es v)) :
    PoolResult m live prior region h es r := by
  obtain ⟨writes,fit,answer⟩ := result
  exact ⟨writes,fit,answer.imp_left fun ⟨here,pass,v,eq,_,pool⟩ => ⟨here,pass,v,eq,pool⟩⟩

def CoversRow {c : Ctx} (region : Region c) (h : heap.Heap) (xs : List Nat) (y : Place) : Prop :=
  ∀ k, region.seed y k → region.seed y [] ∨ ∃ i ∈ xs, PathRep h i k

theorem pool_extend_order (rep : Columns region h es answers)
    (pick : (es.map Entry.place)[i.val]? = some π)
    (ids : IdSetRep keys xs) (paths : ∀ n ∈ xs, ∃ k, PathRep h n k)
    (cost : Budget host m live word slot bound)
    (space : h.cells.val.length + h.cells.val.length ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next dst,
      (answers.extend (table.IndexBuffer.Blanket host) i keys state = ok (.Ok (),dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        answers.extend directIds i keys () = ok (.Ok (),dst,()) ∧
        ∃ ys, IdSetRep dst ys ∧ (∀ n ∈ ys, ∃ k, PathRep h n k) ∧ xs ⊆ ys ∧ CoversRow region h ys π) ∨
      (answers.extend (table.IndexBuffer.Blanket host) i keys state = ok (.Err .Refused,dst,next) ∧
        GrowthStop m (prior ++ writes) .Refused) := by
  obtain ⟨j,row,idx,atRow,meaning⟩ := rep.row _ _ pick
  simp only [Answers.extend,vec_index_ok idx,vec_index_ok atRow,bind_ok]
  cases row with
  | All =>
    change {k | region.seed π k} = Set.univ at meaning
    refine ⟨[],by simp [Addressable],state,keys,.inl ⟨rfl,by simpa using active,
      by simpa using paid,rfl,xs,ids,paths,List.Subset.refl _,?_⟩⟩
    intro k hit
    left
    change [] ∈ {k | region.seed π k}
    rw [meaning]
    trivial
  | Keys row =>
    obtain ⟨ys,other,valid,lookup⟩ := meaning
    have size := Nat.add_le_add (ids_length_le ids.2.1 paths) (ids_length_le other.2.1 valid)
    obtain ⟨writes,bill,next,answer⟩ := cost.merge.way_set cost.width active paid ids other
      (size.trans space) cost.room
    have fit := bill.layout cost.layout cost.items
    rcases answer with ⟨changed,dst,call,here,pass,direct,union⟩ | ⟨reason,dst,call,stop⟩
    · refine ⟨writes,fit,next,dst,.inl ⟨?_,here,pass,?_,_,union,?_,?_,?_⟩⟩
      · simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      · simp only [direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      · intro n hn
        exact (mem_idUnion.mp hn).elim (paths n) (valid n)
      · exact fun _ hn => mem_idUnion.mpr (.inl hn)
      · intro k hit
        obtain ⟨n,mem,path⟩ := (lookup k).mp hit
        exact .inr ⟨n,mem_idUnion.mpr (.inr mem),path⟩
    · obtain rfl := (stop.denied paid fit).1
      refine ⟨writes,fit,next,dst,.inr ⟨?_,stop⟩⟩
      simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]

theorem pool_extend (rep : Columns region h es answers)
    (pick : (es.map Entry.place)[i.val]? = some π)
    (ids : IdSetRep keys xs) (paths : ∀ n ∈ xs, ∃ k, PathRep h n k)
    (cost : Budget host m live word slot bound)
    (space : h.cells.val.length + h.cells.val.length ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next dst,
      (answers.extend (table.IndexBuffer.Blanket host) i keys state = ok (.Ok (),dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        ∃ ys, IdSetRep dst ys ∧ (∀ n ∈ ys, ∃ k, PathRep h n k) ∧ xs ⊆ ys ∧ CoversRow region h ys π) ∨
      (answers.extend (table.IndexBuffer.Blanket host) i keys state = ok (.Err .Refused,dst,next) ∧
        GrowthStop m (prior ++ writes) .Refused) := by
  obtain ⟨writes,fit,next,dst,answer⟩ := pool_extend_order rep pick ids paths cost space active paid
  exact ⟨writes,fit,next,dst,answer.imp_left fun ⟨run,here,pass,_,post⟩ => ⟨run,here,pass,post⟩⟩

/-- The target was inserted before the scan. Each iteration covers the
    next memo position, skipping just that one already covered row. -/
theorem candidates_loop_order {state : M} {prior : List Event} {i : Usize}
    {keys : query.table.IdSet} {xs : List Nat} (rep : Columns region h es answers)
    (ids : IdSetRep keys xs) (paths : ∀ n ∈ xs, ∃ k, PathRep h n k)
    (seen : ∀ j y, (es.map Entry.place)[j]? = some y →
      j < i.val ∨ j = target.val → CoversRow region h xs y)
    (cost : Budget host m live word slot bound)
    (space : h.cells.val.length + h.cells.val.length ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    Answers.candidates_loop (table.IndexBuffer.Blanket host) answers target state keys i
      ⦃ r => PoolResult m live prior region h es r (fun v =>
        Answers.candidates_loop directIds answers target () keys i = ok (.Ok v,()) ∧
          Pool region h es v) ⦄ := by
  have count : answers.rows.len.val = (es.map Entry.place).length := by
    rw [List.length_map]
    exact rep.length
  unfold Answers.candidates_loop
  rw [loop.eq_1,loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < answers.rows.len
  case neg =>
    simp only [Answers.candidates_loop.body,lt,↓reduceIte,bind_ok,spec_ok]
    refine ⟨[],by simp [Addressable],.inl ⟨by simpa using active,by simpa using paid,
      keys.items,rfl,rfl,?_,?_,?_,?_⟩⟩
    · rw [ids.1]
      exact ids.2.1
    · intro n mem
      exact paths _ (ids.1 ▸ List.mem_map_of_mem (f := fun a : Usize => a.val) mem)
    · rw [idSetRep_length ids]
      exact ids_length_le ids.2.1 paths
    · intro y entry k hit
      obtain ⟨e,mem,pos⟩ := entry
      have inside : y ∈ es.map Entry.place := List.mem_map.mpr ⟨_,mem,pos⟩
      obtain ⟨j,pick⟩ := List.mem_iff_getElem?.mp inside
      have valid := (List.getElem?_eq_some_iff.mp pick).1
      rcases seen j y pick (.inl (by scalar_tac)) k hit with all | ⟨n,hn,path⟩
      · exact .inl all
      · rw [← ids.1] at hn
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
        exact .inr ⟨a,ha,path⟩
  have inside : i.val < (es.map Entry.place).length := by scalar_tac
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  simp only [Answers.candidates_loop.body,lt,↓reduceIte]
  by_cases same : i = target
  · have skip : (i != target) = false := by simp [same]
    simp only [skip,Bool.false_eq_true,↓reduceIte,add,bind_ok]
    exact candidates_loop_order (i := j) rep ids paths (fun n y pick previous =>
      seen n y pick (by have eq : i.val = target.val := by rw [same]
                        omega)) cost space active paid
  obtain ⟨writes,fit,next,dst,answer⟩ := pool_extend_order rep (List.getElem?_eq_getElem inside)
    ids paths cost space active paid
  simp only [bne_iff_ne.mpr same,↓reduceIte]
  rcases answer with ⟨call,here,pass,direct,ys,valid,allPaths,kept,covered⟩ | ⟨call,denied⟩
  · simp only [call,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,add]
    refine PoolResult.prepend_with fit (candidates_loop_order (i := j) rep valid allPaths ?_
      cost space here pass)
    intro n y pick previous
    by_cases newRow : n = i.val
    · subst n
      rw [List.getElem?_eq_getElem inside] at pick
      cases pick
      exact covered
    · intro k hit
      rcases seen n y pick (by omega) k hit with all | ⟨id,mem,path⟩
      · exact .inl all
      · exact .inr ⟨id,kept mem,path⟩
  · simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact ⟨_,fit,.inr ⟨rfl,denied⟩⟩
termination_by (es.map Entry.place).length - i.val
decreasing_by all_goals omega

theorem candidates_loop {state : M} {prior : List Event} {i : Usize}
    {keys : query.table.IdSet} {xs : List Nat} (rep : Columns region h es answers)
    (ids : IdSetRep keys xs) (paths : ∀ n ∈ xs, ∃ k, PathRep h n k)
    (seen : ∀ j y, (es.map Entry.place)[j]? = some y →
      j < i.val ∨ j = target.val → CoversRow region h xs y)
    (cost : Budget host m live word slot bound)
    (space : h.cells.val.length + h.cells.val.length ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    Answers.candidates_loop (table.IndexBuffer.Blanket host) answers target state keys i
      ⦃ r => PoolResult m live prior region h es r ⦄ := by
  exact spec_mono (candidates_loop_order rep ids paths seen cost space active paid)
    (fun _ result => result.forget)

/-- Start with the target's candidates, then merge every other row.
    The two distinct identifier sets fit together before each union. -/
theorem candidates_order (rep : Columns region h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (cost : Budget host m live word slot bound)
    (space : h.cells.val.length + h.cells.val.length ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    answers.candidates (table.IndexBuffer.Blanket host) target state
      ⦃ r => PoolResult m live prior region h es r (fun v =>
        answers.candidates directIds target () = ok (.Ok v,()) ∧ Pool region h es v) ⦄ := by
  obtain ⟨mid,fresh⟩ := cost.merge.empty_decision cost.width active paid
  have fit := (MergeWrites.start (bound := bound) cost.merge.wordSize).layout cost.layout cost.items
  unfold Answers.candidates
  rcases fresh with ⟨keys,call,here,pass,direct⟩ | ⟨reason,call,denied⟩
  · simp only [call,direct_new_ids,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine PoolResult.prepend_with fit ?_
    have empty : IdSetRep keys [] := by
      obtain ⟨dst,run,ok⟩ := spec_imp_exists idSet_new_spec
      rw [direct] at run
      cases ok_injective run
      exact ok
    obtain ⟨writes,room,next,dst,answer⟩ := pool_extend_order rep atTarget empty
      (by simp) cost space here pass
    rcases answer with ⟨add,alive,grants,ordinary,xs,ids,paths,kept,covered⟩ | ⟨add,denied⟩
    · simp only [add,ordinary,uncurry,bind_ok]
      refine PoolResult.prepend_with room (candidates_loop_order rep ids paths ?_ cost space alive grants)
      intro j y pick side
      have eq : j = target.val := by simpa using side
      subst j
      cases Option.some.inj (pick.symm.trans atTarget)
      exact covered
    · simp only [add,uncurry,bind_ok,
        WorldId.from_err,spec_ok]
      exact ⟨_,room,.inr ⟨rfl,denied⟩⟩
  · obtain rfl := (denied.denied paid fit).1
    simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact ⟨_,fit,.inr ⟨rfl,denied⟩⟩

theorem candidates (rep : Columns region h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (cost : Budget host m live word slot bound)
    (space : h.cells.val.length + h.cells.val.length ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    answers.candidates (table.IndexBuffer.Blanket host) target state
      ⦃ r => PoolResult m live prior region h es r ⦄ := by
  exact spec_mono (candidates_order rep atTarget cost space active paid)
    (fun _ result => result.forget)

end Lemma.Ir.Execution.Conditions
