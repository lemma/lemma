module
public import Proofs.Query.ConditionPool
public import Proofs.Query.DecisionSet

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions QueryRequired QueryTable plan.occurrences.Direct.Insts

variable {h : heap.Heap} {es : List Entry} {c : Ctx} {region : Region c} {answers : Answers}
  {π : Place} {keys : query.table.IdSet} {xs : List Nat} {target i : Usize}

theorem direct_pool_extend (rep : Columns region h es answers)
    (pick : (es.map Entry.place)[i.val]? = some π)
    (ids : IdSetRep keys xs) (paths : ∀ n ∈ xs, ∃ k, PathRep h n k) :
    ∃ dst ys, answers.extend Lemma_irEvalTableIndexBuffer i keys () = ok (.Ok (),dst,()) ∧
      IdSetRep dst ys ∧ (∀ n ∈ ys, ∃ k, PathRep h n k) ∧ xs ⊆ ys ∧ CoversRow region h ys π := by
  obtain ⟨j,row,idx,atRow,meaning⟩ := rep.row _ _ pick
  simp only [Answers.extend,vec_index_ok idx,vec_index_ok atRow,bind_ok]
  cases row with
  | All =>
    change {k | region.seed π k} = Set.univ at meaning
    refine ⟨keys,xs,rfl,ids,paths,List.Subset.refl _,?_⟩
    intro k hit
    left
    exact Set.eq_univ_iff_forall.mp meaning []
  | Keys row =>
    obtain ⟨ys,other,valid,lookup⟩ := meaning
    have room : ∀ j (lt : j < ys.length), ys[j] ∉ idUnion xs (ys.take j) →
        (idUnion xs (ys.take j)).length + 1 ≤ Usize.max := by
      intro j lt fresh
      have nd : (idUnion xs (ys.take j)).Nodup := by
        exact List.nodup_append.mpr ⟨ids.2.1,(show (ys.take j).Nodup from other.2.1.take).filter _,
          fun x hx y hy eq => (of_decide_eq_true (List.mem_filter.mp hy).2) (eq ▸ hx)⟩
      apply Nat.le_trans _ h.cells.property
      change (ys[j] :: idUnion xs (ys.take j)).length ≤ _
      apply ids_length_le (List.nodup_cons.mpr ⟨fresh,nd⟩)
      intro n hn
      rcases List.mem_cons.mp hn with rfl | mem
      · exact valid _ (List.getElem_mem lt)
      exact (mem_idUnion.mp mem).elim (paths _) (fun hit => valid _ (List.mem_of_mem_take hit))
    obtain ⟨⟨r,dst,⟨⟩⟩,call,eq,union⟩ := spec_imp_exists (idSet_insert_union_loop
      (self := keys) (xs := xs) (i := 0#usize) (by simpa [idUnion] using ids)
      other room (by simp) false (by simp))
    dsimp only at eq union
    subst r
    refine ⟨dst,_,?_,union,?_,?_,?_⟩
    · simp only [query.table.IdSet.try_insert_all,call,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
    · exact fun n hn => (mem_idUnion.mp hn).elim (paths n) (valid n)
    · exact fun _ hn => mem_idUnion.mpr (.inl hn)
    · intro k hit
      obtain ⟨n,mem,path⟩ := (lookup k).mp hit
      exact .inr ⟨n,mem_idUnion.mpr (.inr mem),path⟩

theorem direct_candidates_loop {i : Usize} {keys : query.table.IdSet} {xs : List Nat}
    (rep : Columns region h es answers)
    (ids : IdSetRep keys xs) (paths : ∀ n ∈ xs, ∃ k, PathRep h n k)
    (seen : ∀ j y, (es.map Entry.place)[j]? = some y →
      j < i.val ∨ j = target.val → CoversRow region h xs y) :
    Answers.candidates_loop Lemma_irEvalTableIndexBuffer answers target () keys i
      ⦃ r => ∃ v, r.1 = .Ok v ∧ Pool region h es v ⦄ := by
  have count : answers.rows.len.val = (es.map Entry.place).length := by
    rw [List.length_map]
    exact rep.length
  unfold Answers.candidates_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < answers.rows.len
  case neg =>
    simp only [Answers.candidates_loop.body,lt,↓reduceIte,bind_ok,spec_ok]
    refine ⟨keys.items,rfl,?_,?_,?_,?_⟩
    · rw [ids.1]
      exact ids.2.1
    · exact fun _ mem => paths _ (ids.1 ▸ List.mem_map_of_mem (f := fun a : Usize => a.val) mem)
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
    have eq : i.val = target.val := by rw [same]
    exact direct_candidates_loop (i := j) rep ids paths (fun n y pick previous =>
      seen n y pick (by omega))
  obtain ⟨dst,ys,call,valid,allPaths,kept,covered⟩ := direct_pool_extend rep
    (List.getElem?_eq_getElem inside) ids paths
  simp only [bne_iff_ne.mpr same,↓reduceIte,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,add]
  refine direct_candidates_loop (i := j) rep valid allPaths ?_
  intro n y pick previous
  by_cases newRow : n = i.val
  · subst n
    rw [List.getElem?_eq_getElem inside] at pick
    cases pick
    exact covered
  intro k hit
  rcases seen n y pick (by omega) k hit with all | ⟨id,mem,path⟩
  · exact .inl all
  · exact .inr ⟨id,kept mem,path⟩
termination_by (es.map Entry.place).length - i.val
decreasing_by all_goals omega

theorem direct_candidates (rep : Columns region h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π) :
    ∃ v, answers.candidates Lemma_irEvalTableIndexBuffer target () = ok (.Ok v,()) ∧
      Pool region h es v := by
  obtain ⟨blank,new,empty⟩ := spec_imp_exists idSet_new_spec
  obtain ⟨dst,xs,add,ids,paths,_,covered⟩ := direct_pool_extend rep atTarget empty (by simp)
  have seen : ∀ j y, (es.map Entry.place)[j]? = some y →
      j < (0#usize).val ∨ j = target.val → CoversRow region h xs y := by
    intro j y pick side
    have eq : j = target.val := by simpa using side
    subst j
    cases Option.some.inj (pick.symm.trans atTarget)
    exact covered
  obtain ⟨⟨r,⟨⟩⟩,call,v,eq,pool⟩ := spec_imp_exists (direct_candidates_loop rep ids paths seen)
  dsimp only at eq
  subst r
  exact ⟨v,by simp only [Answers.candidates,direct_new_ids,new,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,add,call],pool⟩

end Lemma.Ir.Execution.Conditions
