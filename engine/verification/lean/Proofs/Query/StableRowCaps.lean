module
public import Proofs.Query.StableRowRuns

/-! The widening bounds depend only on the root and its one representative row. -/

@[expose] public section
namespace Lemma.Ir.RowFork
open Lemma.Link Lemma.Size Classical

theorem forms (n : Nat) : (wide n).forms (annotations n) (start n) ≤ 2 := by
  refine csSup_le' ?_
  rintro k ⟨π,_,rfl⟩
  refine (Set.ncard_le_ncard ?_ (instances_bound n).1).trans (instances_bound n).2
  exact fun _ h => h.2

theorem width (n : Nat) : (wide n).width (annotations n) (start n) ≤ 2 := by
  refine csSup_le' ?_
  rintro k ⟨π,es,rs,o,made,t,step,rfl | rfl⟩
  · exact (trial_step made t step).1
  · rw [(trial_step made t step).2]; decide

theorem lengths (n : Nat) : (wide n).listLen (annotations n) (start n) = 0 := by
  refine Nat.eq_zero_of_le_zero (csSup_le' ?_)
  rintro k ⟨π,q,o,made,tr,rfl⟩
  exact (tried_length (tried made tr)).le

theorem cost (n : Nat) : (wide n).cost (annotations n) (start n) = 0 := by
  refine Nat.eq_zero_of_le_zero (csSup_le' ?_)
  rintro k ⟨π,made,rfl⟩
  obtain ⟨-,-,-,a,b⟩ := slot_plain (made_slot made)
  change suppliedCost (context n) π + shapeCost π ≤ 0
  rw [a,b]

theorem asks (n : Nat) : (wide n).asks (annotations n) (start n) ≤ 81 := by
  obtain ⟨fin,size⟩ := slots_bound n
  unfold World.places at size
  rw [Set.ncard_eq_toFinset_card _ fin] at size
  unfold World.asks
  rw [finsum_mem_eq_finite_toFinset_sum _ fin]
  have sum := Finset.sum_le_card_nsmul fin.toFinset
    (fun π => ((wide n).asked (annotations n) (start n) π).ncard) 9
    (fun π _ => by
      refine (Set.ncard_le_ncard ?_ fin).trans (slots_bound n).2
      exact fun _ h => h.1)
  simpa using sum.trans (Nat.mul_le_mul_right 9 size)

theorem elems (n : Nat) : (wide n).elems (annotations n) (start n) ≤ 11 := by
  refine csSup_le' ?_
  rintro k ⟨π,_,rfl⟩
  let f := fun p : Place => Thunk.pending p.expr p.frame
  let g := fun i : Instance => Thunk.ready (.inst i)
  have fin := ((slots_bound n).1.image f).union ((instances_bound n).1.image g)
  refine (Set.ncard_le_ncard ?_ fin).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add ((Set.ncard_image_le (slots_bound n).1).trans (slots_bound n).2)
      ((Set.ncard_image_le (instances_bound n).1).trans (instances_bound n).2)))
  rintro t ⟨_,⟨p,h,rfl⟩ | ⟨i,h,rfl⟩ | ⟨p,made,fixed,v,ts,out,list,mem⟩⟩
  · exact .inl ⟨_,h,rfl⟩
  · exact .inr ⟨_,h,rfl⟩
  · rcases fixed_out (made_slot made) fixed out with eq | eq | eq <;> cases eq <;>
      simp [Value.asList?] at list; subst ts; simp at mem

theorem units (n : Nat) : (program n).unitWork (annotations n) = 0 := by
  refine Nat.eq_zero_of_le_zero (csSup_le' ?_)
  rintro k ⟨d,l,D,m,dim,h,found,unit,rfl⟩
  obtain ⟨mem,rfl⟩ := member_mem_label found
  rcases cases_def h with ⟨rfl,rfl⟩ | ⟨_,rfl⟩ <;>
    simp only [root,level,List.mem_cons,List.not_mem_nil,or_false] at mem
  · rcases mem with rfl | rfl | rfl <;> simp [Hnf.amountDim,Hnf.amountElemDim,guard,result,rows,entry,flag] at unit
  · subst m; simp [Hnf.amountDim,Hnf.amountElemDim,result,flag] at unit

theorem keys (n : Nat) : (program n).mostKeys = 0 := by
  refine Nat.eq_zero_of_le_zero (foldr_max_le.mpr ?_)
  intro k hk
  obtain ⟨D,h,rfl⟩ := List.mem_map.mp hk
  simp [(member_bound h).2.1]

theorem members (n : Nat) : (program n).mostMembers ≤ 3 := by
  refine foldr_max_le.mpr ?_
  intro k hk
  obtain ⟨D,h,rfl⟩ := List.mem_map.mp hk
  exact (member_bound h).2.2.1

theorem parts {n : Nat} (small : n ≤ 62) : (program n).mostParts ≤ 3 := by
  refine csSup_le' ?_
  rintro k ⟨e,h,rfl⟩
  exact (syntax_bounds small h).2.2.2

theorem sites (n : Nat) : (program n).applicationCount (annotations n) ≤ (n+2)*2 := by
  have fin := (Finset.range (n+2)).finite_toSet.prod (Finset.range 2).finite_toSet
  refine (Set.ncard_le_ncard ?_ fin).trans (by simp only [Set.ncard_prod,Set.ncard_coe_finset,Finset.card_range,le_refl])
  rintro ⟨d,j⟩ h
  change (program n).application (annotations n) d j ≠ none at h
  obtain ⟨⟨l,e⟩,app⟩ := Option.ne_none_iff_exists.mp h
  obtain ⟨D,hd,r,hr,-,o,ho,-,eq,f,args,rfl⟩ := Program.application_at (shape n) app.symm
  have mem : o ∈ D.occs (annotations n) d :=
    List.mem_flatMap.mpr ⟨r.2,List.mem_map_of_mem hr,ho⟩
  simp only [Set.mem_prod,Finset.mem_coe,Finset.mem_range]
  refine ⟨by rw [← length n]; obtain ⟨lt,-⟩ := List.getElem?_eq_some_iff.mp hd; exact lt,?_⟩
  rcases cases_def hd with ⟨rfl,rfl⟩ | ⟨bound,rfl⟩
  · rw [occs_root,choice_occ] at mem
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases eq
  · rw [occs_level bound] at mem
    cases d with
    | zero =>
      rw [occs_zero,List.mem_singleton] at mem
      subst o; cases eq
    | succ k =>
      rw [body_occ] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;> cases eq <;> decide

end Lemma.Ir.RowFork
