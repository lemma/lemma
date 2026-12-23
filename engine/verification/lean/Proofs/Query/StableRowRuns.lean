module
public import Proofs.Query.StableRowTrials

/-! Count the deterministic search by the permitted outcomes at its
next missing place. Each edge adds a fresh place, and the widening
world of the row family has only nine places. -/

@[expose] public section
namespace Lemma.Ir.RowFork

open Lemma.Link Lemma.Link.QuerySearch Lemma.Size Classical

variable {n : Nat} {π : Place} {F es : List Entry}

theorem unique_need {c : Ctx} {M : Memo} {q r : Place} (hq : NeedOk c M π q)
    (hr : NeedOk c M π r) : q = r := by
  obtain ⟨eq,Mq,rsq,oq,exq,sq,pq,tq,rfl,-,lq⟩ := hq
  obtain ⟨er,Mr,rsr,or',exr,sr,pr,tr,rfl,-,lr⟩ := hr
  have same := (need_det exq exr sq sr).1
  rw [firstMissing_eq tq lq eq,firstMissing_eq tr lr er] at same
  exact Option.some.inj same

theorem trial_size (t : Trial (wide n) (annotations n) (start n) π es) : es.length ≤ 9 := by
  rw [← List.length_map (f := Entry.place)]
  refine t.nodup.length_le_of_subset (l₂ := slots n) ?_
  intro q hq
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
  exact made_slot (t.made e he)

theorem run_size (made : MadeP (wide n) (annotations n) (start n) π)
    (t : Trial (wide n) (annotations n) (start n) π es) :
    (wide n).ctx.runCost π es ≤ 29 := by
  obtain ⟨-,-,not_append,supplied,shape⟩ := slot_plain (made_slot made)
  have bound : sSup {k | ∃ rs o, Step (wide n).ctx (Memo.ofEntries es) π rs o ∧
      k = rs.length + o.listLen} ≤ 2 := by
    refine csSup_le' ?_
    rintro k ⟨rs,o,h,rfl⟩
    obtain ⟨len,empty⟩ := trial_step made t h
    omega
  have sup : suppliedCost (wide n).ctx π = 0 := supplied
  rw [Ctx.runCost,sup,shape]
  split
  · rename_i a b eq
    exact (not_append a b eq).elim
  · omega

/-- Each prefix has at most seven one-entry extensions. Keeping the
prefix itself lets the count cover incomplete runs as well. -/
theorem next_bound (n : Nat) (π : Place) (es : List Entry) :
    ∃ B : Finset (List Entry), B.card ≤ 8 ∧ es ∈ B ∧
      ∀ q o, NeedOk (wide n).ctx (Memo.ofEntries es) π q →
        MadeP (wide n) (annotations n) (start n) q →
        (wide n).Tries (annotations n) (start n) π q o → es ++ [⟨q,o,[]⟩] ∈ B := by
  by_cases exists_need : ∃ q, NeedOk (wide n).ctx (Memo.ofEntries es) π q
  · obtain ⟨q,hq⟩ := exists_need
    let B := (attempts n q).toFinset.image (fun o => es ++ [Entry.mk q o []])
    refine ⟨insert es B,?_,Finset.mem_insert_self ..,?_⟩
    · have h : B.card ≤ 7 := Finset.card_image_le.trans (attempts n q).toFinset_card_le
      exact (Finset.card_insert_le ..).trans (by omega)
    · intro r o hr made tr
      obtain rfl := unique_need hq hr
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨o,List.mem_toFinset.mpr (tried made tr),rfl⟩)
  · exact ⟨{es},by simp,by simp,fun q _ need _ _ => (exists_need ⟨q,need⟩).elim⟩

theorem run_cover (n : Nat) (π : Place) (F : List Entry) (k : Nat) :
    ∃ B : Finset (List Entry), B.card ≤ 8^k ∧
      ∀ es, RuleRun (wide n) (annotations n) (start n) π F es → es.length ≤ F.length + k → es ∈ B := by
  induction k with
  | zero =>
    refine ⟨{F},by simp,?_⟩
    intro es run len
    induction run with
    | start => simp
    | next _ _ _ _ ih =>
      rw [List.length_append,List.length_singleton] at len
      have := ih (by omega)
      simp only [Finset.mem_singleton] at this
      subst_vars
      omega
  | succ k ih =>
    obtain ⟨B,hB,cover⟩ := ih
    choose extensions count self more using next_bound n π
    refine ⟨B.biUnion extensions,?_,?_⟩
    · rw [pow_succ]
      exact (Finset.card_biUnion_le_card_mul B extensions 8 (fun es _ => count es)).trans
        (Nat.mul_le_mul_right _ hB)
    intro es run len
    refine Finset.mem_biUnion.mpr ?_
    cases run with
    | start => exact ⟨F,cover F .start (by omega),self F⟩
    | next prior need made tr =>
      rw [List.length_append,List.length_singleton] at len
      exact ⟨_,cover _ prior (by omega),more _ _ _ need made tr⟩

theorem runs (n : Nat) : (wide n).runs (annotations n) (start n) ≤ 8^9 * 29 := by
  refine csSup_le' ?_
  rintro k ⟨π,F,made,t,rfl⟩
  obtain ⟨B,count,cover⟩ := run_cover n π F 9
  let R := {es | RuleRun (wide n) (annotations n) (start n) π F es}
  have sub : R ⊆ (B : Set (List Entry)) :=
    fun es h => cover es h ((trial_size (run_trial t h)).trans (Nat.le_add_left _ _))
  have fin := B.finite_toSet.subset sub
  have size := Set.ncard_le_ncard sub B.finite_toSet
  rw [Set.ncard_coe_finset,Set.ncard_eq_toFinset_card R fin] at size
  rw [finsum_mem_eq_finite_toFinset_sum _ fin]
  have sum := Finset.sum_le_card_nsmul fin.toFinset ((wide n).ctx.runCost π) 29
    (fun es h => run_size made (run_trial t (fin.mem_toFinset.mp h)))
  simpa using sum.trans (Nat.mul_le_mul_right 29 (size.trans count))

end Lemma.Ir.RowFork
