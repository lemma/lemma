module
public import Proofs.Query.PatternWitness

@[expose] public section

namespace Lemma.Ir.PatternWitness

variable {a b d : Segment} {q p : Key} {support : List Key}

private theorem meet_origin (eq : meetSegment a b = some d) :
    d = b ∨ (b = .position 0 ∧ d = a) := by
  unfold meetSegment at eq
  split at eq
  · grind
  split at eq <;> grind

private theorem next_mem (x : Key) :
    q ∈ closure p (support ++ [x]) ↔
      q ∈ closure p support ∨ ∃ r ∈ closure p support, overlap x r = some q := by
  simp [closure,List.foldl_append]

private theorem split_origin (mem : q ∈ closure (a :: p) support) :
    ∃ d r, q = d :: r ∧
      (d = a ∨ (a = .position 0 ∧ d ∈ support.filterMap List.head?)) ∧
      r ∈ closure p (support.map List.tail) := by
  induction support using List.reverseRecOn generalizing q with
  | nil => simp [closure] at mem; exact ⟨a,p,mem,.inl rfl,by simp [closure]⟩
  | append_singleton ps x ih =>
    simp only [List.map_append,List.map_cons,List.map_nil,List.filterMap_append,List.mem_append,
      next_mem]
    rcases (next_mem x).mp mem with prev | ⟨z,hz,eq⟩
    · obtain ⟨b,r,rfl,left,right⟩ := ih prev
      exact ⟨b,r,rfl,left.imp_right (fun h => ⟨h.1,.inl h.2⟩),.inl right⟩
    obtain ⟨b,r,rfl,left,right⟩ := ih hz
    cases x with
    | nil => simp [overlap] at eq
    | cons h t =>
      simp only [overlap,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at eq
      obtain ⟨d,meet,s,hit,rfl⟩ := eq
      refine ⟨d,s,rfl,?_,.inr ⟨r,right,hit⟩⟩
      rcases meet_origin meet with rfl | ⟨zero,rfl⟩
      · exact left.imp_right (fun h => ⟨h.1,.inl h.2⟩)
      · exact .inr ⟨left.elim (fun e => e.symm.trans zero) And.left,.inr (by simp)⟩

theorem closure_nodup (p : Key) (support : List Key) : (closure p support).Nodup := by
  cases support using List.reverseRecOn with
  | nil => simp [closure]
  | append_singleton => simp [closure,List.foldl_append,List.nodup_dedup]

/-- At each wildcard the segment comes from a support path or stays
unresolved. This is polynomial in support size for a bounded number
of wildcard positions. The exponent is not uniform across plans. -/
theorem closure_count (p : Key) (support : List Key) :
    (closure p support).length ≤ (support.length + 1) ^ p.count (.position 0) := by
  induction p generalizing support with
  | nil =>
    simp only [List.count_nil,pow_zero]
    apply (closure_nodup [] support).length_le_of_subset (l₂ := [[]])
    intro q hq
    have hit := (closure_represents [] support).1 q hq _ (fill_matches q (index := 1) le_rfl)
    simpa [Key.Matches,fill] using hit
  | cons a p ih =>
    let tails := closure p (support.map List.tail)
    have bound : tails.length ≤ (support.length + 1) ^ p.count (.position 0) := by
      simpa only [List.length_map] using ih (support.map List.tail)
    by_cases zero : a = .position 0
    · subst a
      rw [List.count_cons_self,pow_succ,Nat.mul_comm]
      let heads := Segment.position 0 :: support.filterMap List.head?
      have size : heads.length ≤ support.length + 1 :=
        Nat.succ_le_succ (List.length_filterMap_le _ _)
      calc
        _ ≤ (heads.flatMap fun h => tails.map (List.cons h)).length := by
          apply (closure_nodup _ _).length_le_of_subset
          intro q mem
          obtain ⟨d,r,rfl,left,right⟩ := split_origin mem
          exact List.mem_flatMap.mpr ⟨d,List.mem_cons.mpr (left.imp_right And.right),
            List.mem_map.mpr ⟨r,right,rfl⟩⟩
        _ = heads.length * tails.length := by simp [List.length_flatMap]
        _ ≤ _ := Nat.mul_le_mul size bound
    · rw [List.count_cons_of_ne zero]
      apply le_trans _ bound
      rw [← List.length_map (f := List.cons a) (as := tails)]
      apply (closure_nodup _ _).length_le_of_subset
      intro q mem
      obtain ⟨d,r,rfl,left,right⟩ := split_origin mem
      exact List.mem_map.mpr ⟨r,right,by rw [left.resolve_right (fun h => zero h.1)]⟩

theorem uniform_concrete (concrete : Segment.position 0 ∉ p) :
    uniform support p = true := by
  apply List.all_eq_true.mpr
  intro q hq
  split
  · rfl
  · rename_i d eq
    apply beq_iff_eq.mpr
    clear hq
    induction p generalizing q d with
    | nil => cases q <;> simp [overlap] at eq; exact eq
    | cons a p ih =>
      cases q with
      | nil => contradiction
      | cons b q =>
        simp only [overlap,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at eq
        obtain ⟨x,meet,y,hit,rfl⟩ := eq
        simp at concrete
        have same : x = a := by
          unfold meetSegment at meet
          split at meet
          · grind
          split at meet <;> grind
        rw [same,ih concrete.2 q y hit]

/-- Bound for the actual representative selector including both
shortcuts. The general bound applies at every intermediate prefix. -/
theorem representatives_bound (p : Key) (support : List Key) :
    (representatives support p).length ≤ (support.length + 1) ^ p.count (.position 0) := by
  by_cases concrete : Segment.position 0 ∉ p
  · simp [representatives,uniform_concrete concrete,List.count_eq_zero_of_not_mem concrete]
  by_cases h : closed support = true
  · exact (representative_count h p).trans
      (Nat.le_self_pow (by simp [List.count_eq_zero,concrete]) _)
  unfold representatives
  split
  · exact Nat.one_le_pow _ _ (by omega)
  · simpa [samples,h] using closure_count p support

end Lemma.Ir.PatternWitness
