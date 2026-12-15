module
public import Proofs.Plan.MeasuresWide5

/-! Package PM-B: the invariant of the merge loop of `wide_dim_axpy` (`engine/src/core/plan/measures.rs`)
and its preservation. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

/-- What the loop keeps: `out` is the sum of the entries of `d` before `i` and of `k` times the entries
of `e` before `j`, in order, below every entry that is left. -/
def AxInv (n B : Nat) (d e : List (Usize × plan.measures.Wide)) (k : plan.measures.Wide)
    (out : List (Usize × plan.measures.Wide)) (i j : Nat) : Prop :=
  i ≤ d.length ∧ j ≤ e.length ∧ out.length ≤ i + j ∧ WDimOk n B out ∧
  (∀ p ∈ out, ∀ r ∈ d.drop i ++ e.drop j, p.1.val < r.1.val) ∧
  ∀ m, wval out m = wval (d.take i) m + wint k * wval (e.take j) m

theorem mem_drop_mono {l : List (Usize × plan.measures.Wide)} {i i' : Nat} (h : i ≤ i')
    {r : Usize × plan.measures.Wide} (hr : r ∈ l.drop i') : r ∈ l.drop i := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← List.drop_drop] at hr
  exact List.mem_of_mem_drop hr

theorem kk_le_pos {d e : List (Usize × plan.measures.Wide)} {i j : Nat}
    (hne : i < d.length ∨ j < e.length) (h : kk d i ≤ kk e j) : i < d.length := by
  by_contra hn
  rw [kk_of_le (by omega)] at h
  have hj : j < e.length := by omega
  rw [kk_of_lt hj] at h
  exact absurd h (by simp)

theorem axInv_step {n Bd Be K : Nat} {d e : List (Usize × plan.measures.Wide)}
    {k s : plan.measures.Wide} {out out' : List (Usize × plan.measures.Wide)} {i j i' j' : Nat}
    {fd fe : Bool} {mk : Usize} (hsd : Srt d) (hse : Srt e)
    (hd : WDimOk n Bd d) (he : WDimOk n Be e)
    (inv : AxInv n (Bd + K * Be) d e k out i j)
    (hfd : fd = true ↔ kk d i ≤ kk e j) (hfe : fe = true ↔ kk e j ≤ kk d i)
    (hmk : ((mk.val : Nat) : WithTop Nat) = min (kk d i) (kk e j))
    (hfdi : fd = true → i < d.length) (hfej : fe = true → j < e.length)
    (hi' : i' = i + if fd then 1 else 0) (hj' : j' = j + if fe then 1 else 0)
    (hsw : Natural.Wf s.magnitude)
    (hsv : wint s = (if fd then wd d i else 0) + wint k * (if fe then wd e j else 0))
    (hsb : (wint s).natAbs ≤ Bd + K * Be)
    (hout : (wint s = 0 ∧ out' = out) ∨ (wint s ≠ 0 ∧ out' = out ++ [(mk, s)])) :
    AxInv n (Bd + K * Be) d e k out' i' j' ∧
      (d.length - i') + (e.length - j') < (d.length - i) + (e.length - j) := by
  obtain ⟨hi, hj, hlen, hok, hlt, hval⟩ := inv
  have hor : fd = true ∨ fe = true := by
    rcases le_total (kk d i) (kk e j) with h | h
    · exact Or.inl (hfd.mpr h)
    · exact Or.inr (hfe.mpr h)
  have hcnt : i + j < i' + j' := by
    rcases hor with h | h <;> simp [h, hi', hj'] <;> split_ifs <;> omega
  have hi'le : i' ≤ d.length := by
    by_cases h : fd = true
    · have := hfdi h; simp [h] at hi'; omega
    · simp [h] at hi'; omega
  have hj'le : j' ≤ e.length := by
    by_cases h : fe = true
    · have := hfej h; simp [h] at hj'; omega
    · simp [h] at hj'; omega
  have hii : i ≤ i' := by split_ifs at hi' <;> omega
  have hjj : j ≤ j' := by split_ifs at hj' <;> omega
  -- the key of the consumed entry
  have F1 : fd = true → ∀ h : i < d.length, mk.val = d[i].1.val := by
    intro hf h
    have := hfd.mp hf
    rw [min_eq_left this, kk_of_lt h] at hmk
    exact_mod_cast hmk
  have F2 : fe = true → ∀ h : j < e.length, mk.val = e[j].1.val := by
    intro hf h
    have := hfe.mp hf
    rw [min_eq_right this, kk_of_lt h] at hmk
    exact_mod_cast hmk
  have F3 : ∀ r ∈ d.drop i ++ e.drop j, mk.val ≤ r.1.val := by
    intro r hr
    have : ((mk.val : Nat) : WithTop Nat) ≤ ((r.1.val : Nat) : WithTop Nat) := by
      rw [hmk]
      rcases List.mem_append.mp hr with h | h
      · exact (min_le_left _ _).trans (kk_le_of_mem hsd h)
      · exact (min_le_right _ _).trans (kk_le_of_mem hse h)
    exact_mod_cast this
  have F4 : ∀ r ∈ d.drop i' ++ e.drop j', mk.val < r.1.val := by
    intro r hr
    have : ((mk.val : Nat) : WithTop Nat) < ((r.1.val : Nat) : WithTop Nat) := by
      rw [hmk]
      rcases List.mem_append.mp hr with h | h
      · by_cases hf : fd = true
        · have hid : i' = i + 1 := by simp [hf] at hi'; omega
          rw [hid] at h
          exact (min_le_left _ _).trans_lt (kk_lt_of_mem hsd h)
        · have hid : i' = i := by simp [hf] at hi'; omega
          rw [hid] at h
          have hlt' : kk e j < kk d i := lt_of_not_ge (fun x => hf (hfd.mpr x))
          exact (min_le_right _ _).trans_lt (hlt'.trans_le (kk_le_of_mem hsd h))
      · by_cases hf : fe = true
        · have hjd : j' = j + 1 := by simp [hf] at hj'; omega
          rw [hjd] at h
          exact (min_le_right _ _).trans_lt (kk_lt_of_mem hse h)
        · have hjd : j' = j := by simp [hf] at hj'; omega
          rw [hjd] at h
          have hlt' : kk d i < kk e j := lt_of_not_ge (fun x => hf (hfe.mpr x))
          exact (min_le_left _ _).trans_lt (hlt'.trans_le (kk_le_of_mem hse h))
    exact_mod_cast this
  have F5 : ∃ r ∈ d.drop i ++ e.drop j, r.1.val = mk.val := by
    by_cases hf : fd = true
    · have h := hfdi hf
      refine ⟨d[i], List.mem_append_left _ ?_, (F1 hf h).symm⟩
      rw [List.drop_eq_getElem_cons h]; exact List.mem_cons_self
    · have hf' : fe = true := by
        rcases hor with h | h
        · exact absurd h hf
        · exact h
      have h := hfej hf'
      refine ⟨e[j], List.mem_append_right _ ?_, (F2 hf' h).symm⟩
      rw [List.drop_eq_getElem_cons h]; exact List.mem_cons_self
  obtain ⟨r0, hr0, hr0k⟩ := F5
  have hmkn : mk.val < n := by
    rcases List.mem_append.mp hr0 with h | h
    · rw [← hr0k]; exact (hd.2 r0 (List.mem_of_mem_drop h)).1
    · rw [← hr0k]; exact (he.2 r0 (List.mem_of_mem_drop h)).1
  refine ⟨⟨hi'le, hj'le, ?_, ?_, ?_, ?_⟩, by omega⟩
  · rcases hout with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · omega
    · simp only [List.length_append, List.length_singleton]; omega
  · rcases hout with ⟨_, rfl⟩ | ⟨hnz, rfl⟩
    · exact hok
    · refine ⟨?_, ?_⟩
      · have h1 := hok.1
        simp only [List.map_append, List.map_cons, List.map_nil]
        rw [List.pairwise_append]
        refine ⟨h1, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        have := hlt p hp r0 hr0
        omega
      · intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact hok.2 p h
        · simp only [List.mem_singleton] at h
          subst h
          exact ⟨hmkn, hsw, hnz, hsb⟩
  · intro p hp r hr
    have hr' : r ∈ d.drop i ++ e.drop j := by
      rcases List.mem_append.mp hr with h | h
      · exact List.mem_append_left _ (mem_drop_mono hii h)
      · exact List.mem_append_right _ (mem_drop_mono hjj h)
    rcases hout with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hlt p hp r hr'
    · rcases List.mem_append.mp hp with h | h
      · exact hlt p h r hr'
      · simp only [List.mem_singleton] at h
        subst h
        exact F4 r hr
  · intro m
    have hov : wval out' m = wval out m + (if mk.val = m then wint s else 0) := by
      rcases hout with ⟨h0, rfl⟩ | ⟨_, rfl⟩
      · simp [h0]
      · rw [wval_append, wval_single]
    have hdt : ∃ ad : Int, wval (d.take i') m = wval (d.take i) m + ad ∧
        ad = if (fd = true ∧ mk.val = m) then wd d i else 0 := by
      by_cases hf : fd = true
      · have h := hfdi hf
        have hid : i' = i + 1 := by simp [hf] at hi'; omega
        refine ⟨if d[i].1.val = m then wint d[i].2 else 0, ?_, ?_⟩
        · rw [hid, wval_take_succ d h]
        · rw [F1 hf h, wd_of_lt h]; simp [hf]
      · have hid : i' = i := by simp [hf] at hi'; omega
        exact ⟨0, by rw [hid]; simp, by simp [hf]⟩
    have het : ∃ ae : Int, wval (e.take j') m = wval (e.take j) m + ae ∧
        ae = if (fe = true ∧ mk.val = m) then wd e j else 0 := by
      by_cases hf : fe = true
      · have h := hfej hf
        have hid : j' = j + 1 := by simp [hf] at hj'; omega
        refine ⟨if e[j].1.val = m then wint e[j].2 else 0, ?_, ?_⟩
        · rw [hid, wval_take_succ e h]
        · rw [F2 hf h, wd_of_lt h]; simp [hf]
      · have hid : j' = j := by simp [hf] at hj'; omega
        exact ⟨0, by rw [hid]; simp, by simp [hf]⟩
    obtain ⟨ad, hd1, hd2⟩ := hdt
    obtain ⟨ae, he1, he2⟩ := het
    rw [hov, hd1, he1, hval m]
    by_cases hm : mk.val = m
    · simp only [hm, and_true, ite_true] at hd2 he2 ⊢
      rw [hd2, he2, hsv]
      ring
    · simp only [hm, and_false, ite_false] at hd2 he2 ⊢
      rw [hd2, he2]
      ring

end Lemma.Link.Meas
