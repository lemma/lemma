module
public import Proofs.Plan.MeasuresDimTop

/-! `dim` and `comb_dim` as `i64` dimensions (`Decide.dim`, `Decide.combDim`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem wval_cons (x : Usize × plan.measures.Wide) (t : List (Usize × plan.measures.Wide)) (m : Nat) :
    wval (x :: t) m = (if x.1.val = m then wint x.2 else 0) + wval t m := by
  unfold wval
  simp only [List.filter_cons, beq_iff_eq]
  split_ifs <;> simp

theorem wval_zero_of_gt {w : List (Usize × plan.measures.Wide)} {m : Nat}
    (h : ∀ x ∈ w, m < x.1.val) : wval w m = 0 := by
  induction w with
  | nil => simp [wval]
  | cons x t ih =>
    rw [wval_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    have := h x (List.mem_cons_self ..)
    simp [Nat.ne_of_gt this]

theorem wval_key {w : List (Usize × plan.measures.Wide)} (hs : (w.map (·.1.val)).Pairwise (· < ·))
    {p : Usize × plan.measures.Wide} (hp : p ∈ w) : wval w p.1.val = wint p.2 := by
  induction w with
  | nil => simp at hp
  | cons x t ih =>
    rw [List.map_cons, List.pairwise_cons] at hs
    rw [wval_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [wval_zero_of_gt (fun y hy => hs.1 _ (List.mem_map.mpr ⟨y, hy, rfl⟩))]
      simp
    · have hlt := hs.1 p.1.val (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [ih hs.2 hp]
      simp [Nat.ne_of_lt hlt]

theorem wval_find {w : List (Usize × plan.measures.Wide)} {v : List (Usize × I64)}
    (hr : List.Forall₂ (fun (p : Usize × plan.measures.Wide) (q : Usize × I64) =>
      q.1 = p.1 ∧ q.2.val = wint p.2) w v)
    (hs : (w.map (·.1.val)).Pairwise (· < ·)) (m : Nat) :
    wval w m = ((v.find? fun p => p.1.val == m).map fun p => p.2.val).getD 0 := by
  induction hr with
  | nil => simp [wval]
  | cons hxy hrest ih =>
    rename_i x y t u
    rw [List.map_cons, List.pairwise_cons] at hs
    rw [wval_cons, List.find?_cons]
    obtain ⟨h1, h2⟩ := hxy
    by_cases hm : x.1.val = m
    · rw [wval_zero_of_gt (fun z hz => by rw [← hm]; exact hs.1 _ (List.mem_map.mpr ⟨z, hz, rfl⟩))]
      simp [hm, h1, h2]
    · have hb : (x.1.val == m) = false := by simpa using hm
      simp [hm, h1, hb, ih hs.2]

theorem forall₂_mem {w : List (Usize × plan.measures.Wide)} {v : List (Usize × I64)}
    (hr : List.Forall₂ (fun (p : Usize × plan.measures.Wide) (q : Usize × I64) =>
      q.1 = p.1 ∧ q.2.val = wint p.2) w v) :
    ∀ q ∈ v, ∃ p ∈ w, q.1 = p.1 ∧ q.2.val = wint p.2 := by
  induction hr with
  | nil => simp
  | cons hxy hrest ih =>
    rename_i x y t u
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨x, List.mem_cons_self .., hxy⟩
    · obtain ⟨p, hp, hpq⟩ := ih q hq
      exact ⟨p, List.mem_cons_of_mem _ hp, hpq⟩

theorem forall₂_keys {w : List (Usize × plan.measures.Wide)} {v : List (Usize × I64)}
    (hr : List.Forall₂ (fun (p : Usize × plan.measures.Wide) (q : Usize × I64) =>
      q.1 = p.1 ∧ q.2.val = wint p.2) w v) :
    v.map (·.1.val) = w.map (·.1.val) := by
  induction hr with
  | nil => rfl
  | cons hxy _ ih => simp [hxy.1, ih]

/-- A well formed list of `i64` exponents stands for the dimension whose exponents it holds. -/
theorem dimListRep_of {n : Nat} {B : Nat} {w : List (Usize × plan.measures.Wide)}
    {v : List (Usize × I64)} {d : Dimension} (hn : n ≤ measureLimit) (hw : WDimOk n B w)
    (hr : List.Forall₂ (fun (p : Usize × plan.measures.Wide) (q : Usize × I64) =>
      q.1 = p.1 ∧ q.2.val = wint p.2) w v)
    (hd : ∀ m, wval w m = d m) : DimListRep v d := by
  refine ⟨?_, ?_, ?_⟩
  · rw [forall₂_keys hr]; exact hw.1
  · intro q hq
    obtain ⟨p, hp, h1, h2⟩ := forall₂_mem hr q hq
    obtain ⟨a, _, c, _⟩ := hw.2 p hp
    refine ⟨by rw [h1]; omega, by rw [h2]; exact c⟩
  · intro m
    rw [← hd m]
    exact wval_find hr hw.1 m

theorem rep_parts {P : Program} (hP : P.Fits) :
    DimRoom P.measures.length ∧ P.measures.length < nameLimit ∧ ∀ md ∈ P.measures, md.Counted :=
  ⟨.of_room hP.2.2.1.2.1 (MeasureRoom.of_fits hP), hP.2.2.1.2.1, hP.2.2.1.2.2.1⟩

theorem small_wide {n : Nat} (space : DimRoom n) {w : List (Usize × plan.measures.Wide)}
    (hw : WDimOk n (2 ^ (63 * n)) w) : ∀ p ∈ w, Small (Natural.value p.2.magnitude) := by
  intro p hp
  have := (hw.2 p hp).2.2.2
  rw [wint_natAbs] at this
  exact small_of_le this (by have := space.2.1; omega)

theorem dim_spec_of_room {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length) (hP : P.Representable) (m : Usize) :
    plan.measures.dim rp m ⦃ o => match o with
      | some v => DimRep v (P.dim m.val)
      | none => ¬ (P.dim m.val).Fits64 ⦄ := by
  have hn := hP.2.1.2.1
  have hC := hP.2.1.2.2.1
  unfold plan.measures.dim
  step with dim_wide_proof h hp hn hC m as ⟨w, hw1, hw2⟩
  have hnar := narrow_dim_spec (alloc.vec.Vec.deref w)
    (by intro p hpm; exact (hw1.2 p (by simpa using hpm)).2.1)
    (by intro p hpm; exact small_wide hp hw1 p (by simpa using hpm))
  step with hnar as ⟨o, ho⟩
  cases o with
  | some v =>
    simp only [deref_val] at ho
    exact dimListRep_of hp.2.2 hw1 ho (fun m' => hw2 m')
  | none =>
    obtain ⟨p, hpm, hp2⟩ := ho
    simp only [deref_val] at hpm
    intro hfit
    have e1 := wval_key hw1.1 hpm
    have e2 := hw2 p.1.val
    rw [e1] at e2
    have := hfit p.1.val
    rw [← e2] at this
    exact hp2 this

theorem dim_spec' {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hP : P.Fits) (m : Usize) :
    plan.measures.dim rp m ⦃ o => match o with
      | some v => DimRep v (P.dim m.val)
      | none => ¬ (P.dim m.val).Fits64 ⦄ := by
  exact dim_spec_of_room h (.of_room hP.2.2.1.2.1 (MeasureRoom.of_fits hP)) hP.2 m

/-- The sum of the first `i` terms of a combination of dimensions, at the measure `m`. -/
noncomputable def csum (P : Program) (fl : List (Nat × Int)) (i : Nat) (m : Nat) : Int :=
  ((fl.take i).map fun f => f.2 * P.dim f.1 m).sum

theorem comb_loop_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hP : P.Fits) (fs : Slice (Usize × I64)) (fl : List (Nat × Int))
    (hr : List.Forall₂ (fun (p : Usize × I64) (q : Nat × Int) => NatRep p.1 q.1 ∧ IntRep p.2 q.2)
      fs.val fl)
    (acc : alloc.vec.Vec (Usize × plan.measures.Wide)) (i : Usize) (hi : i.val ≤ fs.val.length)
    (hd : WDimOk P.measures.length (i.val * (2 ^ 31 * 2 ^ (63 * P.measures.length))) acc.val)
    (hv : ∀ m, wval acc.val m = csum P fl i.val m) :
    plan.measures.comb_dim_wide_loop rp fs acc i ⦃ r =>
      WDimOk P.measures.length (fs.val.length * (2 ^ 31 * 2 ^ (63 * P.measures.length))) r.val ∧
        ∀ m, wval r.val m = csum P fl fs.val.length m ⦄ := by
  obtain ⟨space, hn, hC⟩ := rep_parts hP
  have hlen : fs.val.length = fl.length := hr.length_eq
  have hmax : fs.val.length ≤ Usize.max := fs.property
  have hmax64 : Usize.max ≤ 2 ^ 64 - 1 := by
    rcases System.Platform.numBits_eq with bits | bits <;> simp [Usize.max, Usize.numBits, UScalarTy.numBits, bits]
  have capacity := space.2.1
  have hnl : P.measures.length < 2 ^ 32 := by unfold nameLimit at hn; omega
  unfold plan.measures.comb_dim_wide_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × plan.measures.Wide) × Usize) =>
      fs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ fs.val.length ∧
      WDimOk P.measures.length (q.2.val * (2 ^ 31 * 2 ^ (63 * P.measures.length))) q.1.val ∧
      ∀ m, wval q.1.val m = csum P fl q.2.val m)
  · rintro ⟨a1, j⟩ ⟨hj, hd1, hv1⟩
    simp only at hj hd1 hv1
    dsimp only
    unfold plan.measures.comb_dim_wide_loop.body
    by_cases hlt : j.val < fs.val.length
    · have hl2 : j < Slice.len fs := by scalar_tac
      simp only [hl2, ↓reduceIte]
      have hel2 := List.forall₂_iff_get.mp hr
      have hjl : j.val < fl.length := by omega
      obtain ⟨⟨i2, i3⟩, hq⟩ : ∃ q, fs.val[j.val]? = some q := ⟨_, List.getElem?_eq_getElem hlt⟩
      have hrel : NatRep i2 (fl[j.val]'hjl).1 ∧ IntRep i3 (fl[j.val]'hjl).2 := by
        have h1 := hel2.2 j.val hlt hjl
        have h2 : fs.val[j.val]'hlt = (i2, i3) := by
          rw [List.getElem?_eq_getElem hlt] at hq; exact Option.some.inj hq
        simp only [List.get_eq_getElem, h2] at h1
        exact h1
      rw [Lemma.Link.slice_at j hq]
      simp only [bind_ok]
      step as ⟨w, hw1, hw2⟩
      step with dim_wide_proof h space hn hC i2 as ⟨v, hv1', hv2'⟩
      have hzabs : (wint w).natAbs ≤ 2 ^ 31 := by
        have hexp := hrel.2.2
        rw [hw2, hrel.2.1]; unfold Exponent exponentLimit at hexp; omega
      have hjn : j.val < 2 ^ 64 := by omega
      have hsd : Small (j.val * (2 ^ 31 * 2 ^ (63 * P.measures.length))) := by
        refine small_of_le (e := 64 + 31 + 63 * P.measures.length) ?_ (by omega)
        calc j.val * (2 ^ 31 * 2 ^ (63 * P.measures.length))
            ≤ 2 ^ 64 * (2 ^ 31 * 2 ^ (63 * P.measures.length)) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (64 + 31 + 63 * P.measures.length) := by rw [← pow_add, ← pow_add, Nat.add_assoc]
      have hsk : Small (2 ^ 31) := small_of_le (e := 31) le_rfl (by omega)
      have hse : Small (2 ^ (63 * P.measures.length)) :=
        small_of_le (e := 63 * P.measures.length) le_rfl (by omega)
      have hs : Small (j.val * (2 ^ 31 * 2 ^ (63 * P.measures.length)) +
          2 ^ 31 * 2 ^ (63 * P.measures.length)) := by
        refine small_of_le (e := 64 + 31 + 63 * P.measures.length) ?_ (by omega)
        calc j.val * (2 ^ 31 * 2 ^ (63 * P.measures.length)) + 2 ^ 31 * 2 ^ (63 * P.measures.length)
            = (j.val + 1) * (2 ^ 31 * 2 ^ (63 * P.measures.length)) := by ring
          _ ≤ 2 ^ 64 * (2 ^ 31 * 2 ^ (63 * P.measures.length)) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (64 + 31 + 63 * P.measures.length) := by rw [← pow_add, ← pow_add, Nat.add_assoc]
      have hax := wide_dim_axpy_spec (alloc.vec.Vec.deref a1) (alloc.vec.Vec.deref v) w
        P.measures.length _ _ _ space.1 (by simpa using hd1) (by simpa using hv1') hw1 hzabs hsd hsk
        hse hs
      step with hax as ⟨out, ho1, ho2⟩
      step as ⟨j', hj'⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hj']; refine ho1.mono (le_of_eq ?_); ring
      · intro m
        rw [ho2 m, hj']
        simp only [deref_val]
        rw [hv1 m, hv2', hw2, hrel.2.1]
        have hfl : fl[j.val]? = some (fl[j.val]'(by omega)) := List.getElem?_eq_getElem (by omega)
        unfold csum
        rw [List.take_add_one, hfl]
        simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
          List.sum_cons, List.sum_nil, add_zero]
        have h1 : i2.val = (fl[j.val]'(by omega)).1 := by
          have := hrel.1.1
          simpa using this
        rw [h1]
    · have hl2 : ¬ j < Slice.len fs := by scalar_tac
      simp only [hl2, ↓reduceIte, spec_ok]
      have : j.val = fs.val.length := by omega
      rw [← this]; exact ⟨hd1, hv1⟩
  · exact ⟨hi, hd, hv⟩

theorem combDim_apply (P : Program) (fl : List (Nat × Int)) (m : Nat) :
    P.combDim fl m = csum P fl fl.length m := by
  unfold Program.combDim csum
  rw [list_sum_apply]
  simp

theorem comb_dim_spec' {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hP : P.Fits) (fs : Slice (Usize × I64)) (fl : List (Nat × Int))
    (hr : List.Forall₂ (fun (p : Usize × I64) (q : Nat × Int) => NatRep p.1 q.1 ∧ IntRep p.2 q.2)
      fs.val fl) :
    plan.measures.comb_dim rp fs ⦃ o => match o with
      | some v => DimRep v (P.combDim fl)
      | none => ¬ (P.combDim fl).Fits64 ⦄ := by
  obtain ⟨space, hn, hC⟩ := rep_parts hP
  have hlen : fs.val.length = fl.length := hr.length_eq
  have hmax : fs.val.length ≤ Usize.max := fs.property
  have hmax64 : Usize.max ≤ 2 ^ 64 - 1 := by
    rcases System.Platform.numBits_eq with bits | bits <;> simp [Usize.max, Usize.numBits, UScalarTy.numBits, bits]
  have capacity := space.2.1
  unfold plan.measures.comb_dim plan.measures.comb_dim_wide
  have hloop := comb_loop_spec h hP fs fl hr (alloc.vec.Vec.new (Usize × plan.measures.Wide)) 0#usize
    (by simp) (by simp [WDimOk, alloc.vec.Vec.new]) (by intro m; simp [wval, csum, alloc.vec.Vec.new])
  step with hloop as ⟨w, hw1, hw2⟩
  have hsm : ∀ p ∈ (alloc.vec.Vec.deref w).val, Small (Natural.value p.2.magnitude) := by
    intro p hpm
    simp only [deref_val] at hpm
    have := (hw1.2 p hpm).2.2.2
    rw [wint_natAbs] at this
    refine small_of_le (this.trans ?_) (e := 64 + 31 + 63 * P.measures.length) (by omega)
    calc fs.val.length * (2 ^ 31 * 2 ^ (63 * P.measures.length))
        ≤ 2 ^ 64 * (2 ^ 31 * 2 ^ (63 * P.measures.length)) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (64 + 31 + 63 * P.measures.length) := by rw [← pow_add, ← pow_add, Nat.add_assoc]
  have hnar := narrow_dim_spec (alloc.vec.Vec.deref w)
    (by intro p hpm; exact (hw1.2 p (by simpa using hpm)).2.1) hsm
  step with hnar as ⟨o, ho⟩
  have hv : ∀ m, wval w.val m = P.combDim fl m := by
    intro m; rw [hw2 m, combDim_apply, hlen]
  cases o with
  | some v =>
    simp only [deref_val] at ho
    exact dimListRep_of space.2.2 hw1 ho hv
  | none =>
    obtain ⟨p, hpm, hp2⟩ := ho
    simp only [deref_val] at hpm
    intro hfit
    have e1 := wval_key hw1.1 hpm
    have e2 := hv p.1.val
    rw [e1] at e2
    have := hfit p.1.val
    rw [← e2] at this
    exact hp2 this

end Lemma.Link.Meas
