module
public import Proofs.Plan.MeasuresDimMain

/-! Package PM-C: `dim_wide` is `Program.dim`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem dim_wide_proof {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : Platform64) (hn : P.measures.length < nameLimit) (hC : ∀ md ∈ P.measures, md.Counted)
    (m : Usize) :
    plan.measures.dim_wide rp m ⦃ w =>
      WDimOk P.measures.length (2 ^ (63 * P.measures.length)) w.val ∧
        ∀ m', wval w.val m' = P.dim m.val m' ⦄ := by
  unfold plan.measures.dim_wide
  by_cases hge : m.val < P.measures.length
  · have hl : ¬ m ≥ alloc.vec.Vec.len rp.measures := by
      have := meas_len h; scalar_tac
    simp only [hl, ↓reduceIte]
    step with reachable_spec h hp hn m hge as ⟨ids, hid1, hid2, hid3⟩
    step with init_spec P ids as ⟨cur, hcur⟩
    have hlt : ∀ y ∈ ids.val, y.val < P.measures.length := hid2.2
    have hloop := loop1_spec h hp hn hC ids hid3 hlt cur 0#usize false hcur (by simp)
      (by intro hh; simp at hh)
    step with hloop as ⟨cur1, f, hf, hcf, hfix⟩
    step with position_spec (alloc.vec.Vec.deref ids) m as ⟨o, ho⟩
    cases o with
    | none =>
      exfalso
      have : m ∈ ids.val := by
        cases hh : ids.val with
        | nil => rw [hh] at hid1; simp at hid1
        | cons a t => rw [hh] at hid1; simp at hid1; rw [← hid1]; simp
      exact ho m (by simpa using this) rfl
    | some pp =>
      have hpp : ids.val[pp.val]? = some m := by simpa using ho
      simp only [lift, bind_ok]
      step as ⟨w, hw1, hw2⟩
      have hpl : pp.val < cur1.val.length := by
        have := (List.getElem?_eq_some_iff.mp hpp).1
        rw [hcf.1]; exact this
      obtain ⟨v, hv⟩ : ∃ v, cur1.val[pp.val]? = some v :=
        ⟨cur1.val[pp.val], List.getElem?_eq_getElem hpl⟩
      have hiu : cur1.index_usize pp = ok v := by simp [alloc.vec.Vec.index_usize, hv]
      rw [hiu]
      simp only [bind_ok]
      have hcv := hcf.2 pp.val m v hpp hv
      have he : ((Std.Array.empty (Usize × plan.measures.Wide)).to_slice).val = [] := by
        simp [Array.to_slice, Std.Array.empty]
      have hnl : P.measures.length < 2 ^ 32 := by unfold nameLimit at hn; omega
      have hs0 : Small 0 := small_of_le (e := 0) (by simp) (by norm_num)
      have hs1 : Small 1 := small_of_le (e := 0) (by simp) (by norm_num)
      have hse : Small (2 ^ (63 * f)) := small_of_le (e := 63 * f) le_rfl (by omega)
      have hax := wide_dim_axpy_spec ((Std.Array.empty (Usize × plan.measures.Wide)).to_slice)
        (alloc.vec.Vec.deref v) w hp P.measures.length 0 (2 ^ (63 * f)) 1 (by omega)
        (by rw [he]; exact ⟨by simp, by simp⟩) (by simpa using hcv.1) hw1 (by rw [hw2]; simp) hs0
        hs1 hse (by simpa using hse)
      step with hax as ⟨out, ho1, ho2⟩
      refine ⟨ho1.mono ?_, ?_⟩
      · simp only [zero_add, one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · intro m'
        have hm_in : m ∈ ids.val := by
          cases hh : ids.val with
          | nil => rw [hh] at hid1; simp at hid1
          | cons a t => rw [hh] at hid1; simp at hid1; rw [← hid1]; simp
        rw [ho2 m', he, hw2, deref_val, hcv.2 m']
        have := hfix m hm_in
        simp [wval, Program.dim, this]
  · have hl : m ≥ alloc.vec.Vec.len rp.measures := by
      have := meas_len h; scalar_tac
    simp only [hl, ↓reduceIte, spec_ok]
    have hnone : P.measures[m.val]? = none := by
      rw [List.getElem?_eq_none_iff]; omega
    refine ⟨⟨by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new]⟩, ?_⟩
    intro m'
    simp [alloc.vec.Vec.new, wval, Program.dim, dimFuel_none P _ _ hnone]

end Lemma.Link.Meas
