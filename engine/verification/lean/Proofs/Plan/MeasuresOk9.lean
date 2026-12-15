module
public import Proofs.Plan.MeasuresOk7
public import Proofs.Plan.MeasuresDimSpec

/-! Package DM: `wide_within` and `dimension_ok` of `engine/src/core/plan/measures.rs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

/-- Every exponent of `l` from `k` on is between `-b` and `b`. -/
def WithinFrom (b : Int) (l : List (Usize × plan.measures.Wide)) (k : Nat) : Prop :=
  ∀ p ∈ l.drop k, -b ≤ wint p.2 ∧ wint p.2 ≤ b

theorem within_step {b : Int} {l : List (Usize × plan.measures.Wide)} {k : Nat}
    {pp : Usize} {hpp : plan.measures.Wide} (hc : k < l.length) (e : l[k] = (pp, hpp)) :
    WithinFrom b l k ↔ (-b ≤ wint hpp ∧ wint hpp ≤ b) ∧ WithinFrom b l (k + 1) := by
  have hdrop : l.drop k = (pp, hpp) :: l.drop (k + 1) := by
    rw [List.drop_eq_getElem_cons hc]; simp [e]
  unfold WithinFrom
  rw [hdrop]
  simp

theorem wide_within_loop_spec (hp : Lemma.Ir.Platform64) (d : Slice (Usize × plan.measures.Wide))
    (bound : I64) (hb : 0 ≤ bound.val)
    (ha : ∀ p ∈ d.val, Natural.Wf p.2.magnitude)
    (hs : ∀ p ∈ d.val, Small (Natural.value p.2.magnitude)) :
    plan.measures.wide_within_loop d bound true 0#usize ⦃ r =>
      r = true ↔ WithinFrom bound.val d.val 0 ⦄ := by
  unfold plan.measures.wide_within_loop
  have hbm : bound.val < 2 ^ 63 := by scalar_tac
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => if q.1 = true then d.val.length - q.2.val else 0)
    (inv := fun q => q.2.val ≤ d.val.length ∧
      ((q.1 = true ∧ WithinFrom bound.val d.val q.2.val) ↔ WithinFrom bound.val d.val 0))
  · rintro ⟨ok1, k⟩ ⟨hk, hf⟩
    simp only at hk hf
    unfold plan.measures.wide_within_loop.body
    by_cases hok : ok1 = true
    · simp only [hok, ite_true]
      by_cases hc : k.val < d.val.length
      · have hc' : k < Slice.len d := by scalar_tac
        simp only [hc', ite_true]
        step as ⟨pp, hpp, hpe⟩
        have e1 : d.val[k.val] = (pp, hpp) := hpe.symm
        have hmem : (pp, hpp) ∈ d.val := by rw [← e1]; exact List.getElem_mem _
        step with wide_to_i64_spec hp hpp (ha _ hmem) (hs _ hmem) as ⟨o, ho⟩
        have hst := within_step (b := bound.val) hc e1
        cases o with
        | none =>
          simp only
          step as ⟨i3, hi3⟩
          refine ⟨by omega, ?_, by simp; omega⟩
          constructor
          · rintro ⟨h, -⟩; exact absurd h (by simp)
          · intro hw
            exfalso
            apply ho
            have := (hst.mp (hf.mpr hw |>.2)).1
            omega
        | some x =>
          simp only
          step as ⟨i2, hi2⟩
          have hi2v : i2.val = -bound.val := by scalar_tac
          have hx : x.val = wint hpp := ho
          by_cases hlo : i2 ≤ x
          · simp only [hlo, ite_true]
            step as ⟨i3, hi3⟩
            refine ⟨by omega, ?_, by split_ifs <;> omega⟩
            have hlo' : -bound.val ≤ x.val := by scalar_tac
            have hi3' : i3.val = k.val + 1 := by scalar_tac
            rw [hi3']
            have hdec : (decide (x ≤ bound) = true) ↔ x.val ≤ bound.val := by simp [IScalar.le_equiv]
            constructor
            · rintro ⟨h1, h2⟩
              exact hf.mp ⟨hok, hst.mpr ⟨⟨by omega, by have := hdec.mp h1; omega⟩, h2⟩⟩
            · intro hw
              have h3 := hst.mp (hf.mpr hw).2
              exact ⟨hdec.mpr (by omega), h3.2⟩
          · simp only [hlo, ite_false]
            step as ⟨i3, hi3⟩
            refine ⟨by omega, ?_, by simp; omega⟩
            have hlo' : x.val < -bound.val := by scalar_tac
            constructor
            · rintro ⟨h, -⟩; exact absurd h (by simp)
            · intro hw
              exfalso
              have := (hst.mp (hf.mpr hw).2).1
              omega
      · have hk' : k.val = d.val.length := by omega
        have hc' : ¬ k < Slice.len d := by scalar_tac
        simp only [hc', ite_false, spec_ok]
        constructor
        · intro _
          refine hf.mp ⟨hok, ?_⟩
          unfold WithinFrom; rw [hk']; simp
        · intro _; trivial
    · have : ok1 = false := by simpa using hok
      subst this
      simp only [Bool.false_eq_true, ite_false, spec_ok]
      constructor
      · intro h; exact absurd h (by simp)
      · intro hw; exact absurd (hf.mpr hw).1 (by simp)
  · refine ⟨by simp, ?_⟩
    unfold WithinFrom
    simp

theorem wval_zero_of_not_key {w : List (Usize × plan.measures.Wide)} {m : Nat}
    (h : ∀ p ∈ w, p.1.val ≠ m) : wval w m = 0 := by
  unfold wval
  have : w.filter (fun p => p.1.val == m) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simpa using h p hp
  rw [this]; simp

theorem within_iff_dim {P : Program} {w : alloc.vec.Vec (Usize × plan.measures.Wide)}
    {i : Nat} (hw1 : WDimOk P.measures.length (2 ^ (63 * P.measures.length)) w.val)
    (hw2 : ∀ m', wval w.val m' = P.dim i m') :
    WithinFrom ((1024#i64).val) w.val 0 ↔ ∀ m, ((P.dim i) m).natAbs ≤ 1024 := by
  have h1024 : ((1024#i64).val) = 1024 := by scalar_tac
  unfold WithinFrom
  rw [h1024]
  simp only [List.drop_zero]
  constructor
  · intro h m
    by_cases hk : ∃ p ∈ w.val, p.1.val = m
    · obtain ⟨p, hp, rfl⟩ := hk
      rw [← hw2, wval_key hw1.1 hp]
      have := h p hp
      omega
    · push Not at hk
      rw [← hw2, wval_zero_of_not_key hk]; simp
  · intro h p hp
    have e1 := wval_key hw1.1 hp
    have e2 := hw2 p.1.val
    rw [e1] at e2
    have := h p.1.val
    rw [← e2] at this
    omega

theorem dimension_ok_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hP : P.Representable) (i : Usize) :
    plan.measures.dimension_ok rp i ⦃ b =>
      b = true ↔ (P.dim i.val ≠ 0 ∧ ∀ m, ((P.dim i.val) m).natAbs ≤ 1024) ⦄ := by
  obtain ⟨hp, hn, hC⟩ := rep_parts hP
  unfold plan.measures.dimension_ok
  step with dim_wide_proof h hp hn hC i as ⟨w, hw1, hw2⟩
  step as ⟨be, hbe0⟩
  have hbe : be = true ↔ w.val.length = 0 := by simpa using Iff.of_eq hbe0
  have hdim : P.dim i.val ≠ 0 ↔ ¬ be = true := by
    rw [hbe]
    constructor
    · intro hd hz
      apply hd
      apply Finsupp.ext
      intro m'
      rw [← hw2 m']
      have : w.val = [] := List.length_eq_zero_iff.mp hz
      simp [this, wval]
    · intro hz hd
      apply hz
      by_contra hne
      obtain ⟨p, hp0⟩ : ∃ p, p ∈ w.val := List.exists_mem_of_length_pos (by omega)
      have e1 := wval_key hw1.1 hp0
      have e2 := hw2 p.1.val
      rw [hd] at e2
      simp at e2
      exact (hw1.2 p hp0).2.2.1 (by rw [← e1, e2])
  by_cases hb : be = true
  · simp only [hb, ↓reduceIte, spec_ok]
    constructor
    · intro hh; simp at hh
    · rintro ⟨hd, -⟩; exact absurd hb (hdim.mp hd)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hs : ∀ p ∈ (alloc.vec.Vec.deref w).val, Small (Natural.value p.2.magnitude) := by
      intro p hpm; exact small_wide hn hw1 p (by simpa using hpm)
    have hsp := wide_within_loop_spec hp (alloc.vec.Vec.deref w) 1024#i64 (by scalar_tac)
      (by intro p hpm; exact (hw1.2 p (by simpa using hpm)).2.1) hs
    unfold plan.measures.wide_within
    refine spec_mono hsp ?_
    intro r hr
    simp only [deref_val] at hr
    rw [hr, within_iff_dim hw1 hw2]
    constructor
    · intro hh; exact ⟨hdim.mpr hb, hh⟩
    · rintro ⟨-, hh⟩; exact hh

end Lemma.Link.Meas
