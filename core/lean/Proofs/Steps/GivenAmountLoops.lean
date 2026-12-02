module
public import Proofs.Steps.GivenAmountBase

/-! Package F2-C2: the small loops of `reads_amount` and of what it calls: they copy lists. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem ga_loop0_eq : eval.given.reads_amount_loop0_loop0 = eval.given.instance_at_loop0_loop0 := by
  unfold eval.given.instance_at_loop0_loop0 eval.given.reads_amount_loop0_loop0
    eval.given.instance_at_loop0_loop0.body eval.given.reads_amount_loop0_loop0.body
  rfl

theorem ga_loop3_eq : eval.given.amount_sizes_loop1 = eval.given.instance_at_loop0_loop0 := by
  unfold eval.given.instance_at_loop0_loop0 eval.given.amount_sizes_loop1
    eval.given.instance_at_loop0_loop0.body eval.given.amount_sizes_loop1.body
  rfl

theorem ga_places_loop0 (reads r : alloc.vec.Vec eval.outcome.Place)
    (hroom : reads.val.length + r.val.length ≤ Usize.max) :
    eval.given.reads_amount_loop0_loop0 reads r 0#usize ⦃ out => out.val = reads.val ++ r.val ⦄ := by
  rw [ga_loop0_eq]
  have := gv_places_loop reads r 0#usize (by simp) (by simpa using hroom)
  simpa using this

theorem ga_places_loop3 (reads r : alloc.vec.Vec eval.outcome.Place)
    (hroom : reads.val.length + r.val.length ≤ Usize.max) :
    eval.given.amount_sizes_loop1 reads r 0#usize ⦃ out => out.val = reads.val ++ r.val ⦄ := by
  rw [ga_loop3_eq]
  have := gv_places_loop reads r 0#usize (by simp) (by simpa using hroom)
  simpa using this

/-- The names and the exponents of the factors. -/
theorem ga_names_loop (fs : Slice eval.request.ReqFactor)
    (names : alloc.vec.Vec (Usize × Usize)) (exps : alloc.vec.Vec I64) (i : Usize)
    (hi : i.val ≤ fs.val.length)
    (hn : names.val = (fs.val.take i.val).map fun f => (f.measure, f.unit))
    (he : exps.val = (fs.val.take i.val).map fun f => f.exponent) :
    eval.given.amount_sizes_loop0 fs names exps i ⦃ r =>
      r.1.val = fs.val.map (fun f => (f.measure, f.unit)) ∧
        r.2.val = fs.val.map (fun f => f.exponent) ⦄ := by
  unfold eval.given.amount_sizes_loop0 eval.given.amount_sizes_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec I64 × Usize) =>
      fs.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ fs.val.length ∧
      q.1.val = (fs.val.take q.2.2.val).map (fun f => (f.measure, f.unit)) ∧
      q.2.1.val = (fs.val.take q.2.2.val).map (fun f => f.exponent))
  · rintro ⟨nm, ex, j⟩ ⟨hj, hnm, hex⟩
    simp only at hj hnm hex ⊢
    have hlen : fs.val.length ≤ Usize.max := by
      have := Slice.len_val fs
      scalar_tac
    by_cases hlt : j.val < fs.val.length
    · have hcmp : j < Slice.len fs := by
        have := Slice.len_val fs
        scalar_tac
      simp only [hcmp, ↓reduceIte]
      have hx : fs.val[j.val]? = some fs.val[j.val] := List.getElem?_eq_getElem hlt
      have hidx : Slice.index_usize fs j = ok fs.val[j.val] := by
        simp [Slice.index_usize, hx]
      rw [hidx]
      simp only [bind_ok]
      have hnl : nm.val.length < Usize.max := by
        rw [hnm]; simp; omega
      have hel : ex.val.length < Usize.max := by
        rw [hex]; simp; omega
      step as ⟨nm', hnm'⟩
      step as ⟨ex', hex'⟩
      step as ⟨j', hj'⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hnm', hnm, hj', ← List.take_append_getElem hlt, List.map_append]; rfl
      · rw [hex', hex, hj', ← List.take_append_getElem hlt, List.map_append]; rfl
    · have hcmp : ¬ (j < Slice.len fs) := by
        have := Slice.len_val fs
        scalar_tac
      simp only [hcmp, ↓reduceIte, spec_ok]
      have : j.val = fs.val.length := by omega
      rw [hnm, hex, this]
      simp
  · exact ⟨hi, hn, he⟩

theorem ga_names (fs : Slice eval.request.ReqFactor) :
    eval.given.amount_sizes_loop0 fs (alloc.vec.Vec.new (Usize × Usize))
      (alloc.vec.Vec.new I64) 0#usize ⦃ r =>
      r.1.val = fs.val.map (fun f => (f.measure, f.unit)) ∧
        r.2.val = fs.val.map (fun f => f.exponent) ⦄ :=
  ga_names_loop fs _ _ 0#usize (by simp) (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new])

/-- The sizes of the units are appended to the outcomes of the paths. -/
theorem ga_all_loop (osz all : alloc.vec.Vec eval.outcome.Outcome) (k : Usize)
    (hk : k.val ≤ osz.val.length)
    (hroom : all.val.length + (osz.val.length - k.val) ≤ Usize.max) :
    eval.given.amount_sizes_loop2 osz all k ⦃ out => out.val = all.val ++ osz.val.drop k.val ⦄ := by
  unfold eval.given.amount_sizes_loop2 eval.given.amount_sizes_loop2.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.outcome.Outcome × Usize) => osz.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ osz.val.length ∧
      q.1.val.length + (osz.val.length - q.2.val) ≤ Usize.max ∧
      q.1.val ++ osz.val.drop q.2.val = all.val ++ osz.val.drop k.val)
  · rintro ⟨al, j⟩ ⟨hj, hl, he⟩
    simp only at hj hl he ⊢
    by_cases hlt : j.val < osz.val.length
    · have hcmp : j < alloc.vec.Vec.len osz := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte]
      have hx : osz.val[j.val]? = some osz.val[j.val] := List.getElem?_eq_getElem hlt
      rw [gv_index_ok hx]
      simp only [bind_ok]
      step with gv_copy_outcome as ⟨o1, ho1⟩
      have hpush : al.val.length < Usize.max := by omega
      step as ⟨al1, hal1⟩
      step as ⟨j1, hj1⟩
      have hl1 : al1.val.length = al.val.length + 1 := by rw [hal1]; simp
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hal1, ← he, hj1, ho1]
      have : osz.val.drop j.val = osz.val[j.val] :: osz.val.drop (j.val + 1) := by
        exact List.drop_eq_getElem_cons hlt
      rw [this]; simp
    · have hcmp : ¬ (j < alloc.vec.Vec.len osz) := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte, spec_ok]
      have : j.val = osz.val.length := by omega
      rw [← he, this]; simp
  · exact ⟨hk, hroom, rfl⟩

theorem ga_all (osz all : alloc.vec.Vec eval.outcome.Outcome)
    (hroom : all.val.length + osz.val.length ≤ Usize.max) :
    eval.given.amount_sizes_loop2 osz all 0#usize ⦃ out => out.val = all.val ++ osz.val ⦄ := by
  have := ga_all_loop osz all 0#usize (by simp) (by simpa using hroom)
  simpa using this

/-- `measure_exponents`. -/
theorem ga_measure_exponents_loop (fs : Slice eval.request.ReqFactor)
    (v : alloc.vec.Vec (Usize × I64)) (i : Usize) (hi : i.val ≤ fs.val.length)
    (hv : v.val = (fs.val.take i.val).map fun f => (f.measure, f.exponent)) :
    eval.given.measure_exponents_loop fs v i ⦃ r =>
      r.val = fs.val.map (fun f => (f.measure, f.exponent)) ⦄ := by
  unfold eval.given.measure_exponents_loop eval.given.measure_exponents_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × I64) × Usize) => fs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ fs.val.length ∧
      q.1.val = (fs.val.take q.2.val).map (fun f => (f.measure, f.exponent)))
  · rintro ⟨vv, j⟩ ⟨hj, hvv⟩
    simp only at hj hvv ⊢
    have hlen : fs.val.length ≤ Usize.max := by
      have := Slice.len_val fs
      scalar_tac
    by_cases hlt : j.val < fs.val.length
    · have hcmp : j < Slice.len fs := by
        have := Slice.len_val fs
        scalar_tac
      simp only [hcmp, ↓reduceIte]
      have hx : fs.val[j.val]? = some fs.val[j.val] := List.getElem?_eq_getElem hlt
      have hidx : Slice.index_usize fs j = ok fs.val[j.val] := by
        simp [Slice.index_usize, hx]
      rw [hidx]
      simp only [bind_ok]
      have hnl : vv.val.length < Usize.max := by
        rw [hvv]; simp; omega
      step as ⟨v', hv'⟩
      step as ⟨j', hj'⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hv', hvv, hj', ← List.take_append_getElem hlt, List.map_append]; rfl
    · have hcmp : ¬ (j < Slice.len fs) := by
        have := Slice.len_val fs
        scalar_tac
      simp only [hcmp, ↓reduceIte, spec_ok]
      have : j.val = fs.val.length := by omega
      rw [hvv, this]
      simp
  · exact ⟨hi, hv⟩

theorem ga_measure_exponents (fs : Slice eval.request.ReqFactor) :
    eval.given.measure_exponents fs ⦃ r =>
      r.val = fs.val.map (fun f => (f.measure, f.exponent)) ⦄ :=
  ga_measure_exponents_loop fs _ 0#usize (by simp) (by simp [alloc.vec.Vec.new])

/-- `copy_tail`. -/
theorem ga_copy_tail_loop (a : Slice Usize) (copy : alloc.vec.Vec Usize) (i : Usize) (n : Nat)
    (hn : n ≤ i.val) (hi : i.val ≤ a.val.length)
    (hc : copy.val = (a.val.drop n).take (i.val - n)) :
    eval.copies.copy_tail_loop a copy i ⦃ r => r.val = a.val.drop n ⦄ := by
  unfold eval.copies.copy_tail_loop eval.copies.copy_tail_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => a.val.length - q.2.val)
    (inv := fun q => n ≤ q.2.val ∧ q.2.val ≤ a.val.length ∧
      q.1.val = (a.val.drop n).take (q.2.val - n))
  · rintro ⟨cp, j⟩ ⟨hnj, hj, hcp⟩
    simp only at hnj hj hcp ⊢
    have hlen : a.val.length ≤ Usize.max := by
      have := Slice.len_val a
      scalar_tac
    by_cases hlt : j.val < a.val.length
    · have hcmp : j < Slice.len a := by
        have := Slice.len_val a
        scalar_tac
      simp only [hcmp, ↓reduceIte]
      have hx : a.val[j.val]? = some a.val[j.val] := List.getElem?_eq_getElem hlt
      have hidx : Slice.index_usize a j = ok a.val[j.val] := by
        simp [Slice.index_usize, hx]
      rw [hidx]
      simp only [bind_ok]
      have hnl : cp.val.length < Usize.max := by
        rw [hcp]; simp; omega
      step as ⟨cp', hcp'⟩
      step as ⟨j', hj'⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hcp', hcp, hj']
      have h1 : j.val + 1 - n = (j.val - n) + 1 := by omega
      rw [h1, List.take_add_one]
      have h2 : (a.val.drop n)[j.val - n]? = some a.val[j.val] := by
        rw [List.getElem?_drop]
        have : n + (j.val - n) = j.val := by omega
        rw [this, hx]
      rw [h2]; simp
    · have hcmp : ¬ (j < Slice.len a) := by
        have := Slice.len_val a
        scalar_tac
      simp only [hcmp, ↓reduceIte, spec_ok]
      have : j.val = a.val.length := by omega
      rw [hcp, this]
      apply List.take_of_length_le
      simp
  · exact ⟨hn, hi, hc⟩

theorem ga_copy_tail (a : Slice Usize) (n : Usize) (hn : n.val ≤ a.val.length) :
    eval.copies.copy_tail a n ⦃ r => r.val = a.val.drop n.val ⦄ :=
  ga_copy_tail_loop a _ n n.val le_rfl hn (by simp [alloc.vec.Vec.new])

end Lemma.Link
