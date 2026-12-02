module
public import Proofs.Steps.PureHas
public import Proofs.Steps.SimpleBase

/-! Package S1: the loops over the sources and the outcomes of `core/src/eval/outcomes.rs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem s1_copy_ids (a : Slice Usize) : eval.copies.copy_ids a ⦃ r => r.val = a.val ⦄ := by
  unfold eval.copies.copy_ids
  exact s1_copy_ids_loop a (alloc.vec.Vec.new Usize) 0#usize (by simp) (by simp [alloc.vec.Vec.new])

theorem s1_some_source_loop (heap : eval.heap.Heap) (sources : Slice Usize) (fin : Bool)
    (P : Usize → Bool) (hP : ∀ x ∈ sources.val, eval.outcomes.is_final heap x = ok (P x))
    (found : Bool) (i : Usize) (hi : i.val ≤ sources.val.length) :
    eval.outcomes.some_source_with_finality_loop heap sources fin found i
      ⦃ r => (r = true ↔ found = true ∨ ∃ x ∈ sources.val.drop i.val, P x = fin) ⦄ := by
  unfold eval.outcomes.some_source_with_finality_loop
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => sources.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ sources.val.length ∧
      ((q.1 = true ∨ ∃ x ∈ sources.val.drop q.2.val, P x = fin) ↔
        (found = true ∨ ∃ x ∈ sources.val.drop i.val, P x = fin)))
  · rintro ⟨f, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.outcomes.some_source_with_finality_loop.body
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : j < Slice.len sources
      · have hlt' : j.val < sources.val.length := by have := Slice.len_val sources; scalar_tac
        simp only [hlt, ↓reduceIte]
        step as ⟨x, hx⟩
        have hxm : x ∈ sources.val := by rw [hx]; exact List.getElem_mem hlt'
        rw [hP x hxm]
        simp only [bind_ok]
        step as ⟨j', hj'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have hd : sources.val.drop j.val = x :: sources.val.drop (j.val + 1) := by
          rw [List.drop_eq_getElem_cons hlt', hx]
        rw [hj']
        have hq' : (∃ y ∈ x :: sources.val.drop (j.val + 1), P y = fin) ↔
            (found = true ∨ ∃ y ∈ sources.val.drop i.val, P y = fin) := by
          rw [hd] at hq; simpa using hq
        rw [← hq']
        simp only [decide_eq_true_eq, List.mem_cons, exists_eq_or_imp]
      · simp only [hlt, ↓reduceIte, spec_ok]
        have : j.val = sources.val.length := by have := Slice.len_val sources; scalar_tac
        rw [this] at hq
        constructor
        · intro h; simp at h
        · intro h
          have := hq.mpr h
          simp at this
    · simp only [↓reduceIte, spec_ok]
      exact ⟨fun _ => hq.mp (Or.inl rfl), fun _ => trivial⟩
  · exact ⟨hi, Iff.rfl⟩

theorem s1_with_finality_loop (heap : eval.heap.Heap) (sources : Slice Usize) (fin : Bool)
    (P : Usize → Bool) (hP : ∀ x ∈ sources.val, eval.outcomes.is_final heap x = ok (P x))
    (kept : alloc.vec.Vec Usize) (i : Usize) (hi : i.val ≤ sources.val.length)
    (hk : kept.val.length ≤ i.val) :
    eval.outcomes.sources_with_finality_loop heap sources fin kept i
      ⦃ r => r.val = kept.val ++ (sources.val.drop i.val).filter (fun x => decide (P x = fin)) ⦄ := by
  unfold eval.outcomes.sources_with_finality_loop
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec Usize × Usize) =>
      sources.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ sources.val.length ∧ q.1.val.length ≤ q.2.val ∧
      q.1.val ++ (sources.val.drop q.2.val).filter (fun x => decide (P x = fin)) =
        kept.val ++ (sources.val.drop i.val).filter (fun x => decide (P x = fin)))
  · rintro ⟨kp, j⟩ ⟨hj, hl, hq⟩
    simp only at hj hl hq ⊢
    unfold eval.outcomes.sources_with_finality_loop.body
    by_cases hlt : j < Slice.len sources
    · have hlt' : j.val < sources.val.length := by have := Slice.len_val sources; scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨x, hx⟩
      have hxm : x ∈ sources.val := by rw [hx]; exact List.getElem_mem hlt'
      rw [hP x hxm]
      simp only [bind_ok]
      have hd : sources.val.drop j.val = x :: sources.val.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt', hx]
      have hlen : kp.val.length < Usize.max := by
        have := Slice.len_val sources
        have : sources.val.length ≤ Usize.max := by scalar_tac
        omega
      by_cases hb : P x = fin
      · simp only [hb, ↓reduceIte]
        step as ⟨kp', hkp'⟩
        step as ⟨j', hj'⟩
        refine ⟨by scalar_tac, by rw [hkp']; simp; omega, ?_, by scalar_tac⟩
        rw [hj', hkp']
        rw [← hq, hd, List.filter_cons_of_pos (by simpa using hb)]
        simp
      · simp only [hb, ↓reduceIte]
        step as ⟨j', hj'⟩
        refine ⟨by scalar_tac, by omega, ?_, by scalar_tac⟩
        rw [hj']
        rw [← hq, hd, List.filter_cons_of_neg (by simpa using hb)]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = sources.val.length := by have := Slice.len_val sources; scalar_tac
      rw [← hq, this]; simp
  · exact ⟨hi, hk, rfl⟩

/-- Whether a Rust outcome is a value. -/
def S1IsVal : eval.outcome.Outcome → Bool
  | .Val _ => true
  | .Violation _ => false

/-- The value of a Rust outcome, if it is one. -/
def S1ValOf : eval.outcome.Outcome → Option Usize
  | .Val v => some v
  | .Violation _ => none

theorem s1_all_val_loop (os : Slice eval.outcome.Outcome) (all : Bool) (i : Usize)
    (hi : i.val ≤ os.val.length) :
    eval.outcomes.all_val_loop os all i
      ⦃ r => (r = true ↔ all = true ∧ ∀ o ∈ os.val.drop i.val, S1IsVal o = true) ⦄ := by
  unfold eval.outcomes.all_val_loop
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => os.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ os.val.length ∧
      ((q.1 = true ∧ ∀ o ∈ os.val.drop q.2.val, S1IsVal o = true) ↔
        (all = true ∧ ∀ o ∈ os.val.drop i.val, S1IsVal o = true)))
  · rintro ⟨f, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.outcomes.all_val_loop.body
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · intro h; simp at h
      · intro h
        have := hq.mpr h
        simp at this
    · simp only [↓reduceIte]
      by_cases hlt : j < Slice.len os
      · have hlt' : j.val < os.val.length := by have := Slice.len_val os; scalar_tac
        simp only [hlt, ↓reduceIte]
        step as ⟨x, hx⟩
        have hd : os.val.drop j.val = x :: os.val.drop (j.val + 1) := by
          rw [List.drop_eq_getElem_cons hlt', hx]
        have hv : eval.outcomes.is_val x = ok (S1IsVal x) := by
          cases x <;> simp [eval.outcomes.is_val, S1IsVal]
        rw [hv]
        simp only [bind_ok]
        step as ⟨j', hj'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hj']
        rw [hd] at hq
        rw [← hq]
        simp
      · simp only [hlt, ↓reduceIte, spec_ok]
        have : j.val = os.val.length := by have := Slice.len_val os; scalar_tac
        rw [this] at hq
        simpa using hq.symm
  · exact ⟨hi, Iff.rfl⟩

theorem s1_all_val (os : Slice eval.outcome.Outcome) :
    eval.outcomes.all_val os ⦃ r => (r = true ↔ ∀ o ∈ os.val, S1IsVal o = true) ⦄ := by
  unfold eval.outcomes.all_val
  have := s1_all_val_loop os true 0#usize (by simp)
  exact spec_mono this (fun r hr => by simpa using hr)

theorem s1_strict_loop (os : Slice eval.outcome.Outcome) (values : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ os.val.length) (hk : values.val.length ≤ i.val)
    (hall : ∀ o ∈ os.val.drop i.val, S1IsVal o = true) :
    eval.outcomes.strict_loop os values i
      ⦃ r => r.val = values.val ++ (os.val.drop i.val).filterMap S1ValOf ⦄ := by
  unfold eval.outcomes.strict_loop
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec Usize × Usize) =>
      os.val.length - q.2.val)
    (inv := fun q => i.val ≤ q.2.val ∧ q.2.val ≤ os.val.length ∧ q.1.val.length ≤ q.2.val ∧
      q.1.val ++ (os.val.drop q.2.val).filterMap S1ValOf =
        values.val ++ (os.val.drop i.val).filterMap S1ValOf)
  · rintro ⟨kp, j⟩ ⟨hij, hj, hl, hq⟩
    simp only at hij hj hl hq ⊢
    unfold eval.outcomes.strict_loop.body
    by_cases hlt : j < Slice.len os
    · have hlt' : j.val < os.val.length := by have := Slice.len_val os; scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨x, hx⟩
      have hd : os.val.drop j.val = x :: os.val.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt', hx]
      have hxd : x ∈ os.val.drop i.val := by
        have : x ∈ os.val.drop j.val := by rw [hd]; simp
        have hsub : os.val.drop j.val = (os.val.drop i.val).drop (j.val - i.val) := by
          rw [List.drop_drop]; congr 1; omega
        rw [hsub] at this
        exact List.mem_of_mem_drop this
      have hxv := hall x hxd
      cases x with
      | Violation s => simp [S1IsVal] at hxv
      | Val v =>
        have hlen : kp.val.length < Usize.max := by
          have := Slice.len_val os
          have : os.val.length ≤ Usize.max := by scalar_tac
          omega
        step as ⟨kp', hkp'⟩
        step as ⟨j', hj'⟩
        refine ⟨by scalar_tac, by scalar_tac, by rw [hkp']; simp; omega, ?_, by scalar_tac⟩
        rw [hj', hkp', ← hq, hd]
        simp [S1ValOf]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = os.val.length := by have := Slice.len_val os; scalar_tac
      rw [← hq, this]; simp
  · exact ⟨le_refl _, hi, hk, rfl⟩

end Lemma.Link
