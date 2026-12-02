module
public import Proofs.Steps.GivenCells
public import Proofs.Steps.ListsSrcFun
public import Proofs.Steps.ListsWf

/-! Package S1: the loops of `core/src/eval/outcomes.rs` that read lists of ids: `has`, `dedup`,
`some_source_with_finality`, `sources_with_finality`, `all_sources`, `strict`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- A specification of a computation says that it ends with a result that the post holds of. -/
theorem s1_spec_exists {α : Type} {x : Result α} {p : α → Prop} (h : x ⦃ r => p r ⦄) :
    ∃ r, x = ok r ∧ p r := by
  cases x with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis i k => exact ((spec_vis (p := fun r => p r) i k).mp h).elim
  | div => simp at h

theorem s1_spec_of_exists {α : Type} {x : Result α} {p : α → Prop} {r : α} (hx : x = ok r)
    (hp : p r) : x ⦃ r => p r ⦄ := by
  subst hx; simpa using hp

theorem s1_deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem s1_has_loop (ids : Slice Usize) (id : Usize) (found : Bool) (i : Usize)
    (hi : i.val ≤ ids.val.length) :
    eval.outcomes.has_loop ids id found i
      ⦃ r => (r = true ↔ found = true ∨ id ∈ ids.val.drop i.val) ⦄ := by
  unfold eval.outcomes.has_loop
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => ids.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ids.val.length ∧
      ((q.1 = true ∨ id ∈ ids.val.drop q.2.val) ↔ (found = true ∨ id ∈ ids.val.drop i.val)))
  · rintro ⟨f, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.outcomes.has_loop.body
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : j < Slice.len ids
      · have hlt' : j.val < ids.val.length := by have := Slice.len_val ids; scalar_tac
        simp only [hlt, ↓reduceIte]
        step as ⟨x, hx⟩
        step as ⟨j', hj'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hj']
        have hd : ids.val.drop j.val = x :: ids.val.drop (j.val + 1) := by
          rw [List.drop_eq_getElem_cons hlt', hx]
        have hq' : id ∈ x :: ids.val.drop (j.val + 1) ↔
            (found = true ∨ id ∈ ids.val.drop i.val) := by
          rw [hd] at hq; simpa using hq
        simp only [decide_eq_true_eq]
        rw [← hq']
        simp [List.mem_cons, eq_comm]
      · simp only [hlt, ↓reduceIte, spec_ok]
        have : j.val = ids.val.length := by have := Slice.len_val ids; scalar_tac
        rw [this] at hq
        constructor
        · intro h; simp at h
        · intro h
          exact absurd (hq.mpr h) (by simp)
    · simp only [↓reduceIte, spec_ok]
      exact ⟨fun _ => hq.mp (Or.inl rfl), fun _ => trivial⟩
  · exact ⟨hi, Iff.rfl⟩

theorem s1_has (ids : Slice Usize) (id : Usize) :
    eval.outcomes.has ids id ⦃ r => (r = true ↔ id ∈ ids.val) ⦄ := by
  unfold eval.outcomes.has
  have := s1_has_loop ids id false 0#usize (by simp)
  exact spec_mono this (fun r hr => by simpa using hr)

/-- A new id is kept when it is not there. -/
def S1Keep (acc : List Usize) (x : Usize) : List Usize := if x ∈ acc then acc else acc ++ [x]

theorem s1_dedup_loop (sources : Slice Usize) (kept : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ sources.val.length) (hk : kept.val.length ≤ i.val) :
    eval.outcomes.dedup_loop sources kept i
      ⦃ r => r.val = (sources.val.drop i.val).foldl S1Keep kept.val ⦄ := by
  unfold eval.outcomes.dedup_loop
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec Usize × Usize) =>
      sources.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ sources.val.length ∧ q.1.val.length ≤ q.2.val ∧
      (sources.val.drop q.2.val).foldl S1Keep q.1.val =
        (sources.val.drop i.val).foldl S1Keep kept.val)
  · rintro ⟨kp, j⟩ ⟨hj, hl, hq⟩
    simp only at hj hl hq ⊢
    unfold eval.outcomes.dedup_loop.body
    by_cases hlt : j < Slice.len sources
    · have hlt' : j.val < sources.val.length := by have := Slice.len_val sources; scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨x, hx⟩
      have hd : sources.val.drop j.val = x :: sources.val.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt', hx]
      step with s1_has as ⟨b, hb⟩
      have hlen : kp.val.length < Usize.max := by
        have := Slice.len_val sources
        have : sources.val.length ≤ Usize.max := by scalar_tac
        omega
      by_cases hbb : b = true
      · simp only [hbb, ↓reduceIte, bind_ok]
        step as ⟨j', hj'⟩
        refine ⟨by scalar_tac, by omega, ?_, by scalar_tac⟩
        rw [hj', ← hq, hd, List.foldl_cons]
        have : x ∈ kp.val := by simpa [s1_deref_val] using hb.mp hbb
        simp [S1Keep, this]
      · simp only [hbb, Bool.false_eq_true, ↓reduceIte]
        step as ⟨kp', hkp'⟩
        step as ⟨j', hj'⟩
        refine ⟨by scalar_tac, by rw [hkp']; simp; omega, ?_, by scalar_tac⟩
        rw [hj', ← hq, hd, List.foldl_cons]
        have : x ∉ kp.val := fun h => hbb (hb.mpr (by simpa [s1_deref_val] using h))
        simp [S1Keep, this, hkp']
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = sources.val.length := by have := Slice.len_val sources; scalar_tac
      rw [← hq, this]; simp
  · exact ⟨hi, hk, rfl⟩

end Lemma.Link
