module
public import Proofs.Plan.TypesClone

/-! Package PT-T: sets of definitions: `contains`, `is_subset` (`TypesContains`, `TypesIsSubset`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_contains_slice (s : Slice Usize) (x : Usize) :
    plan.types.contains s x ⦃ r => r = true ↔ x ∈ s.val ⦄ := by
  unfold plan.types.contains plan.types.contains_loop plan.types.contains_loop.body
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => s.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ s.val.length ∧
      (q.1 = true ↔ ∃ i, i < q.2.val ∧ s.val[i]? = some x))
  · rintro ⟨found, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    split_ifs with hf hl
    · simp only [spec_ok]
      obtain ⟨j, hj, hjx⟩ := h.mp hf
      exact ⟨fun _ => List.mem_of_getElem? hjx, fun _ => hf⟩
    · have hs : i.val < s.val.length := hl
      step as ⟨y, hy⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi']
      have hnf : ¬ ∃ j, j < i.val ∧ s.val[j]? = some x := fun hh => hf (h.mpr hh)
      constructor
      · intro hd
        have hyx : y = x := by simpa using hd
        exact ⟨i.val, by omega, by rw [List.getElem?_eq_getElem hs, ← hy, hyx]⟩
      · rintro ⟨j, hj, hjx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact absurd ⟨j, hlt, hjx⟩ hnf
        · subst heq
          rw [List.getElem?_eq_getElem hs] at hjx
          have : y = x := by rw [hy]; exact Option.some.inj hjx
          simpa using this
    · simp only [spec_ok]
      have : i.val = s.val.length := by scalar_tac
      rw [this] at h
      constructor
      · intro hx; exact absurd hx hf
      · intro hx
        obtain ⟨j, hj⟩ := List.getElem_of_mem hx
        exact absurd (h.mpr ⟨j, hj.1, by rw [List.getElem?_eq_getElem hj.1, hj.2]⟩) hf
  · simp

theorem Tt_is_subset_slice (a b : Slice Usize) :
    plan.types.is_subset a b ⦃ r => r = true ↔ ∀ y ∈ a.val, y ∈ b.val ⦄ := by
  unfold plan.types.is_subset plan.types.is_subset_loop
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => a.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.val.length ∧
      (q.1 = true ↔ ∀ k (hk : k < q.2.val) (hk' : k < a.val.length), a.val[k] ∈ b.val))
  · rintro ⟨all, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    unfold plan.types.is_subset_loop.body
    dsimp only
    split_ifs with hall hl
    · have hs : i.val < a.val.length := by have := Slice.len_val a; scalar_tac
      step as ⟨y, hy⟩
      step with Tt_contains_slice b y as ⟨all1, hall1⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi']
      constructor
      · intro h1 k hk hk'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · exact (h.mp hall) k hlt hk'
        · subst heq
          have : a.val[i.val] = y := by rw [hy]
          rw [this]; exact hall1.mp h1
      · intro h1
        apply hall1.mpr
        have : a.val[i.val] = y := by rw [hy]
        rw [← this]; exact h1 i.val (by omega) hs
    · simp only [spec_ok]
      have : i.val = a.val.length := by have := Slice.len_val a; scalar_tac
      rw [this] at h
      constructor
      · intro hx y hy
        obtain ⟨j, hj⟩ := List.getElem_of_mem hy
        rw [← hj.2]; exact (h.mp hall) j hj.1 hj.1
      · intro hx
        apply h.mpr
        intro k _ hk'
        exact hx _ (List.getElem_mem hk')
    · simp only [spec_ok]
      constructor
      · intro hx; exact absurd hx hall
      · intro hx
        exfalso; apply hall
        apply h.mpr
        intro k _ hk'
        exact hx _ (List.getElem_mem hk')
  · refine ⟨by simp, ?_⟩
    simp

theorem Tt_mem_set {v : alloc.vec.Vec Usize} {S : Finset Nat} (hv : SetRep v S) (x : Usize) :
    x.val ∈ S ↔ x ∈ (alloc.vec.Vec.deref v).val := by
  rw [hv.2.2]
  simp only [ids, List.mem_toFinset, List.mem_map, alloc.vec.Vec.deref, Slice.from_val]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [UScalar.eq_of_val_eq hyx] at hy
    exact hy
  · intro hx; exact ⟨x, hx, rfl⟩

theorem TypesContains_proof : TypesContains := by
  intro v S x n hv hx
  refine Tt_decides (spec_mono (Tt_contains_slice _ x) fun r hr => hr.trans ?_)
  rw [← hx.1]
  exact (Tt_mem_set hv x).symm

theorem TypesIsSubset_proof : TypesIsSubset := by
  intro a b A B ha hb
  refine Tt_decides (spec_mono (Tt_is_subset_slice _ _) fun r hr => hr.trans ?_)
  constructor
  · intro h x hx
    have : x ∈ ids a → x ∈ ids b := by
      intro hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨y, by simpa [alloc.vec.Vec.deref] using h y (by simpa [alloc.vec.Vec.deref] using hy), rfl⟩
    rw [ha.2.2, hb.2.2] at *
    simp only [List.mem_toFinset] at *
    exact this hx
  · intro h y hy
    have hy' : y.val ∈ A := (Tt_mem_set ha y).mpr hy
    exact (Tt_mem_set hb y).mp (h hy')

end Lemma.Link
