module
public import Proofs.Plan.TypesClone
public import Proofs.CommonRust

/-! Sets of definitions: `contains`, `is_subset` (`TypesContains`, `TypesIsSubset`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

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
  refine PremDecides_of_spec (spec_mono (Tt_contains_slice _ x) fun r hr => hr.trans ?_)
  rw [← hx.1]
  exact (Tt_mem_set hv x).symm

theorem TypesIsSubset_proof : TypesIsSubset := by
  intro a b A B ha hb
  refine PremDecides_of_spec (spec_mono (Tt_is_subset_slice _ _) fun r hr => hr.trans ?_)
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
