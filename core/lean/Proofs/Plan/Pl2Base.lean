module
public import Specification.Link.Plan
public import Proofs.Plan.BoundRep

/-! Facts about indexing, saturation and sums that the proofs of the frames, the bound, the sizes,
the lengths and the reports use. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

theorem slice_at {T : Type} {s : Slice T} (i : Usize) {x : T} (h : s.val[i.val]? = some x) :
    Slice.index_usize s i = ok x := by
  simp [Slice.index_usize, h]

theorem vec_idx {T : Type} {v : alloc.vec.Vec T} (i : Usize) {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index_usize v i = ok x := by
  simp [alloc.vec.Vec.index_usize, h]

theorem vec_idx_mut {T : Type} {v : alloc.vec.Vec T} (i : Usize) {x : T}
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index_mut_usize v i = ok (x, v.set i) := by
  simp [alloc.vec.Vec.index_mut_usize, vec_idx i h]

theorem vec_len_lt {T : Type} (v : alloc.vec.Vec T) (j : Usize) :
    (j < alloc.vec.Vec.len v) ↔ j.val < v.val.length := by
  have := alloc.vec.Vec.len_val v
  constructor <;> intro h <;> scalar_tac

theorem slice_len_lt {T : Type} (v : Slice T) (j : Usize) :
    (j < Slice.len v) ↔ j.val < v.val.length := by
  have : (Slice.len v).val = v.val.length := rfl
  constructor <;> intro h <;> scalar_tac

theorem take_succ_sum {α : Type} (g : α → Nat) (ls : List α) (j : Nat) (x : α)
    (h : ls[j]? = some x) :
    ((ls.take (j + 1)).map g).sum = ((ls.take j).map g).sum + g x := by
  rw [List.take_add_one, h]
  simp

theorem take_succ_filter {α : Type} (p : α → Bool) (ls : List α) (j : Nat) (x : α)
    (h : ls[j]? = some x) :
    ((ls.take (j + 1)).filter p).length = ((ls.take j).filter p).length + if p x then 1 else 0 := by
  rw [List.take_add_one, h]
  simp [List.filter_append]
  by_cases hp : p x = true <;> simp [hp]

theorem clamp_add_cap' (S a : Nat) : min (min S planCap + a) planCap = min (S + a) planCap := by
  omega

theorem clamp_mul_cap (F R : Nat) : min (min F planCap * R) planCap = min (F * R) planCap := by
  by_cases hF : F ≤ planCap
  · rw [min_eq_left hF]
  · have hF' : planCap < F := by omega
    rw [min_eq_right (by omega : planCap ≤ F)]
    rcases Nat.eq_zero_or_pos R with hR | hR
    · simp [hR]
    · have h1 : planCap ≤ planCap * R := Nat.le_mul_of_pos_right _ hR
      have h2 : planCap ≤ F * R := (by omega : planCap ≤ F).trans (Nat.le_mul_of_pos_right _ hR)
      omega

theorem natMin_eq (a b : Nat) : Nat.min a b = min a b := rfl

theorem planCap_pos : 0 < planCap := by unfold planCap; omega

theorem usize_lt_cap (x : Usize) : x.val < planCap := by
  have h1 := x.hBounds
  have h2 : UScalarTy.Usize.numBits ≤ 64 := by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  have h3 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) h2
  have h4 : 2 ^ 64 < planCap := by unfold planCap; exact Nat.pow_lt_pow_right (by omega) (by omega)
  omega

theorem usize_le_cap (x : Usize) : x.val ≤ planCap := (usize_lt_cap x).le

end Lemma.Link

namespace Lemma.Link

/-- The frames that an occurrence adds: its own and those of its scope (`Fv` is the scope's), with
the sum saturated. -/
theorem here_ex (o : plan.occurrences.Occurrence) (x : Expr × Nat × Bool × Ann) (F : Nat)
    (Fv : U128) (hr2 : o.frames.val = min x.2.1 planCap) (hFv : Fv.val = min F planCap) :
    ∃ here : U128, plan.bound.sat_add o.frames Fv = ok here ∧ here.val ≤ planCap ∧
      ∀ S, min (min S planCap + here.val) planCap = min (S + occFrames F x) planCap := by
  obtain ⟨here, hh, hv⟩ := Lemma.Proofs.spec_imp_exists (sat_add_spec o.frames Fv (by omega))
  refine ⟨here, hh, by omega, ?_⟩
  intro S
  rw [hv, hr2, hFv]
  simp only [occFrames]
  omega

theorem pl2_usize_max_64 (hp : Lemma.Ir.Platform64) : Usize.max = 2 ^ 64 - 1 := by
  have h : System.Platform.numBits = 64 := hp
  have h2 : UScalarTy.Usize.numBits = 64 := h
  simp [Usize.max, Usize.numBits, h2]

theorem zipIdx_map_range {α β : Type} (defs : List α) (G : α → Nat → β) (z : β) :
    (defs.zipIdx).map (fun p => G p.1 p.2) =
      (List.range defs.length).map (fun q => (defs[q]?).elim z (fun D => G D q)) := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < defs.length <;> simp [h]

end Lemma.Link
