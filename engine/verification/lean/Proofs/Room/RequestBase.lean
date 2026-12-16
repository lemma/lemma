module
public import Proofs.Room.RunRates
public import Proofs.Room.Q52Query
public import Proofs.Plan.PremisesInstance

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Ir.Room Lemma.Machine Lemma.Proofs

namespace Lemma.Link.RoomQ

/-- The measured execution rates and the actual per-member retention are
separate charges. The root frames are present before the first step. -/
theorem isolated_base_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence)}
    {P : Program} {A : Annotations} {N : Nat} {D : Definition}
    (hp : ProgramRep rp P) (hd : P.definitions[P.root]? = some D)
    (initial cost : U64) {shape lists bound kept : U128} {perMember : Nat}
    (hs : shape.val ≤ largest) (hl : lists.val ≤ longest)
    (hscan : plan.room.run_bounds rp ra occs = ok (shape, lists))
    (hb : bound.val = cl (P.bound A N)) (hkeep : kept.val = cl perMember) :
    plan.room.total_and_explanation rp ra occs bound initial cost kept ⦃ r =>
      r.val = cl (requestBase P A N (initial.val + D.members.length) cost.val shape.val lists.val 0 +
        D.members.length * perMember) ⦄ := by
  have h1 : (1#u128 : U128).val = cl 1 := lit_cl 1 _ rfl (by unfold planCap; omega)
  have h2 : (2#u128 : U128).val = cl 2 := lit_cl 2 _ rfl (by unfold planCap; omega)
  have h3 : (3#u128 : U128).val = cl 3 := lit_cl 3 _ rfl (by unfold planCap; omega)
  have h4 : (4#u128 : U128).val = cl 4 := lit_cl 4 _ rfl (by unfold planCap; omega)
  have h16 : (16#u128 : U128).val = cl 16 := lit_cl 16 _ rfl (by unfold planCap; omega)
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hp hp.2.2.1 hd
  have hmembers : (UScalar.cast .U128 (alloc.vec.Vec.len rd.members)).val =
      cl D.members.length := by
    rw [cast_usize_u128, ← hdr.1.length_eq]
    exact (cl_of_le (usize_le_cap (alloc.vec.Vec.len rd.members))).symm
  have hs' : shape.val = cl shape.val := (cl_of_le (by unfold largest at hs; unfold planCap; omega)).symm
  have hl' : lists.val = cl lists.val := (cl_of_le (by unfold longest at hl; unfold planCap; omega)).symm
  have hc : (UScalar.cast .U128 cost).val = cl cost.val := by rw [cast_u64_u128, u64_cl]
  have hi : (UScalar.cast .U128 initial).val = cl initial.val := by rw [cast_u64_u128, u64_cl]
  unfold plan.room.total_and_explanation
  rw [hscan]
  simp only [bind_ok, lift, alloc.vec.Vec.index_slice_index, vec_idx rp.root hrd]
  step with shl1_spec 29#i32 29 (by decide) (by omega) (by decide) (by decide) as ⟨i, hi29⟩
  have hi29' : i.val = cl (2 ^ 29) := by rw [hi29, cl_of_le (by unfold planCap; omega)]
  step with sat_mul_cl _ _ _ _ h2 hs' as ⟨i1, hi1⟩
  step with sat_add_cl _ _ _ _ hc hi1 as ⟨i2, hi2⟩
  step with min_cl _ _ _ _ hi29' hi2 as ⟨i3, hi3⟩
  step with sat_add_cl _ _ _ _ h16 hi3 as ⟨push, hpush⟩
  step with max_cl _ _ _ _ hb hl' as ⟨i4, hi4⟩
  step with sat_mul_cl _ _ _ _ h4 hi4 as ⟨i5, hi5⟩
  step with sat_add_cl _ _ _ _ h16 hi5 as ⟨i6, hi6⟩
  step with sat_add_cl _ _ _ _ hi6 hi1 as ⟨stepCost, hstep⟩
  step with sat_add_cl _ _ _ _ hpush hstep as ⟨entry, hentry⟩
  step with sat_add_cl _ _ _ _ h1 hmembers as ⟨roots, hroots⟩
  step with sat_add_cl _ _ _ _ hi hroots as ⟨start, hstart⟩
  step with sat_add_cl _ _ _ _ hentry h3 as ⟨i9, hi9⟩
  step with sat_mul_cl _ _ _ _ hi9 hb as ⟨i10, hi10⟩
  step with sat_add_cl _ _ _ _ hi10 hc as ⟨run, hrun⟩
  step with sat_mul_cl _ _ _ _ hstep hb as ⟨i11, hi11⟩
  step with sat_add_cl _ _ _ _ hi11 hc as ⟨replay, hreplay⟩
  step with sat_mul_cl _ _ _ _ hmembers hkeep as ⟨retained, hretained⟩
  step with sat_add_cl _ _ _ _ hstart hrun as ⟨i12, hi12⟩
  step with sat_add_cl _ _ _ _ hi12 hreplay as ⟨i13, hi13⟩
  refine spec_mono (sat_add_cl _ _ _ _ hi13 hretained) ?_
  intro r charge
  rw [charge]
  simp only [requestBase,Nat.zero_mul,Nat.add_zero,Nat.add_assoc,Nat.add_comm 1 D.members.length]

end Lemma.Link.RoomQ
