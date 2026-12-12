module
public import Proofs.Room.Q44RegFrames

/-! `plan::room::regions`, the entries of the region of one root of `dd` (`Room.entR`): the places
of its instances and the products of its occurrences, per frame of the region without the regions
below it (`ent_spec`, `entR_eq`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat)

/-- The entries of the region of one root of `dd`, before the factor `Cm`. -/
noncomputable def entIn (dd : Nat) : Nat :=
  ((List.range P.definitions.length).map fun d =>
    ownFrames P A N dd d * rootPlaces P A d +
      ownFrames P A N dd d * ((occ1 P A N d).map prodW).sum).sum

theorem entR_eq (dd : Nat) : entR P A N dd = Cm * entIn P A N dd := by
  unfold entR entIn
  congr 1
  rw [List.sum_map_add]
  congr 1
  unfold occW
  rw [List.map_flatMap, sum_flatMap']
  congr 1
  apply List.map_congr_left
  intro d _
  exact occD_scale P A N prodW prodW_lin d (ownFrames P A N dd d)

theorem shPost_prods_cap {T : List Occ} {apps : alloc.vec.Vec (Usize × U128)}
    {prods : alloc.vec.Vec U128} (h : ShPost T (apps, prods)) : ∀ x ∈ prods.val, x.val ≤ planCap := by
  obtain ⟨V, -, -, hp⟩ := h
  intro x hx
  have hm : x.val ∈ prods.val.map (·.val) := List.mem_map.mpr ⟨x, hx, rfl⟩
  rw [hp] at hm
  obtain ⟨y, -, hy⟩ := List.mem_map.mp hm
  rw [← hy]
  exact cl_le _

/-- The inner loop of the entries: the products of the shape of `d`, `own[d]` each. -/
theorem ent_inner_spec (shapes : alloc.vec.Vec plan.room.Shape) (own : alloc.vec.Vec U128)
    (d : Usize) (s : plan.room.Shape) (hs : shapes.val[d.val]? = some s) (o : U128)
    (ho : own.val[d.val]? = some o) (hoc : o.val ≤ planCap)
    (hpc : ∀ x ∈ s.prods.val, x.val ≤ planCap) (ent : U128) (E : Nat) (he : ent.val = cl E) :
    plan.room.regions_loop2_loop0_loop0 shapes own ent d 0#usize ⦃ r =>
      r.val = cl (E + o.val * (s.prods.val.map (·.val)).sum) ⦄ := by
  unfold plan.room.regions_loop2_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (q : U128 × Usize) => s.prods.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ s.prods.val.length ∧
      q.1.val = cl (E + o.val * ((s.prods.val.take q.2.val).map (·.val)).sum))
  · rintro ⟨e, i⟩ ⟨hi, hev⟩
    dsimp only at hi hev ⊢
    unfold plan.room.regions_loop2_loop0_loop0.body
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hs]
    simp only [bind_ok]
    by_cases hil : i < alloc.vec.Vec.len s.prods
    · have hil' : i.val < s.prods.val.length := by
        have := alloc.vec.Vec.len_val s.prods; scalar_tac
      simp only [hil, ↓reduceIte]
      rw [vec_idx d ho]
      simp only [bind_ok]
      have hx : s.prods.val[i.val]? = some s.prods.val[i.val] := List.getElem?_eq_getElem hil'
      rw [vec_idx i hx]
      simp only [bind_ok]
      have hxc : s.prods.val[i.val].val = cl s.prods.val[i.val].val :=
        (cl_of_le (hpc _ (List.getElem_mem hil'))).symm
      step with sat_mul_cl o s.prods.val[i.val] o.val s.prods.val[i.val].val
        (cl_of_le hoc).symm hxc as ⟨m, hm⟩
      step with sat_add_cl e m _ _ hev hm as ⟨e1, he1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [he1, hi1, List.take_succ_eq_append_getElem hil', List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [Nat.mul_add, Nat.add_assoc]
    · have hil' : ¬ i.val < s.prods.val.length := by
        have := alloc.vec.Vec.len_val s.prods; scalar_tac
      simp only [hil, ↓reduceIte, spec_ok]
      have hie : i.val = s.prods.val.length := by omega
      rw [hev, hie, List.take_length]
  · refine ⟨by simp, ?_⟩
    simp [he]

/-- The loop of the entries of the region of one root of `dd`. -/
theorem ent_spec (shapes : alloc.vec.Vec plan.room.Shape)
    (rows : alloc.vec.Vec (alloc.vec.Vec Usize)) (places : alloc.vec.Vec U128)
    (hr : Reg0 P A N shapes.val rows.val places.val P.definitions.length) (dd : Nat)
    (own : alloc.vec.Vec U128) (hown : VRep own.val P.definitions.length (ownFrames P A N dd))
    (n : Usize) (hn : n.val = P.definitions.length) :
    plan.room.regions_loop2_loop0 n shapes places own 0#u128 0#usize ⦃ r =>
      r.val = cl (entIn P A N dd) ⦄ := by
  unfold plan.room.regions_loop2_loop0
  apply loop.spec_decr_nat (measure := fun (q : U128 × Usize) => P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧
      q.1.val = cl (((List.range q.2.val).map fun d =>
        ownFrames P A N dd d * rootPlaces P A d +
          ownFrames P A N dd d * ((occ1 P A N d).map prodW).sum).sum))
  · rintro ⟨e, d⟩ ⟨hd, hev⟩
    dsimp only at hd hev ⊢
    unfold plan.room.regions_loop2_loop0.body
    by_cases hdn : d < n
    · have hdn' : d.val < P.definitions.length := by scalar_tac
      simp only [hdn, ↓reduceIte]
      have hol : d.val < own.val.length := by rw [hown.1]; exact hdn'
      have hpl : d.val < places.val.length := by rw [hr.pll]; exact hdn'
      have hsl : d.val < shapes.val.length := by rw [hr.shl]; exact hdn'
      have ho : own.val[d.val]? = some own.val[d.val] := List.getElem?_eq_getElem hol
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx d ho]
      simp only [bind_ok]
      rw [vec_idx d (List.getElem?_eq_getElem hpl)]
      simp only [bind_ok]
      have hov := hown.2 _ hol
      step with sat_mul_cl own.val[d.val] places.val[d.val] _ _ hov (hr.places d.val hdn') as
        ⟨m, hm⟩
      step with sat_add_cl e m _ _ hev hm as ⟨e1, he1⟩
      have hsp := hr.shape d.val hdn'
      step with ent_inner_spec shapes own d shapes.val[d.val] (List.getElem?_eq_getElem hsl)
        own.val[d.val] ho (by rw [hov]; exact cl_le _) (shPost_prods_cap hsp) e1 _ he1 as
        ⟨e2, he2⟩
      step as ⟨d1, hd1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [he2, hd1, sum_range_succ', ← Nat.add_assoc]
      apply cl_add_congr rfl
      rw [hov]
      exact cl_mul_congr (cl_cl _) (prods_cl _ _ _ hsp)
    · have hdn' : ¬ d.val < P.definitions.length := by scalar_tac
      simp only [hdn, ↓reduceIte, spec_ok]
      have hde : d.val = P.definitions.length := by omega
      rw [hev, hde]
      rfl
  · refine ⟨by simp, by simp [cl_zero]⟩

end Lemma.Link.RoomQ
