module
public import Proofs.Room.Q43Reg0

/-! `plan::room::regions`, the frames of the region of one root of `dd`: with the rows
(`Room.regionFrames`, `region_rf_spec`) and without (`Room.ownFrames`, `region_own_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat)

theorem VRep_cl {xs : List U128} {n : Nat} {f g : Nat → Nat} (h : VRep xs n f)
    (he : ∀ i, i < n → cl (f i) = cl (g i)) : VRep xs n g :=
  ⟨h.1, fun i hi => by rw [h.2 i hi, he i (h.1 ▸ hi)]⟩

theorem shPost_cap {T : List Occ} {apps : alloc.vec.Vec (Usize × U128)} {prods : alloc.vec.Vec U128}
    (h : ShPost T (apps, prods)) : ∀ x ∈ apps.val, x.2.val ≤ planCap := by
  obtain ⟨V, -, ha, -⟩ := h
  intro x hx
  have hm : (x.1.val, x.2.val) ∈ apps.val.map (fun x => (x.1.val, x.2.val)) :=
    List.mem_map.mpr ⟨x, hx, rfl⟩
  rw [ha] at hm
  obtain ⟨y, -, hy⟩ := List.mem_map.mp hm
  have : x.2.val = cl y.2 := by
    have := congrArg Prod.snd hy
    simpa using this.symm
  rw [this]
  exact cl_le _

theorem appsAt_get (sh : List plan.room.Shape) (p : Nat) (h : p < sh.length) :
    appsAt sh p = (sh[p]'h).apps.val := by
  simp [appsAt, List.getElem?_eq_getElem h]

theorem wtR_rep_of (sh : List plan.room.Shape) (rw : List (alloc.vec.Vec Usize)) (pl : List U128)
    (hr : Reg0 P A N sh rw pl P.definitions.length) : WtRep sh (wtR sh) := by
  apply wtR_rep
  intro p x hx
  by_cases hp : p < sh.length
  · rw [appsAt_get sh p hp] at hx
    have hp' : p < P.definitions.length := by rw [← hr.shl]; exact hp
    exact shPost_cap (hr.shape p hp') x hx
  · simp [appsAt, List.getElem?_eq_none (by omega : sh.length ≤ p)] at hx

theorem wSum_W1 (sh : List plan.room.Shape) (rw : List (alloc.vec.Vec Usize)) (pl : List U128)
    (hr : Reg0 P A N sh rw pl P.definitions.length) :
    ∀ p < P.definitions.length, ∀ g, cl (wSum sh (wtR sh) p g) = cl (W1 P A N p g) := by
  intro p hp g
  have hp' : p < sh.length := by rw [hr.shl]; exact hp
  exact wSum_cl sh p (occ1 P A N p) _ _ (hr.shape p hp) (appsAt_get sh p hp') g

/-- The frames of the region of one root of `dd`, with the rows. -/
theorem region_rf_spec (shapes : alloc.vec.Vec plan.room.Shape)
    (rows : alloc.vec.Vec (alloc.vec.Vec Usize)) (pl : List U128)
    (hr : Reg0 P A N shapes.val rows.val pl P.definitions.length) (dd : Usize)
    (hdd : dd.val < P.definitions.length) (fuel : U128) (hf : fuel.val = depthFuel P N) :
    plan.room.region_frames (alloc.vec.Vec.deref shapes) (alloc.vec.Vec.deref rows) dd fuel true
      ⦃ rf => VRep rf.val P.definitions.length (regionFrames P A N dd.val) ⦄ := by
  have hw := wtR_rep_of P A N _ _ _ hr
  have h := region_frames_spec (alloc.vec.Vec.deref shapes) (alloc.vec.Vec.deref rows) dd fuel true
    (wtR shapes.val) (by rw [deref_val]; exact hw) (by rw [deref_val, deref_val, hr.shl, hr.rwl])
    (by rw [deref_val, hr.shl]; exact hdd)
  refine spec_mono h fun rf hrf => ?_
  rw [deref_val, deref_val, hr.shl, hf] at hrf
  refine VRep_cl hrf fun i _ => ?_
  exact regIt_cl shapes.val rows.val true (wtR shapes.val) dd.val P.definitions.length hr.shl
    (W1 P A N) (rowMembers P) (wSum_W1 P A N _ _ _ hr) (fun _ p hp g => hr.rows p hp g)
    (regionF P A N dd.val) (fun _ => rfl) (regionF_succ P A N dd.val) _ i

/-- The frames of the region of one root of `dd`, without the regions below it. -/
theorem region_own_spec (shapes : alloc.vec.Vec plan.room.Shape)
    (rows : alloc.vec.Vec (alloc.vec.Vec Usize)) (pl : List U128)
    (hr : Reg0 P A N shapes.val rows.val pl P.definitions.length) (dd : Usize)
    (hdd : dd.val < P.definitions.length) (fuel : U128)
    (hf : fuel.val = P.definitions.length + 1) :
    plan.room.region_frames (alloc.vec.Vec.deref shapes) (alloc.vec.Vec.deref rows) dd fuel false
      ⦃ own => VRep own.val P.definitions.length (ownFrames P A N dd.val) ⦄ := by
  have hw := wtR_rep_of P A N _ _ _ hr
  have h := region_frames_spec (alloc.vec.Vec.deref shapes) (alloc.vec.Vec.deref rows) dd fuel false
    (wtR shapes.val) (by rw [deref_val]; exact hw) (by rw [deref_val, deref_val, hr.shl, hr.rwl])
    (by rw [deref_val, hr.shl]; exact hdd)
  refine spec_mono h fun rf hrf => ?_
  rw [deref_val, deref_val, hr.shl, hf] at hrf
  refine VRep_cl hrf fun i _ => ?_
  exact regIt_cl shapes.val rows.val false (wtR shapes.val) dd.val P.definitions.length hr.shl
    (W1 P A N) (fun _ _ => 0) (wSum_W1 P A N _ _ _ hr) (fun h => by cases h)
    (ownF P A N dd.val) (fun _ => rfl) (ownF_succ P A N dd.val) _ i

end Lemma.Link.RoomQ
