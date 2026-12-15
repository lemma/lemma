module
public import Specification.Ir.Room
public import Specification.Link.ReasonsSize
public import Proofs.Plan.BoundArith
public import Proofs.Math.Basic

/-! `plan::room` (`query_room`), the counts: every count of the Rust is a `u128` saturated at
`planCap`, and it is `cl` of the count of the Lean (`Room.Cnt`, `Room.queryRoom`). `max`, `min`,
`sat_add` and `sat_mul` commute with `cl`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

/-- A natural saturated at the greatest count of the Rust. -/
def cl (x : Nat) : Nat := min x planCap

theorem nat_min_cl (x : Nat) : Nat.min x planCap = cl x := rfl

theorem cl_le (x : Nat) : cl x ≤ planCap := min_le_right _ _

theorem cl_of_le {x : Nat} (h : x ≤ planCap) : cl x = x := min_eq_left h

theorem cl_cl (x : Nat) : cl (cl x) = cl x := cl_of_le (cl_le x)

theorem cl_max (a b : Nat) : max (cl a) (cl b) = cl (max a b) := by
  unfold cl; omega

theorem cl_min (a b : Nat) : min (cl a) (cl b) = cl (min a b) := by
  unfold cl; omega

theorem cl_add (a b : Nat) : min (cl a + cl b) planCap = cl (a + b) := by
  unfold cl; omega

theorem cl_mul (a b : Nat) : min (cl a * cl b) planCap = cl (a * b) := by
  unfold cl
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  by_cases hA : a ≤ planCap
  · by_cases hB : b ≤ planCap
    · rw [min_eq_left hA, min_eq_left hB]
    · have hB' : min b planCap = planCap := min_eq_right (by omega)
      rw [min_eq_left hA, hB']
      have h1 : planCap ≤ a * planCap := Nat.le_mul_of_pos_left _ ha
      have h2 : planCap ≤ a * b := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
      have h3 : min (a * b) planCap = planCap := min_eq_right h2
      rw [h3, min_eq_right h1]
  · have hA' : min a planCap = planCap := min_eq_right (by omega)
    rw [hA']
    have hcp : 0 < planCap := by unfold planCap; omega
    have h0 : 0 < min b planCap := by omega
    have h1 : planCap ≤ planCap * min b planCap := Nat.le_mul_of_pos_right _ h0
    have h2 : planCap ≤ a * b :=
      le_trans (Nat.le_mul_of_pos_right _ hb) (Nat.mul_le_mul_right _ (by omega))
    rw [min_eq_right h1, min_eq_right h2]

/-- `cl (a * b) = cl (a * cl b)`: a factor may be saturated first. -/
theorem cl_mul_cl (a b : Nat) : cl (a * cl b) = cl (a * b) := by
  rw [← cl_mul a b, ← cl_mul a (cl b), cl_cl]

theorem cl_add_cl (a b : Nat) : cl (a + cl b) = cl (a + b) := by
  rw [← cl_add a b, ← cl_add a (cl b), cl_cl]

theorem cl_mono {a b : Nat} (h : a ≤ b) : cl a ≤ cl b := by unfold cl; omega

theorem cl_pos {a : Nat} : 0 < cl a ↔ 0 < a := by unfold cl planCap; omega

/-! ## Saturated arithmetic on clamped values -/

theorem sat_add_cl (a b : U128) (x y : Nat) (ha : a.val = cl x) (hb : b.val = cl y) :
    plan.bound.sat_add a b ⦃ r => r.val = cl (x + y) ⦄ := by
  have hb' : b.val ≤ planCap := hb ▸ cl_le y
  refine spec_mono (sat_add_spec a b hb') ?_
  intro r hr
  rw [hr, ha, hb]
  exact cl_add x y

theorem sat_mul_cl (a b : U128) (x y : Nat) (ha : a.val = cl x) (hb : b.val = cl y) :
    plan.bound.sat_mul a b ⦃ r => r.val = cl (x * y) ⦄ := by
  refine spec_mono (sat_mul_spec a b) ?_
  intro r hr
  rw [hr, ha, hb]
  exact cl_mul x y

theorem max_spec (a b : U128) : plan.room.max a b ⦃ r => r.val = max a.val b.val ⦄ := by
  unfold plan.room.max
  split
  · rename_i h
    have : a.val < b.val := by scalar_tac
    simp only [spec_ok]; omega
  · rename_i h
    have : ¬ a.val < b.val := by scalar_tac
    simp only [spec_ok]; omega

theorem min_spec (a b : U128) : plan.room.min a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold plan.room.min
  split
  · rename_i h
    have : a.val < b.val := by scalar_tac
    simp only [spec_ok]; omega
  · rename_i h
    have : ¬ a.val < b.val := by scalar_tac
    simp only [spec_ok]; omega

theorem max_cl (a b : U128) (x y : Nat) (ha : a.val = cl x) (hb : b.val = cl y) :
    plan.room.max a b ⦃ r => r.val = cl (max x y) ⦄ :=
  spec_mono (max_spec a b) fun r hr => by rw [hr, ha, hb, cl_max]

theorem min_cl (a b : U128) (x y : Nat) (ha : a.val = cl x) (hb : b.val = cl y) :
    plan.room.min a b ⦃ r => r.val = cl (min x y) ⦄ :=
  spec_mono (min_spec a b) fun r hr => by rw [hr, ha, hb, cl_min]

/-! ## Counts -/

/-- A count of the Rust stands for a count of the Lean, each part saturated. -/
structure CntRep (c : plan.room.Cnt) (x : Room.Cnt) : Prop where
  v : c.v.val = cl x.v
  ei : c.ei.val = cl x.ei
  el : c.el.val = cl x.el
  fa : c.fa.val = cl x.fa
  ee : c.ee.val = cl x.ee
  fe : c.fe.val = cl x.fe

theorem cnt_zero_spec : plan.room.cnt_zero ⦃ r => CntRep r Room.Cnt.zero ⦄ := by
  unfold plan.room.cnt_zero
  simp only [spec_ok]
  exact ⟨by simp [cl, Room.Cnt.zero], by simp [cl, Room.Cnt.zero], by simp [cl, Room.Cnt.zero],
    by simp [cl, Room.Cnt.zero], by simp [cl, Room.Cnt.zero], by simp [cl, Room.Cnt.zero]⟩

theorem cl_one : cl 1 = 1 := cl_of_le (by unfold planCap; omega)
theorem cl_zero : cl 0 = 0 := cl_of_le (Nat.zero_le _)

theorem cnt_one_spec : plan.room.cnt_one ⦃ r => CntRep r Room.Cnt.one ⦄ := by
  unfold plan.room.cnt_one
  simp only [spec_ok]
  exact ⟨by simp [cl_one, Room.Cnt.one], by simp [cl_zero, Room.Cnt.one],
    by simp [cl_zero, Room.Cnt.one], by simp [cl_zero, Room.Cnt.one],
    by simp [cl_zero, Room.Cnt.one], by simp [cl_zero, Room.Cnt.one]⟩

theorem cnt_add_spec (x y : plan.room.Cnt) (X Y : Room.Cnt) (hx : CntRep x X) (hy : CntRep y Y) :
    plan.room.cnt_add x y ⦃ r => CntRep r (X.add Y) ⦄ := by
  unfold plan.room.cnt_add
  step with sat_add_cl x.v y.v X.v Y.v hx.v hy.v as ⟨a, ha⟩
  step with sat_add_cl x.ei y.ei X.ei Y.ei hx.ei hy.ei as ⟨b, hb⟩
  step with sat_add_cl x.el y.el X.el Y.el hx.el hy.el as ⟨c, hc⟩
  step with sat_add_cl x.fa y.fa X.fa Y.fa hx.fa hy.fa as ⟨d, hd⟩
  step with max_cl x.ee y.ee X.ee Y.ee hx.ee hy.ee as ⟨e, he⟩
  step with max_cl x.fe y.fe X.fe Y.fe hx.fe hy.fe as ⟨f, hf⟩
  exact ⟨ha, hb, hc, hd, he, hf⟩

theorem cnt_sup_spec (x y : plan.room.Cnt) (X Y : Room.Cnt) (hx : CntRep x X) (hy : CntRep y Y) :
    plan.room.cnt_sup x y ⦃ r => CntRep r (X.sup Y) ⦄ := by
  unfold plan.room.cnt_sup
  step with max_cl x.v y.v X.v Y.v hx.v hy.v as ⟨a, ha⟩
  step with max_cl x.ei y.ei X.ei Y.ei hx.ei hy.ei as ⟨b, hb⟩
  step with max_cl x.el y.el X.el Y.el hx.el hy.el as ⟨c, hc⟩
  step with max_cl x.fa y.fa X.fa Y.fa hx.fa hy.fa as ⟨d, hd⟩
  step with max_cl x.ee y.ee X.ee Y.ee hx.ee hy.ee as ⟨e, he⟩
  step with max_cl x.fe y.fe X.fe Y.fe hx.fe hy.fe as ⟨f, hf⟩
  exact ⟨ha, hb, hc, hd, he, hf⟩

theorem cnt_scale_spec (k : U128) (K : Nat) (hk : k.val = cl K) (x : plan.room.Cnt) (X : Room.Cnt)
    (hx : CntRep x X) : plan.room.cnt_scale k x ⦃ r => CntRep r (Room.Cnt.scale K X) ⦄ := by
  unfold plan.room.cnt_scale
  step with sat_mul_cl k x.v K X.v hk hx.v as ⟨a, ha⟩
  step with sat_mul_cl k x.ei K X.ei hk hx.ei as ⟨b, hb⟩
  step with sat_mul_cl k x.el K X.el hk hx.el as ⟨c, hc⟩
  step with sat_mul_cl k x.fa K X.fa hk hx.fa as ⟨d, hd⟩
  exact ⟨ha, hb, hc, hd, hx.ee, hx.fe⟩

/-- `own` is `Cnt.own`: the place itself is one more family. -/
theorem own_spec (x : plan.room.Cnt) (X : Room.Cnt) (hx : CntRep x X) :
    plan.room.own x ⦃ r => CntRep r X.own ⦄ := by
  unfold plan.room.own
  have h1 : (1#u128).val = cl 1 := by simp [cl_one]
  step with sat_add_cl x.fa 1#u128 X.fa 1 hx.fa h1 as ⟨d, hd⟩
  exact ⟨hx.v, hx.ei, hx.el, hd, hx.ee, hx.fe⟩

end Lemma.Link.RoomQ
