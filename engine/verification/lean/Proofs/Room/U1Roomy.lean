module
public import Proofs.Query.RustHnfMember

/-! `eval::query::hnf::member_room` decides `Hnf.MemberRoom`, first part: `roomy` decides that the
entries of a row are `Roomy`, `pivots_roomy` that those of the rows of pivots are, and `euclid_room`
decides `RowsRoomy` of the rows of the Lean `euclid` (`euclidRows`) and, when they are, gives the
pair of the Lean `euclid`. Only the rows that the Rust has checked enter an operation, so the
operations meet integers of at most `roomLimbs` limbs. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Ir.Hnf Lemma.Link.HeapSpec Lemma.Link.QueryHnf

theorem usize_max_is_u32 : core.num.Usize.MAX = UScalar.cast .Usize core.num.U32.MAX ↔
    System.Platform.numBits = 32 := by
  rw [UScalar.eq_equiv, UScalar.cast_val_eq]
  change Usize.max = 4294967295 % 2 ^ UScalarTy.Usize.numBits ↔ _
  rcases System.Platform.numBits_eq with h | h <;>
    simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]

theorem limb_shift (b : I32) (hb : 0 ≤ b.val) (hb' : b.val ≤ 30) :
    (1#usize <<< b) ⦃ r => r.val = 2 ^ b.val.toNat ⦄ := by
  have hnb : b.val < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  have h := UScalar.ShiftLeft_IScalar_spec (1#usize) b (UScalar.size .Usize) hb
    (by simpa using hnb) rfl
  simp only [HShiftLeft.hShiftLeft] at h ⊢
  refine spec_mono h ?_
  intro z hz
  rw [hz.1]
  have hs : (2 : Nat) ^ 32 ≤ UScalar.size .Usize := by
    rw [UScalar.size]
    rcases System.Platform.numBits_eq with h | h <;>
      simp [UScalarTy.numBits, h]
  have lt : 2 ^ b.val.toNat < UScalar.size .Usize :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega)) hs
  simp [ShiftLeft.shiftLeft, Nat.shiftLeft_eq]
  apply Nat.mod_eq_of_lt
  simpa using lt

theorem ROOM_LIMBS_spec : eval.query.hnf.ROOM_LIMBS ⦃ r => r.val = roomLimbs ⦄ := by
  unfold eval.query.hnf.ROOM_LIMBS
  simp only [lift, bind_ok, usize_max_is_u32, roomLimbs_def, Lemma.Bytes.AddressWidth.current]
  split
  · exact limb_shift (26#i32) (by decide) (by decide)
  · exact limb_shift (30#i32) (by decide) (by decide)

/-- An entry is `Roomy` exactly when its magnitude has at most `roomLimbs` limbs. -/
theorem roomy_iff_limbs {a : eval.query.hnf.Integer} {z : Int} (h : QueryHnf.IntRep a z) :
    a.magnitude.limbs.val.length ≤ roomLimbs ↔ Roomy z := by
  rw [h.length_le]
  unfold Roomy base
  rfl

/-- The entries of a row are `Roomy`. -/
def RowRoomy (r : List Int) : Prop := ∀ z ∈ r, Roomy z

theorem rowsRoomy_cons {r : List Int} {L : List (List Int)} :
    RowsRoomy (r :: L) ↔ RowRoomy r ∧ RowsRoomy L := by
  unfold RowsRoomy RowRoomy
  simp

theorem rowsRoomy_append {L M : List (List Int)} :
    RowsRoomy (L ++ M) ↔ RowsRoomy L ∧ RowsRoomy M := by
  unfold RowsRoomy
  simp only [List.mem_append]
  constructor
  · intro h; exact ⟨fun r hr => h r (Or.inl hr), fun r hr => h r (Or.inr hr)⟩
  · rintro ⟨h1, h2⟩ r (hr | hr)
    · exact h1 r hr
    · exact h2 r hr

theorem rowsRoomy_nil : RowsRoomy [] := by simp [RowsRoomy]

theorem rowsRoomy_mem {r : List Int} {L : List (List Int)} (h : RowsRoomy L) (hr : r ∈ L) :
    RowRoomy r := h r hr

/-- `roomy`: whether the entries of a row are `Roomy`. -/
@[step]
theorem roomy_spec (s : Slice eval.query.hnf.Integer) {r : List Int} (hs : RowRep s.val r) :
    eval.query.hnf.roomy s ⦃ b => (b = true ↔ RowRoomy r) ⦄ := by
  unfold eval.query.hnf.roomy eval.query.hnf.roomy_loop
  have hlen := rowRep_length hs
  apply loop.spec_decr_nat
    (measure := fun p : Bool × Usize => r.length - p.2.val + (if p.1 then 1 else 0))
    (inv := fun p => p.2.val ≤ r.length ∧ (p.1 = true ↔ ∀ z ∈ r.take p.2.val, Roomy z))
  · rintro ⟨ok1, i⟩ ⟨hi, hok⟩
    dsimp only at hi hok ⊢
    unfold eval.query.hnf.roomy_loop.body
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · intro h; exact absurd h (by simp)
      · intro h
        exact absurd (hok.mpr fun z hz => h z (List.mem_of_mem_take hz)) (by simp)
    | true =>
      simp only [↓reduceIte]
      by_cases hlt : i.val < r.length
      · have hlt' : i < Slice.len s := by
          have : (Slice.len s).val = s.val.length := rfl
          scalar_tac
        simp only [hlt', ↓reduceIte]
        obtain ⟨x, hx, hxv⟩ := rowRep_get hs hlt
        rw [slice_index_ok hx, bind_ok]
        step with Approximate.limb_count_spec x.magnitude as ⟨c, hc⟩
        step with ROOM_LIMBS_spec as ⟨m, hm⟩
        obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
        rw [hi1, bind_ok, spec_ok]
        have hi1' : i1.val = i.val + 1 := by simpa using hi1v
        refine ⟨by rw [hi1']; omega, ?_, ?_⟩
        · simp only [hi1']
          have hle : (decide (c ≤ m) = true) ↔ Roomy (entry r i.val) := by
            rw [decide_eq_true_iff, ← roomy_iff_limbs hxv]
            have : c ≤ m ↔ c.val ≤ m.val := by scalar_tac
            rw [this, hc, hm]
          rw [List.take_add_one, List.getElem?_eq_getElem hlt]
          simp only [Option.toList_some, List.mem_append, List.mem_singleton]
          have hp := hok.mp rfl
          rw [entry_eq hlt] at hle
          constructor
          · intro h z hz
            rcases hz with hz | rfl
            · exact hp z hz
            · exact hle.mp h
          · intro h
            exact hle.mpr (h _ (Or.inr rfl))
        · simp only [hi1']
          split <;> omega
      · have hlt' : ¬ i < Slice.len s := by
          have : (Slice.len s).val = s.val.length := rfl
          scalar_tac
        simp only [hlt', ↓reduceIte, spec_ok]
        have : i.val = r.length := by omega
        rw [this, List.take_length] at hok
        unfold RowRoomy
        simpa using hok
  · exact ⟨by simp, by simp⟩

/-- `pivots_roomy`: whether the rows of the pivots are `Roomy`. -/
@[step]
theorem pivots_roomy_spec (done : Slice eval.query.hnf.Pivot) {D : List Pivot}
    (hD : List.Forall₂ PivotRep done.val D) :
    eval.query.hnf.pivots_roomy done ⦃ b => (b = true ↔ RowsRoomy (D.map Pivot.row)) ⦄ := by
  unfold eval.query.hnf.pivots_roomy eval.query.hnf.pivots_roomy_loop
  have hlen := hD.length_eq
  apply loop.spec_decr_nat
    (measure := fun p : Bool × Usize => D.length - p.2.val + (if p.1 then 1 else 0))
    (inv := fun p => p.2.val ≤ D.length ∧
      (p.1 = true ↔ RowsRoomy ((D.take p.2.val).map Pivot.row)))
  · rintro ⟨ok1, i⟩ ⟨hi, hok⟩
    dsimp only at hi hok ⊢
    unfold eval.query.hnf.pivots_roomy_loop.body
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · intro h; exact absurd h (by simp)
      · intro h
        refine absurd (hok.mpr fun r hr => h r ?_) (by simp)
        obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hr
        exact List.mem_map_of_mem (List.mem_of_mem_take hP)
    | true =>
      simp only [↓reduceIte]
      by_cases hlt : i.val < D.length
      · have hlt' : i < Slice.len done := by
          have : (Slice.len done).val = done.val.length := rfl
          scalar_tac
        simp only [hlt', ↓reduceIte]
        have hp : PivotRep (done.val[i.val]'(by omega)) D[i.val] :=
          (List.forall₂_iff_get.mp hD).2 i.val (by omega) hlt
        rw [slice_index_ok (List.getElem?_eq_getElem (by omega)), bind_ok]
        step with roomy_spec (alloc.vec.Vec.deref (done.val[i.val]'(by omega)).row)
          (r := D[i.val].row) (by simpa using hp.2) as ⟨b, hb⟩
        obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
        rw [hi1, bind_ok, spec_ok]
        have hi1' : i1.val = i.val + 1 := by simpa using hi1v
        refine ⟨by rw [hi1']; omega, ?_, ?_⟩
        · simp only [hi1']
          rw [List.take_add_one, List.getElem?_eq_getElem hlt]
          simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
          rw [rowsRoomy_append, rowsRoomy_cons, ← hb, ← hok]
          simp [rowsRoomy_nil]
        · simp only [hi1']
          split <;> omega
      · have hlt' : ¬ i < Slice.len done := by
          have : (Slice.len done).val = done.val.length := rfl
          scalar_tac
        simp only [hlt', ↓reduceIte, spec_ok]
        have : i.val = D.length := by omega
        rw [this, List.take_length] at hok
        simpa using hok
  · exact ⟨by simp, by simp [rowsRoomy_nil]⟩

/-! ## `euclid_room` -/

/-- The rows of `euclid` from a later pair are rows of `euclid` from the first. -/
theorem euclidRows_step_sub {n col : Nat} {a b : List Int} (h : entry b col ≠ 0) :
    ∀ r ∈ euclidRows n col b (minusMultiple n a (entry a col / entry b col) b),
      r ∈ euclidRows n col a b := by
  intro r hr
  rw [euclidRows_step h]
  exact List.mem_cons_of_mem _ hr

/-- `euclid_room`: the flag is whether every row of the Lean `euclid` is `Roomy`; when it is, the
pair of the Lean `euclid`. -/
theorem euclid_room_spec (a b : alloc.vec.Vec eval.query.hnf.Integer) (column width : Usize)
    {ra rb : List Int} (ha : RowRep a.val ra) (hb : RowRep b.val rb)
    (hla : ra.length = width.val) (hlb : rb.length = width.val) (hc : column.val < width.val) :
    eval.query.hnf.euclid_room a b column width ⦃ r =>
      (r.2.2 = true ↔ RowsRoomy (euclidRows width.val column.val ra rb)) ∧
      (r.2.2 = true → RowRep r.1.val (euclid width.val column.val ra rb).1 ∧
        RowRep r.2.1.val (euclid width.val column.val ra rb).2) ⦄ := by
  unfold eval.query.hnf.euclid_room
  step with roomy_spec (alloc.vec.Vec.deref a) (r := ra) (by simpa using ha) as ⟨b0, hb0⟩
  obtain ⟨ok1, hok1, hok1v⟩ : ∃ ok1 : Bool,
      (if b0 = true then eval.query.hnf.roomy (alloc.vec.Vec.deref b) else ok false) = ok ok1 ∧
      (ok1 = true ↔ RowRoomy ra ∧ RowRoomy rb) := by
    by_cases h0 : b0 = true
    · simp only [h0, ↓reduceIte]
      obtain ⟨b1, hb1, hb1v⟩ := spec_imp_exists
        (roomy_spec (alloc.vec.Vec.deref b) (r := rb) (by simpa using hb))
      exact ⟨b1, hb1, by rw [hb1v]; exact ⟨fun h => ⟨hb0.mp h0, h⟩, fun h => h.2⟩⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      exact fun h => h0 (hb0.mpr h.1)
  rw [hok1, bind_ok]
  unfold eval.query.hnf.euclid_room_loop
  apply loop.spec_decr_nat
    (measure := fun p : alloc.vec.Vec eval.query.hnf.Integer ×
      alloc.vec.Vec eval.query.hnf.Integer × Bool =>
      euclidMeasure column.val (p.1, p.2.1) + (if p.2.2 then 1 else 0))
    (inv := fun p => ∃ xa xb, RowRep p.1.val xa ∧ RowRep p.2.1.val xb ∧ xa.length = width.val ∧
      xb.length = width.val ∧ euclid width.val column.val xa xb = euclid width.val column.val ra rb ∧
      (∀ r ∈ euclidRows width.val column.val xa xb, r ∈ euclidRows width.val column.val ra rb) ∧
      (p.2.2 = true → RowRoomy xa ∧ RowRoomy xb) ∧
      (RowsRoomy (euclidRows width.val column.val ra rb) ↔
        p.2.2 = true ∧ RowsRoomy (euclidRows width.val column.val xa xb)))
  · rintro ⟨A, B, ok⟩ ⟨xa, xb, hA, hB, hxa, hxb, he, hsub, hok, hiff⟩
    dsimp only at hA hB hok hiff ⊢
    unfold eval.query.hnf.euclid_room_loop.body
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨?_, fun h => absurd h (by simp)⟩
      simp only [false_iff]
      intro h
      exact absurd (hiff.mp h).1 (by simp)
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hra, hrb⟩ := hok rfl
      obtain ⟨y, hy, hyv⟩ := rowRep_get hB (i := column.val) (by omega)
      rw [vec_index_ok hy, bind_ok]
      obtain ⟨b1, hb1, hb1v⟩ := spec_imp_exists (is_zero_spec hyv)
      rw [hb1, bind_ok]
      split_ifs with hz
      · rw [spec_ok]
        have h0 := hb1v.mp hz
        have hrows : euclidRows width.val column.val xa xb = [xa, xb] := euclidRows_zero h0
        refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, fun _ => ?_⟩
        · rw [hiff, hrows]
          refine ⟨rfl, ?_⟩
          rw [rowsRoomy_cons, rowsRoomy_cons]
          exact ⟨hra, hrb, rowsRoomy_nil⟩
        · rw [← he, euclid_zero h0]
          exact ⟨hA, hB⟩
      · have h0 : entry xb column.val ≠ 0 := fun h => hz (hb1v.mpr h)
        obtain ⟨x, hx, hxv⟩ := rowRep_get hA (i := column.val) (by omega)
        rw [vec_index_ok hx, bind_ok]
        have hxr : Roomy (entry xa column.val) := by
          rw [entry_eq (by omega)]; exact hra _ (List.getElem_mem _)
        have hxl := hxv.length_room hxr
        have hl := roomLimbs_lt
        obtain ⟨d, hd, hdq, -⟩ := spec_imp_exists (divide_spec hxv hyv h0 (by omega))
        rw [hd, bind_ok]
        obtain ⟨r, hr', hrv⟩ := spec_imp_exists (minus_multiple_spec (alloc.vec.Vec.deref A)
          d.quotient (alloc.vec.Vec.deref B) width (ra := xa) (rb := xb) (by simpa using hA) hdq
          (by simpa using hB) (by omega) (by omega) hra (roomy_ediv hxr) hrb)
        rw [hr', bind_ok]
        set xr := minusMultiple width.val xa (entry xa column.val / entry xb column.val) xb
        obtain ⟨b2, hb2, hb2v⟩ := spec_imp_exists
          (roomy_spec (alloc.vec.Vec.deref r) (r := xr) (by simpa using hrv))
        rw [hb2, bind_ok, spec_ok]
        have hrows := euclidRows_step (n := width.val) (a := xa) h0
        refine ⟨⟨xb, xr, hB, hrv, hxb, minusMultiple_length _ _ _ _, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [← he, euclid_step h0]
        · exact fun r hr => hsub r (euclidRows_step_sub h0 r hr)
        · intro h2
          exact ⟨hrb, hb2v.mp h2⟩
        · rw [hiff, hrows, rowsRoomy_cons]
          constructor
          · rintro ⟨-, -, h⟩
            exact ⟨hb2v.mpr (h xr euclidRows_second), h⟩
          · rintro ⟨-, h⟩
            exact ⟨rfl, hra, h⟩
        · have hm : euclidMeasure column.val (A, B) = (entry xb column.val).natAbs := by
            simp [euclidMeasure, hy, hyv.2.2]
          obtain ⟨y', hy', hyv'⟩ := rowRep_get hrv (i := column.val)
            (by rw [minusMultiple_length]; exact hc)
          have hm' : euclidMeasure column.val (B, r) = (entry xr column.val).natAbs := by
            simp [euclidMeasure, hy', hyv'.2.2]
          simp only
          rw [hm, hm']
          have : (entry xr column.val).natAbs < (entry xb column.val).natAbs :=
            natAbs_remainder_lt width.val column.val xa xb h0
          split <;> omega
  · refine ⟨ra, rb, ha, hb, hla, hlb, rfl, fun r hr => hr, fun h => hok1v.mp h, ?_⟩
    constructor
    · intro h
      refine ⟨hok1v.mpr ⟨h ra euclidRows_head, h rb euclidRows_second⟩, h⟩
    · exact fun h => h.2

end Lemma.Link.RoomUnit
