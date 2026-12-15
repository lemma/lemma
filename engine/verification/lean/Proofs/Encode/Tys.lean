module
public import Proofs.Encode.Numbers

/-! `same_*` of `engine/src/core/ir` decide equality: each returns `true` exactly when its arguments are
equal (the comparison loops of slices, types and nodes). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode
open Lemma.Ir

theorem scalar_eq_iff {ty : UScalarTy} (a b : UScalar ty) : a = b ↔ a.val = b.val := by
  constructor
  · rintro rfl; rfl
  · intro h; exact UScalar.val_eq_imp _ _ h

theorem iscalar_eq_iff {ty : IScalarTy} (a b : IScalar ty) : a = b ↔ a.val = b.val := by
  constructor
  · rintro rfl; rfl
  · intro h; exact IScalar.val_eq_imp _ _ h

/-- A loop over the indices of two slices of one length: `P j` says that the items at `j` are equal. -/
theorem same_loop_spec {body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool)}
    {n : Nat} {P : Nat → Prop} {H : Prop}
    (hbody : ∀ (s : Bool) (i : Usize), i.val ≤ n → (s = true → H) →
      body s i ⦃ r =>
        (s = false → r = .done false) ∧ (s = true → n ≤ i.val → r = .done true) ∧
        (s = true → i.val < n → ∃ (e : Bool) (i' : Usize), r = .cont (e, i') ∧ i'.val = i.val + 1 ∧
          (e = true ↔ P i.val)) ⦄)
    (same : Bool) (hsame : same = true → H) (i0 : Usize) (hi0 : i0.val ≤ n) :
    loop (fun (q : Bool × Usize) => body q.1 q.2) (same, i0) ⦃ r =>
      r = true ↔ (same = true ∧ ∀ j, i0.val ≤ j → j < n → P j) ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => n - q.2.val)
    (inv := fun q => q.2.val ≤ n ∧ (q.1 = true → H) ∧ ((q.1 = true ∧ ∀ j, q.2.val ≤ j → j < n → P j) ↔
      (same = true ∧ ∀ j, i0.val ≤ j → j < n → P j)))
  · rintro ⟨s, i⟩ ⟨hi, hH, h⟩
    simp only at hi h ⊢
    have hb := hbody s i hi hH
    apply spec_mono hb
    rintro r ⟨h1, h2, h3⟩
    cases r with
    | done y =>
      cases s
      · have := h1 rfl
        simp only [ControlFlow.done.injEq] at this
        subst this
        simp only [Bool.false_eq_true, false_and, false_iff] at h ⊢
        simpa using h
      · by_cases hn : n ≤ i.val
        · have := h2 rfl hn
          simp only [ControlFlow.done.injEq] at this
          subst this
          simp only [true_and, true_iff] at h ⊢
          exact h.mp (fun j hj hjn => by omega)
        · obtain ⟨e, i', hr, _⟩ := h3 rfl (by omega)
          cases hr
    | cont x =>
      obtain ⟨e, i'⟩ := x
      cases s
      · have := h1 rfl
        cases this
      · by_cases hn : n ≤ i.val
        · have := h2 rfl hn
          cases this
        · obtain ⟨e', i'', hr, hi', he⟩ := h3 rfl (by omega)
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          dsimp only at *
          refine ⟨⟨by omega, fun _ => hH rfl, ?_⟩, by omega⟩
          rw [← h]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨rfl, fun j hj hjn => ?_⟩
            rcases Nat.eq_or_lt_of_le hj with rfl | hlt
            · exact he.mp h1
            · exact h2 j (by omega) hjn
          · rintro ⟨_, h2⟩
            exact ⟨he.mpr (h2 _ le_rfl (by omega)), fun j hj hjn => h2 j (by omega) hjn⟩
  · exact ⟨hi0, hsame, Iff.rfl⟩


/-- The items of two slices of one length are equal. -/
theorem slice_eq_iff {α : Type} (a b : Slice α) :
    (a.len.val = b.len.val ∧ ∀ j, 0 ≤ j → j < a.len.val → a.val[j]? = b.val[j]?) ↔ a.val = b.val := by
  rw [Slice.len_val, Slice.len_val]
  constructor
  · rintro ⟨h1, h2⟩
    apply List.ext_getElem?
    intro j
    by_cases hj : j < a.length
    · exact h2 j (Nat.zero_le _) hj
    · have : a.val[j]? = none := List.getElem?_eq_none (by simpa [Slice.length] using hj)
      rw [this]
      symm
      apply List.getElem?_eq_none
      simp only [Slice.length] at h1 hj
      omega
  · intro h; exact ⟨by simp [Slice.length, h], fun j _ _ => by rw [h]⟩

/-- What a body of a comparison loop gives. -/
def BodyPost {α : Type} (a b : Slice α) (s : Bool) (i : Usize) (r : ControlFlow (Bool × Usize) Bool) : Prop :=
  (s = false → r = .done false) ∧ (s = true → a.len.val ≤ i.val → r = .done true) ∧
    (s = true → i.val < a.len.val → ∃ (e : Bool) (i' : Usize), r = .cont (e, i') ∧
      i'.val = i.val + 1 ∧ (e = true ↔ a.val[i.val]? = b.val[i.val]?))

theorem BodyPost.stop {α : Type} (a b : Slice α) (i : Usize) : BodyPost a b false i (.done false) :=
  ⟨fun _ => rfl, fun h => by simp at h, fun h => by simp at h⟩

theorem BodyPost.last {α : Type} (a b : Slice α) (i : Usize) (h : ¬ i < a.len) :
    BodyPost a b true i (.done true) :=
  ⟨fun h => by simp at h, fun _ _ => rfl, fun _ h' => by exfalso; scalar_tac⟩

theorem BodyPost.next {α : Type} (a b : Slice α) (i i' : Usize) (e : Bool) (h : i < a.len)
    (hi' : i'.val = i.val + 1) (hiff : e = true ↔ a.val[i.val]? = b.val[i.val]?) :
    BodyPost a b true i (.cont (e, i')) :=
  ⟨fun h => by simp at h, fun _ h' => by exfalso; scalar_tac, fun _ _ => ⟨e, i', rfl, hi', hiff⟩⟩

theorem get?_of_index {α : Type} (a : Slice α) (i : Usize) (x : α) (hi : i < a.len)
    (hx : ∀ h : i.val < a.val.length, x = a.val[i.val]) : a.val[i.val]? = some x := by
  have h : i.val < a.val.length := by scalar_tac
  rw [hx h]
  exact List.getElem?_eq_getElem h

/-- The loop of a comparison of two slices, item by item. -/
theorem same_slice_spec {α : Type}
    {loopf : Slice α → Slice α → Bool → Usize → Result Bool}
    {body : Slice α → Slice α → Bool → Usize → Result (ControlFlow (Bool × Usize) Bool)}
    (hloop : ∀ a b s i, loopf a b s i = loop (fun (q : Bool × Usize) => body a b q.1 q.2) (s, i))
    (hbody : ∀ (a b : Slice α) (s : Bool) (i : Usize), i.val ≤ a.len.val →
      (s = true → a.len.val = b.len.val) → body a b s i ⦃ BodyPost a b s i ⦄)
    (a b : Slice α) :
    loopf a b (decide (a.len = b.len)) 0#usize ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  rw [hloop]
  have := same_loop_spec (body := fun s i => body a b s i) (n := a.len.val)
    (P := fun j => a.val[j]? = b.val[j]?) (H := a.len.val = b.len.val)
    (fun s i hi hs => hbody a b s i hi hs) (decide (a.len = b.len))
    (fun h => by simpa [scalar_eq_iff] using h) 0#usize (by simp)
  apply spec_mono this
  intro r hr
  rw [hr, ← slice_eq_iff]
  simp [scalar_eq_iff]

theorem same_ids_body (a b : Slice Usize) (s : Bool) (i : Usize) (hi : i.val ≤ a.len.val)
    (hs : s = true → a.len.val = b.len.val) :
    ir.syntax.same_ids_loop.body a b s i ⦃ BodyPost a b s i ⦄ := by
  unfold ir.syntax.same_ids_loop.body
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]; exact BodyPost.stop a b i
  · simp only [ite_true]
    split_ifs with h
    · step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨i', hi'⟩
      have ha := get?_of_index a i x h (fun _ => hx)
      have hb := get?_of_index b i y (by scalar_tac) (fun _ => hy)
      refine BodyPost.next a b i i' _ h hi' ?_
      rw [ha, hb]; simp
    · simp only [spec_ok]; exact BodyPost.last a b i h

theorem same_ids_spec (a b : Slice Usize) :
    ir.syntax.same_ids a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold ir.syntax.same_ids
  exact same_slice_spec (loopf := ir.syntax.same_ids_loop) (body := ir.syntax.same_ids_loop.body)
    (fun _ _ _ _ => rfl) same_ids_body a b

theorem same_words_body (a b : Slice U32) (s : Bool) (i : Usize) (hi : i.val ≤ a.len.val)
    (hs : s = true → a.len.val = b.len.val) :
    ir.program.same_words_loop.body a b s i ⦃ BodyPost a b s i ⦄ := by
  unfold ir.program.same_words_loop.body
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]; exact BodyPost.stop a b i
  · simp only [ite_true]
    split_ifs with h
    · step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨i', hi'⟩
      have ha := get?_of_index a i x h (fun _ => hx)
      have hb := get?_of_index b i y (by scalar_tac) (fun _ => hy)
      refine BodyPost.next a b i i' _ h hi' ?_
      rw [ha, hb]; simp
    · simp only [spec_ok]; exact BodyPost.last a b i h

theorem same_words_spec (a b : Slice U32) :
    ir.program.same_words a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold ir.program.same_words
  exact same_slice_spec (loopf := ir.program.same_words_loop) (body := ir.program.same_words_loop.body)
    (fun _ _ _ _ => rfl) same_words_body a b

theorem same_dimension_body (a b : Slice (Usize × I64)) (s : Bool) (i : Usize)
    (hi : i.val ≤ a.len.val) (hs : s = true → a.len.val = b.len.val) :
    ir.syntax.same_dimension_loop.body a b s i ⦃ BodyPost a b s i ⦄ := by
  unfold ir.syntax.same_dimension_loop.body
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]; exact BodyPost.stop a b i
  · simp only [ite_true]
    split_ifs with h
    · step as ⟨x1, x2, hx⟩
      step as ⟨y1, y2, hy⟩
      have ha := get?_of_index a i (x1, x2) h (fun _ => hx)
      have hb := get?_of_index b i (y1, y2) (by scalar_tac) (fun _ => hy)
      split_ifs with h1
      · step as ⟨i', hi'⟩
        refine BodyPost.next a b i i' _ h hi' ?_
        rw [ha, hb]; simp [h1]
      · step as ⟨i', hi'⟩
        refine BodyPost.next a b i i' _ h hi' ?_
        rw [ha, hb]; simp [h1]
    · simp only [spec_ok]; exact BodyPost.last a b i h

theorem same_dimension_spec (a b : Slice (Usize × I64)) :
    ir.syntax.same_dimension a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold ir.syntax.same_dimension
  exact same_slice_spec (loopf := ir.syntax.same_dimension_loop)
    (body := ir.syntax.same_dimension_loop.body) (fun _ _ _ _ => rfl) same_dimension_body a b

theorem vec_eq_iff {α : Type} (x y : alloc.vec.Vec α) : x = y ↔ x.val = y.val := by
  constructor
  · rintro rfl; rfl
  · intro h
    rw [← alloc.vec.Vec.val_from x x.property, ← alloc.vec.Vec.val_from y y.property]
    simp only [h]

theorem same_meas_spec (a b : ir.syntax.Meas) :
    ir.syntax.same_meas a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold ir.syntax.same_meas
  cases a with
  | Ratio => cases b <;> simp
  | Dimension x =>
    cases b with
    | Ratio => simp
    | Dimension y =>
      simp only
      step with same_dimension_spec as ⟨r, hr⟩
      rw [hr]
      simp [ir.syntax.Meas.Dimension.injEq, vec_eq_iff]

theorem same_range_of_spec (a b : ir.syntax.RangeOf) :
    ir.syntax.same_range_of a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold ir.syntax.same_range_of
  cases a with
  | Number => cases b <;> simp
  | Measure x =>
    cases b with
    | Number => simp
    | Measure y =>
      step with same_meas_spec as ⟨r, hr⟩
      rw [hr]; simp

theorem same_part_spec (a b : ir.syntax.Part) :
    ir.syntax.same_part a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold ir.syntax.same_part
  cases a with
  | Measure x =>
    cases b with
    | Measure y =>
      step with same_meas_spec as ⟨r, hr⟩
      rw [hr]; simp
    | _ => simp
  | _ => cases b <;> simp

theorem same_key_part_spec (a b : ir.syntax.KeyPart) :
    ir.syntax.same_key_part a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold ir.syntax.same_key_part
  cases a with
  | Plain x =>
    cases b with
    | Plain y =>
      step with same_part_spec as ⟨r, hr⟩
      rw [hr]; simp
    | Range _ => simp
  | Range x =>
    cases b with
    | Plain _ => simp
    | Range y =>
      step with same_part_spec as ⟨r, hr⟩
      rw [hr]; simp

theorem same_elem_spec (a b : ir.syntax.Elem) :
    ir.syntax.same_elem a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold ir.syntax.same_elem
  cases a with
  | Measure x =>
    cases b with
    | Measure y =>
      step with same_meas_spec as ⟨r, hr⟩
      rw [hr]; simp
    | _ => simp
  | Range x =>
    cases b with
    | Range y =>
      step with same_range_of_spec as ⟨r, hr⟩
      rw [hr]; simp
    | _ => simp
  | Inst x =>
    cases b with
    | Inst y =>
      simp only
      step with same_ids_spec as ⟨r, hr⟩
      rw [hr]; simp [vec_eq_iff]
    | _ => simp
  | Row x =>
    cases b with
    | Row y => simp [lift, scalar_eq_iff]
    | _ => simp
  | _ => cases b <;> simp

theorem same_key_parts_body (a b : Slice ir.syntax.KeyPart) (s : Bool) (i : Usize)
    (hi : i.val ≤ a.len.val) (hs : s = true → a.len.val = b.len.val) :
    ir.syntax.same_key_parts_loop.body a b s i ⦃ BodyPost a b s i ⦄ := by
  unfold ir.syntax.same_key_parts_loop.body
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]; exact BodyPost.stop a b i
  · simp only [ite_true]
    split_ifs with h
    · step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step with same_key_part_spec as ⟨e, he⟩
      step as ⟨i', hi'⟩
      have ha := get?_of_index a i x h (fun _ => hx)
      have hb := get?_of_index b i y (by scalar_tac) (fun _ => hy)
      refine BodyPost.next a b i i' _ h hi' ?_
      rw [ha, hb, he]; simp
    · simp only [spec_ok]; exact BodyPost.last a b i h

theorem same_key_parts_spec (a b : Slice ir.syntax.KeyPart) :
    ir.syntax.same_key_parts a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold ir.syntax.same_key_parts
  exact same_slice_spec (loopf := ir.syntax.same_key_parts_loop)
    (body := ir.syntax.same_key_parts_loop.body) (fun _ _ _ _ => rfl) same_key_parts_body a b

theorem same_ty_spec (a b : ir.syntax.Ty) :
    ir.syntax.same_ty a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold ir.syntax.same_ty
  cases a with
  | Elem x =>
    cases b with
    | Elem y =>
      step with same_elem_spec as ⟨r, hr⟩
      rw [hr]; simp
    | _ => simp
  | List x =>
    cases b with
    | List y =>
      step with same_elem_spec as ⟨r, hr⟩
      rw [hr]; simp
    | _ => simp
  | Keyed s p =>
    cases b with
    | Keyed t q =>
      simp only
      step with same_ids_spec as ⟨b1, hb1⟩
      split_ifs with h
      · simp only [h, true_iff] at hb1
        step with same_key_parts_spec as ⟨r, hr⟩
        simp [deref_val, vec_eq_iff] at hb1 hr ⊢
        rw [hr]
        simp [hb1]
      · simp only [spec_ok]
        simp only [Bool.not_eq_true] at h
        simp only [h, Bool.false_eq_true, false_iff] at hb1 ⊢
        intro he
        injection he with h1 h2
        exact hb1 (by simp [deref_val, h1])
    | _ => simp

theorem same_op_spec (a b : ir.syntax.Op) :
    ir.syntax.same_op a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold ir.syntax.same_op ir.syntax.op_number
  cases a <;> cases b <;> simp [scalar_eq_iff]

theorem same_direction_spec (a b : ir.syntax.Direction) :
    ir.syntax.same_direction a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold ir.syntax.same_direction
  cases a <;> cases b <;> simp

theorem same_arguments_body (a b : Slice ir.program.Argument) (s : Bool) (i : Usize) (hi : i.val ≤ a.len.val)
    (hs : s = true → a.len.val = b.len.val) :
    ir.program.same_arguments_loop.body a b s i ⦃ BodyPost a b s i ⦄ := by
  unfold ir.program.same_arguments_loop.body
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]; exact BodyPost.stop a b i
  · simp only [ite_true]
    split_ifs with h
    · step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have ha := get?_of_index a i x h (fun _ => hx)
      have hb := get?_of_index b i y (by scalar_tac) (fun _ => hy)
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      split_ifs <;> (step as ⟨i', hi'⟩; refine BodyPost.next a b i i' _ h hi' ?_; rw [ha, hb]; clear hx hy ha hb; simp_all [scalar_eq_iff])
    · simp only [spec_ok]; exact BodyPost.last a b i h

theorem same_arguments_spec (a b : Slice ir.program.Argument) :
    ir.program.same_arguments a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold ir.program.same_arguments
  exact same_slice_spec (loopf := ir.program.same_arguments_loop) (body := ir.program.same_arguments_loop.body)
    (fun _ _ _ _ => rfl) same_arguments_body a b

theorem same_factors_body (a b : Slice ir.program.Factor) (s : Bool) (i : Usize) (hi : i.val ≤ a.len.val)
    (hs : s = true → a.len.val = b.len.val) :
    ir.program.same_factors_loop.body a b s i ⦃ BodyPost a b s i ⦄ := by
  unfold ir.program.same_factors_loop.body
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]; exact BodyPost.stop a b i
  · simp only [ite_true]
    split_ifs with h
    · step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have ha := get?_of_index a i x h (fun _ => hx)
      have hb := get?_of_index b i y (by scalar_tac) (fun _ => hy)
      obtain ⟨x1, x2, x3, x4⟩ := x
      obtain ⟨y1, y2, y3, y4⟩ := y
      split_ifs <;> (step as ⟨i', hi'⟩; refine BodyPost.next a b i i' _ h hi' ?_; rw [ha, hb]; clear hx hy ha hb; simp_all [scalar_eq_iff])
    · simp only [spec_ok]; exact BodyPost.last a b i h

theorem same_factors_spec (a b : Slice ir.program.Factor) :
    ir.program.same_factors a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold ir.program.same_factors
  exact same_slice_spec (loopf := ir.program.same_factors_loop) (body := ir.program.same_factors_loop.body)
    (fun _ _ _ _ => rfl) same_factors_body a b

theorem same_branches_body (a b : Slice ir.program.Branch) (s : Bool) (i : Usize) (hi : i.val ≤ a.len.val)
    (hs : s = true → a.len.val = b.len.val) :
    ir.program.same_branches_loop.body a b s i ⦃ BodyPost a b s i ⦄ := by
  unfold ir.program.same_branches_loop.body
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]; exact BodyPost.stop a b i
  · simp only [ite_true]
    split_ifs with h
    · step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have ha := get?_of_index a i x h (fun _ => hx)
      have hb := get?_of_index b i y (by scalar_tac) (fun _ => hy)
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      split_ifs <;> (step as ⟨i', hi'⟩; refine BodyPost.next a b i i' _ h hi' ?_; rw [ha, hb]; clear hx hy ha hb; simp_all [scalar_eq_iff])
    · simp only [spec_ok]; exact BodyPost.last a b i h

theorem same_branches_spec (a b : Slice ir.program.Branch) :
    ir.program.same_branches a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold ir.program.same_branches
  exact same_slice_spec (loopf := ir.program.same_branches_loop) (body := ir.program.same_branches_loop.body)
    (fun _ _ _ _ => rfl) same_branches_body a b

theorem same_option_spec (a b : Option Usize) :
    ir.program.same_option a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold ir.program.same_option
  cases a <;> cases b <;> simp [scalar_eq_iff]

end Lemma.Link.Encode
