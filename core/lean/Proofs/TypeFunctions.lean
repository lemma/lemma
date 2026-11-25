import Proofs.Types

/-! How checks are put together, and the functions on types (`core/src/ir/types.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open ir.program evaluation.request Specification

/-! ## How checks are put together -/

/-- How `a && b` is translated, when both are calls. -/
theorem and_spec {x y : Result Bool} {P Q : Prop} (hx : x ⦃ b => b = true ↔ P ⦄)
    (hy : P → y ⦃ b => b = true ↔ Q ⦄) :
    (do let b ← x; if b = true then y else ok false) ⦃ b => b = true ↔ P ∧ Q ⦄ := by
  step with hx as ⟨b, hb⟩
  split_ifs with h
  · have hp := hb.mp h
    refine spec_mono (hy hp) fun c hc => ?_
    rw [hc]
    exact ⟨fun hq => ⟨hp, hq⟩, fun hq => hq.2⟩
  · have hp : ¬ P := fun hp => h (hb.mpr hp)
    simp [hp]

/-- How `a && b` is translated, when the first is a comparison. -/
theorem guard_spec {c : Prop} [Decidable c] {y : Result Bool} {Q : Prop}
    (hy : c → y ⦃ b => b = true ↔ Q ⦄) :
    (if c then y else ok false) ⦃ b => b = true ↔ c ∧ Q ⦄ := by
  split_ifs with h
  · refine spec_mono (hy h) fun b hb => ?_
    rw [hb]
    exact ⟨fun hq => ⟨h, hq⟩, fun hq => hq.2⟩
  · simp [h]

/-- How `a || b` is translated, when both are calls. -/
theorem or_spec {x y : Result Bool} {P Q : Prop} (hx : x ⦃ b => b = true ↔ P ⦄)
    (hy : ¬ P → y ⦃ b => b = true ↔ Q ⦄) :
    (do let b ← x; if b = true then ok true else y) ⦃ b => b = true ↔ P ∨ Q ⦄ := by
  step with hx as ⟨b, hb⟩
  split_ifs with h
  · simp [hb.mp h]
  · have hp : ¬ P := fun hp => h (hb.mpr hp)
    refine spec_mono (hy hp) fun c hc => ?_
    rw [hc]
    exact ⟨.inr, fun hq => hq.resolve_left hp⟩

/-- A check of the element at an index, if there is one. -/
theorem at_spec {T : Type} (v : alloc.vec.Vec T) (i : Usize) {f : T → Result Bool}
    {P : T → Prop} (hf : ∀ a, v.val[i.val]? = some a → f a ⦃ b => b = true ↔ P a ⦄) :
    (if i < alloc.vec.Vec.len v then do
      let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i
      f a
    else ok false) ⦃ b => b = true ↔ ∃ a, v.val[i.val]? = some a ∧ P a ⦄ := by
  split_ifs with h
  · have hi : i.val < v.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hi
    step as ⟨a, ha⟩
    rw [← ha] at hg
    refine spec_mono (hf a hg) fun b hb => ?_
    rw [hb, hg]
    simp
  · have hi : v.val.length ≤ i.val := by scalar_tac
    simp [List.getElem?_eq_none hi]

/-- The element at an index that is in range. -/
theorem index_eq {T : Type} {v : alloc.vec.Vec T} {i : Usize} {a : T}
    (h : v.val[i.val]? = some a) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok a := by
  obtain ⟨hi, ha⟩ := List.getElem?_eq_some_iff.mp h
  have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ b => b = a ⦄ := by
    step as ⟨b, hb⟩
    rw [hb, ← ha]
  obtain ⟨b, hb, rfl⟩ := spec_imp_exists hs
  exact hb

theorem index_usize_eq {T : Type} {v : alloc.vec.Vec T} {i : Usize} {a : T}
    (h : v.val[i.val]? = some a) : alloc.vec.Vec.index_usize v i = ok a := by
  rw [← index_eq h, alloc.vec.Vec.index_slice_index]

/-- A loop that checks every element of a slice. -/
theorem each_spec {α F : Type} {inst : core.ops.function.Fn F Usize Bool} {holds : F}
    (s : Slice α) (g : α → Result Bool) {P : α → Prop}
    (hg : ∀ a ∈ s.val, g a ⦃ b => b = true ↔ P a ⦄)
    (hcall : ∀ i, inst.call holds i = (do let a ← Slice.index_usize s i; g a) := by
      intro; rfl) :
    math.loops.all inst (Slice.len s) holds
      ⦃ r => r = true ↔ ∀ a ∈ s.val, P a ⦄ := by
  refine all_elements_spec s (inst.call holds) (fun i hi => ?_) fun _ => rfl
  rw [hcall]
  step as ⟨a, ha⟩
  rw [← ha]
  exact hg a (ha ▸ List.getElem_mem hi)

/-- What is found at an index is found in the elements. -/
theorem findSome_range {α β : Type} (l : List α) (h : α → Option β) :
    (List.range l.length).findSome? (fun i => l[i]?.bind h) = l.findSome? h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.findSome?_cons, List.findSome?_map,
      List.findSome?_cons]
    simp only [List.getElem?_cons_zero, Option.bind_some, Function.comp_def, Nat.succ_eq_add_one,
      List.getElem?_cons_succ, ih]

theorem findSome_if {α β : Type} (l : List α) (q : α → Bool) (g : α → β) :
    l.findSome? (fun a => if q a then some (g a) else none) = (l.find? q).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons, List.find?_cons, ih]
    cases q a <;> rfl

/-- Every element is above the one before it exactly when they all ascend. -/
theorem ascending_iff {α : Type} (l : List α) (f : α → Nat) :
    (∀ i, ∀ h : i < l.length, i = 0 ∨ f l[i - 1] < f l[i]) ↔
      l.Pairwise (fun a b => f a < f b) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    induction j with
    | zero => omega
    | succ j ih =>
      have hs : f l[j] < f l[j + 1] := by
        rcases h (j + 1) hj with h | h
        · omega
        · exact h
      rcases Nat.lt_or_ge i j with hl | hl
      · exact Nat.lt_trans (ih (by omega) hl) hs
      · have : i = j := by omega
        subst this
        exact hs
  · intro h i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact .inl h0
    · exact .inr (h (i - 1) i (by omega) hi (by omega))

theorem isSome_iff {α : Type} (o : Option α) : core.option.Option.is_some o = true ↔ o ≠ none := by
  cases o <;> simp

theorem isNone_iff {α : Type} (o : Option α) : core.option.Option.is_none o = true ↔ o = none := by
  cases o <;> simp

/-! ## Types (4) -/

@[simp] theorem same_eq (a b : Kind) : ir.types.same a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [ir.types.same, ir.types.index]

@[step]
theorem same_spec (a b : Kind) : ir.types.same a b ⦃ r => r = true ↔ a = b ⦄ := by simp

@[simp] theorem base_kind_eq (b : Base) : ir.types.base_kind b = ok (baseKind b) := by
  cases b <;> rfl

theorem same_kind_eq (a : Option Kind) (b : Kind) :
    ir.types.same_kind a b = ok (decide (a = some b)) := by
  cases a <;> simp [ir.types.same_kind]

theorem is_kind_spec (b : Base) (k : Kind) :
    ir.types.is_kind b k ⦃ r => r = true ↔ baseKind b = some k ⦄ := by
  simp [ir.types.is_kind, same_kind_eq]

theorem base_kind_fits (a b : Base) (k : Kind) (ha : baseKind a = some k) :
    baseKind b = some k ↔ BaseFits a b := by
  cases a <;> simp only [baseKind, reduceCtorEq, Option.some.injEq] at ha <;> subst ha <;>
    cases b <;> simp only [baseKind, reduceCtorEq, Option.some.injEq, false_iff, true_iff] <;>
    first | constructor | (intro h; cases h)

/-- The kind of the ends of a range, when they are scalars. -/
@[simp] theorem end_kind_eq (x : EndType) : ir.types.end_kind x = ok (baseKind (endBase x)) := by
  cases x <;> rfl

theorem is_end_kind_spec (x : EndType) (k : Kind) :
    ir.types.is_end_kind x k ⦃ r => r = true ↔ baseKind (endBase x) = some k ⦄ := by
  simp [ir.types.is_end_kind, same_kind_eq]

theorem endFits_iff (x y : EndType) : EndFits x y ↔ BaseFits (endBase x) (endBase y) := by
  constructor
  · rintro (_ | _ | _ | _ | h)
    exacts [.number, .ratio, .date, .time, .measure h]
  · intro h
    cases x <;> cases y <;> simp only [endBase] at h <;> cases h
    exacts [.number, .ratio, .date, .time, .measure ‹_›]

theorem row_fits_spec (d : Usize) (b : Base) :
    ir.types.row_fits d b ⦃ r => r = true ↔ BaseFits (.Row d) b ⦄ := by
  unfold ir.types.row_fits
  cases b with
  | Instance es =>
    refine spec_mono (is_among_spec (alloc.vec.Vec.deref es) d) fun r hr => ?_
    rw [hr, deref_val]
    exact ⟨.rowInstance, fun h => by cases h; assumption⟩
  | Row other =>
    simp only [spec_ok, decide_eq_true_eq]
    exact ⟨fun h => h ▸ .row, fun h => by cases h; rfl⟩
  | _ => simp; intro h; cases h

theorem same_root_spec (a b : Root) : ir.types.same_root a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp [ir.types.same_root]

theorem same_labels_spec (a b : Slice Usize) (h : a.val.length = b.val.length) :
    ir.types.same_labels a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold ir.types.same_labels
  refine spec_mono (all_loop_spec (Slice.len a) (ir.types.same_label a b)
    (P := fun i => a.val[i]? = b.val[i]?) (fun i hi => ?_)) fun r hr => ?_
  · have ha : i.val < a.val.length := by scalar_tac
    have hb : i.val < b.val.length := by omega
    unfold ir.types.same_label
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, ← hx, ← hy]
    simp
  · rw [hr]
    constructor
    · intro hi
      refine List.ext_getElem? fun i => ?_
      rcases Nat.lt_or_ge i a.val.length with hl | hl
      · exact hi i (by simpa using hl)
      · rw [List.getElem?_eq_none hl, List.getElem?_eq_none (by omega)]
    · intro he i _
      rw [he]

/-- 3.3: the paths are equal, and the instances of the first are of the definitions of the
second. -/
@[step]
theorem path_fits_spec (a b : Path) : ir.types.path_fits a b ⦃ r => r = true ↔ PathFits a b ⦄ := by
  unfold ir.types.path_fits PathFits
  refine and_spec (same_root_spec a.root b.root) fun _ => ?_
  simp only
  split_ifs with h
  · have hl : a.labels.val.length = b.labels.val.length := by scalar_tac
    have h1 := same_labels_spec (alloc.vec.Vec.deref a.labels) (alloc.vec.Vec.deref b.labels)
      (by simpa using hl)
    have h2 := is_subset_spec (alloc.vec.Vec.deref a.definitions)
      (alloc.vec.Vec.deref b.definitions)
    rw [deref_val, deref_val] at h1 h2
    exact and_spec h1 fun _ => h2
  · have hl : ¬ a.labels.val = b.labels.val := by
      intro he
      have := congrArg List.length he
      scalar_tac
    simp [hl]

@[step]
theorem is_unowned_spec (a : Owned) : ir.types.is_unowned a ⦃ r => r = true ↔ a = .None ⦄ := by
  cases a <;> simp [ir.types.is_unowned]

/-- The origin is a path. -/
@[step]
theorem is_by_spec (a : Owned) : ir.types.is_by a ⦃ r => r = true ↔ IsBy a ⦄ := by
  cases a <;> simp [ir.types.is_by, IsBy]

/-- 4.2: `≼` on origins. -/
@[step]
theorem owned_fits_spec (a b : Owned) :
    ir.types.owned_fits a b ⦃ r => r = true ↔ OwnedFits a b ⦄ := by
  unfold ir.types.owned_fits
  cases b with
  | None =>
    refine spec_mono (is_unowned_spec a) fun r hr => ?_
    rw [hr]
    exact ⟨fun h => h ▸ .none, fun h => by cases h; rfl⟩
  | Several => simpa using OwnedFits.several
  | By path =>
    unfold ir.types.is_owned_by
    cases a with
    | By a =>
      refine spec_mono (path_fits_spec a path) fun r hr => ?_
      rw [hr]
      exact ⟨.by', fun h => by cases h; assumption⟩
    | _ => simp; intro h; cases h

/-- The origin is that of the other, or none. -/
@[step]
theorem is_owned_as_spec (a b : Owned) :
    ir.types.is_owned_as a b ⦃ r => r = true ↔ a = .None ∨ OwnedFits a b ⦄ :=
  or_spec (is_unowned_spec a) fun _ => owned_fits_spec a b

/-- 4.2: the type makes the units of the other available. -/
@[step]
theorem units_fit_spec (a b : MeasureType) :
    ir.types.units_fit a b ⦃ r => r = true ↔ UnitsFit a b ⦄ := by
  have h := is_subset_spec (alloc.vec.Vec.deref b.units) (alloc.vec.Vec.deref a.units)
  rw [deref_val, deref_val] at h
  exact guard_spec fun _ => h

/-- 4.2: `≼` on measure types. -/
@[step]
theorem measure_fits_spec (a b : MeasureType) :
    ir.types.measure_fits a b ⦃ r => r = true ↔ MeasureFits a b ⦄ := by
  have h := is_subset_spec (alloc.vec.Vec.deref b.units) (alloc.vec.Vec.deref a.units)
  rw [deref_val, deref_val] at h
  refine spec_mono (guard_spec fun _ => and_spec h fun _ => owned_fits_spec a.owned b.owned)
    fun r hr => ?_
  rw [hr, MeasureFits, UnitsFit, and_assoc]

theorem measure_base_fits_spec (a : MeasureType) (b : Base) :
    ir.types.measure_base_fits a b ⦃ r => r = true ↔ BaseFits (.Measure a) b ⦄ := by
  unfold ir.types.measure_base_fits
  cases b with
  | Measure m =>
    refine spec_mono (measure_fits_spec a m) fun r hr => ?_
    rw [hr]
    exact ⟨.measure, fun h => by cases h; assumption⟩
  | _ => simp; intro h; cases h

theorem end_measure_fits_spec (a : MeasureType) (b : EndType) :
    ir.types.end_measure_fits a b ⦃ r => r = true ↔ BaseFits (.Measure a) (endBase b) ⦄ := by
  unfold ir.types.end_measure_fits
  cases b with
  | Measure m =>
    refine spec_mono (measure_fits_spec a m) fun r hr => ?_
    rw [hr]
    exact ⟨.measure, fun h => by cases h; assumption⟩
  | _ => simp [endBase]; intro h; cases h

/-- 4.2: `≼` on the types of ends. -/
@[step]
theorem end_fits_spec (a b : EndType) : ir.types.end_fits a b ⦃ r => r = true ↔ EndFits a b ⦄ := by
  unfold ir.types.end_fits
  rw [endFits_iff]
  cases a with
  | Measure m => exact end_measure_fits_spec m b
  | _ =>
    refine spec_mono (is_end_kind_spec b _) fun r hr => ?_
    rw [hr]
    exact base_kind_fits _ _ _ rfl

/-- The type of an end fits a type that is of no lists. -/
theorem end_base_fits_spec (a : EndType) (b : Base) :
    ir.types.end_base_fits a b ⦃ r => r = true ↔ BaseFits (endBase a) b ⦄ := by
  unfold ir.types.end_base_fits
  cases a with
  | Measure m => exact measure_base_fits_spec m b
  | _ =>
    refine spec_mono (is_kind_spec b _) fun r hr => ?_
    rw [hr]
    exact base_kind_fits _ _ _ rfl

/-- A type that is of no lists fits that of an end. -/
theorem base_end_fits_spec (a : Base) (b : EndType) :
    ir.types.base_end_fits a b ⦃ r => r = true ↔ BaseFits a (endBase b) ⦄ := by
  unfold ir.types.base_end_fits
  cases a with
  | Measure m => exact end_measure_fits_spec m b
  | Number =>
    exact spec_mono (is_end_kind_spec b _) fun r hr => hr.trans (base_kind_fits _ _ _ rfl)
  | Ratio =>
    exact spec_mono (is_end_kind_spec b _) fun r hr => hr.trans (base_kind_fits _ _ _ rfl)
  | Date =>
    exact spec_mono (is_end_kind_spec b _) fun r hr => hr.trans (base_kind_fits _ _ _ rfl)
  | Time =>
    exact spec_mono (is_end_kind_spec b _) fun r hr => hr.trans (base_kind_fits _ _ _ rfl)
  | _ => cases b <;> simp [endBase] <;> intro h <;> cases h

/-- Two slices whose elements are the same at every index are equal. -/
theorem ext_range {T : Type} {a b : List T} (h : a.length = b.length) :
    (∀ i, i < a.length → a[i]? = b[i]?) ↔ a = b := by
  constructor
  · intro hi
    refine List.ext_getElem? fun i => ?_
    rcases Nat.lt_or_ge i a.length with hl | hl
    · exact hi i hl
    · rw [List.getElem?_eq_none hl, List.getElem?_eq_none (by omega)]
  · rintro rfl i _
    rfl

theorem same_key_kind_spec (a b : KeyKind) :
    ir.types.same_key_kind a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold ir.types.same_key_kind
  cases a <;> cases b <;> simp

theorem same_key_parts_spec (a b : Slice KeyPart) (h : a.val.length = b.val.length) :
    ir.types.same_key_parts a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold ir.types.same_key_parts
  refine spec_mono (all_loop_spec (Slice.len a) (ir.types.same_key_part a b)
    (P := fun i => a.val[i]? = b.val[i]?) (fun i hi => ?_)) fun r hr => ?_
  · have ha : i.val < a.val.length := by scalar_tac
    have hb : i.val < b.val.length := by omega
    unfold ir.types.same_key_part
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, ← hx, ← hy]
    have hxy : x = y ↔ x.kind = y.kind ∧ x.range = y.range := by
      cases x; cases y; simp
    rw [Option.some.injEq, hxy]
    exact and_spec (same_key_kind_spec x.kind y.kind) fun _ => by simp
  · rw [hr, ← ext_range h]
    simp

theorem key_fits_spec (a b : IndexType) :
    ir.types.key_fits a b ⦃ r => r = true ↔ KeyFits a b ⦄ := by
  unfold ir.types.key_fits KeyFits
  have h1 := is_subset_spec (alloc.vec.Vec.deref a.definitions) (alloc.vec.Vec.deref b.definitions)
  rw [deref_val, deref_val] at h1
  refine and_spec h1 fun _ => ?_
  simp only
  split_ifs with h
  · have hl : a.key.val.length = b.key.val.length := by scalar_tac
    have h2 := same_key_parts_spec (alloc.vec.Vec.deref a.key) (alloc.vec.Vec.deref b.key)
      (by simpa using hl)
    rwa [deref_val, deref_val] at h2
  · have hl : ¬ a.key.val = b.key.val := by
      intro he
      have := congrArg List.length he
      scalar_tac
    simp [hl]

theorem index_fits_spec (a b : IndexType) :
    ir.types.index_fits a b ⦃ r => r = true ↔ IndexFits a b ⦄ := by
  unfold ir.types.index_fits IndexFits
  have h : a.length ≤ b.length ↔ a.length.val ≤ b.length.val := by scalar_tac
  split_ifs with hl
  · refine spec_mono (key_fits_spec a b) fun r hr => ?_
    rw [hr]
    exact ⟨fun hk => ⟨h.mp hl, hk⟩, And.right⟩
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact fun hk => hl (h.mpr hk.1)

@[step]
theorem base_fits_spec (a b : Base) : ir.types.base_fits a b ⦃ r => r = true ↔ BaseFits a b ⦄ := by
  unfold ir.types.base_fits
  cases a with
  | Instance ds =>
    unfold ir.types.instance_fits
    cases b with
    | Instance es =>
      step as ⟨r, hr⟩
      rw [hr, deref_val, deref_val]
      exact ⟨.instance', fun h => by cases h; assumption⟩
    | _ => simp; intro h; cases h
  | Row d => exact row_fits_spec d b
  | Measure m => exact measure_base_fits_spec m b
  | Range x =>
    unfold ir.types.range_fits
    cases b with
    | Range y =>
      refine spec_mono (end_fits_spec x y) fun r hr => ?_
      rw [hr]
      exact ⟨.range, fun h => by cases h; assumption⟩
    | _ => simp; intro h; cases h
  | Index x =>
    unfold ir.types.index_base_fits
    cases b with
    | Index y =>
      refine spec_mono (index_fits_spec x y) fun r hr => ?_
      rw [hr]
      exact ⟨.index, fun h => by cases h; assumption⟩
    | _ => simp; intro h; cases h
  | _ =>
    refine spec_mono (is_kind_spec b _) fun r hr => ?_
    rw [hr]
    exact base_kind_fits _ _ _ rfl

@[step]
theorem is_at_most_spec (n : Usize) (o : Option Usize) :
    ir.types.fits_in n o ⦃ r => r = true ↔ ListFits (some n) o ⦄ := by
  unfold ir.types.fits_in ListFits
  cases o <;> simp

@[step]
theorem list_fits_spec (a b : Option Usize) :
    ir.types.list_fits a b ⦃ r => r = true ↔ ListFits a b ⦄ := by
  unfold ir.types.list_fits
  cases a with
  | none => cases b <;> simp [ListFits]
  | some n => exact is_at_most_spec n b

/-- `T ≼ T'` (4.2). -/
@[step]
theorem type_fits_spec (a b : Ty) : ir.types.fits a b ⦃ r => r = true ↔ Specification.Subtype a b ⦄ :=
  and_spec (list_fits_spec _ _) fun _ => base_fits_spec _ _

@[step]
theorem is_rowless_spec (T : Ty) : ir.types.is_rowless T ⦃ r => r = true ↔ Rowless T ⦄ := by
  unfold ir.types.is_rowless Rowless
  cases T.base <;> simp

@[step]
theorem is_row_spec (T : Ty) : ir.types.is_row T ⦃ r => r = true ↔ ¬ Rowless T ⦄ := by
  unfold ir.types.is_row
  step as ⟨b, hb⟩
  simp [← hb]

/-- The elements of the first type, which is of lists, fit the second (4.2). -/
@[step]
theorem element_fits_spec (a b : Ty) :
    ir.types.element_fits a b ⦃ r => r = true ↔ ElementFits a b ⦄ := by
  unfold ir.types.element_fits ElementFits
  simp only [isSome_iff, isNone_iff]
  exact guard_spec fun _ => guard_spec fun _ => base_fits_spec _ _

/-- The first type is of elements of the second, which is of lists (4.2). -/
@[step]
theorem is_item_of_spec (a b : Ty) :
    ir.types.is_item_of a b ⦃ r => r = true ↔ ItemFits a b ⦄ := by
  unfold ir.types.is_item_of ItemFits
  simp only [isSome_iff, isNone_iff]
  exact guard_spec fun _ => guard_spec fun _ => base_fits_spec _ _

theorem listFits_length (n : Usize) (T : Ty) :
    ListFits (some n) T.list ↔ T.list ≠ none ∧ n.val ≤ lengthOf T := by
  unfold ListFits lengthOf
  cases T.list <;> simp

/-- Lists of so many of the first type fit the second. -/
@[step]
theorem listed_fits_spec (a : Ty) (n : Usize) (b : Ty) : ir.types.listed_fits a n b
    ⦃ r => r = true ↔ ItemFits a b ∧ n.val ≤ lengthOf b ⦄ := by
  unfold ir.types.listed_fits ItemFits
  simp only [isNone_iff]
  refine spec_mono (and_spec (is_at_most_spec n b.list) fun _ =>
    guard_spec fun _ => base_fits_spec _ _) fun r hr => ?_
  rw [hr, listFits_length]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h3, h1, h4⟩, h2⟩
  · rintro ⟨⟨h3, h1, h4⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- The elements of the first type, which is of lists, fit those of the second. -/
@[step]
theorem elements_fit_spec (a b : Ty) : ir.types.elements_fit a b
    ⦃ r => r = true ↔ a.list ≠ none ∧ b.list ≠ none ∧ BaseFits a.base b.base ⦄ := by
  unfold ir.types.elements_fit
  simp only [isSome_iff]
  exact guard_spec fun _ => guard_spec fun _ => base_fits_spec _ _

/-- The greatest length of the lists of a type. -/
@[step]
theorem length_spec (T : Ty) : ir.types.length T ⦃ r => r.val = lengthOf T ⦄ := by
  unfold ir.types.length lengthOf
  cases T.list <;> simp

/-- 4.1: the definition whose instances the rows of a list type are. -/
@[step]
theorem row_definition_spec (T : Ty) :
    ir.types.row_definition T ⦃ r => r = rowDefinition T ⦄ := by
  unfold ir.types.row_definition rowDefinition
  cases T.list with
  | none => simp
  | some n =>
    unfold ir.types.base_row
    cases T.base with
    | Instance ds =>
      unfold ir.types.only
      simp only
      split_ifs with h
      · have hl : ds.val.length = 1 := by
          rw [← deref_val ds]
          scalar_tac
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
        step as ⟨x, hx⟩
        have : x = a := by simpa [ha] using hx
        simp [ha, this]
      · have hl : ds.val.length ≠ 1 := by
          rw [← deref_val ds]
          scalar_tac
        match hds : ds.val with
        | [] => simp
        | [a] => simp [hds] at hl
        | a :: b :: l => simp
    | _ => simp

@[simp] theorem kind_of_eq (T : Ty) : ir.types.kind_of T = ok (kindOfType T) := by
  unfold ir.types.kind_of kindOfType
  cases T.list <;> simp

@[step]
theorem kind_of_spec (T : Ty) : ir.types.kind_of T ⦃ r => r = kindOfType T ⦄ := by simp

@[step]
theorem is_spec (T : Ty) (k : Kind) : ir.types.is T k ⦃ r => r = true ↔ kindOfType T = some k ⦄ := by
  simp [ir.types.is, same_kind_eq]

/-- The measure type of a base, or of the ends of its ranges. -/
def baseMeasure : Base → Option MeasureType
  | .Measure m => some m
  | .Range (.Measure m) => some m
  | _ => none

theorem base_measure_eq (b : Base) : ir.types.base_measure b = ok (baseMeasure b) := by
  cases b with
  | Range x => cases x <;> rfl
  | _ => rfl

theorem baseMeasure_base (T : Ty) : baseMeasure T.base = measureOf T := by
  unfold baseMeasure measureOf
  rfl

@[step]
theorem base_measure_spec (T : Ty) : ir.types.base_measure T.base ⦃ r => r = measureOf T ⦄ := by
  rw [base_measure_eq, baseMeasure_base]
  simp

/-- The type has no row and no path. -/
@[step]
theorem is_free_spec (T : Ty) : ir.types.is_free T ⦃ r => r = true ↔ Free T ⦄ := by
  unfold ir.types.is_free Free
  refine and_spec (is_rowless_spec T) fun _ => ?_
  unfold ir.types.is_by_path
  rw [base_measure_eq, baseMeasure_base, bind_ok]
  cases measureOf T with
  | none => simp
  | some m =>
    simp only [Option.some.injEq, forall_eq', IsBy]
    cases m.owned <;> simp [ir.types.is_by]

/-- 4.1: the measure type of a type that is of no lists. -/
@[step]
theorem measure_of_spec (T : Ty) :
    ir.types.measure_of T ⦃ r => ∀ m, r = some m ↔ IsMeasure T m ⦄ := by
  unfold ir.types.measure_of IsMeasure
  cases T.list with
  | some n => simp
  | none =>
    simp only
    cases T.base <;> simp [ir.types.own_measure]

/-- The measure type of a base that is no range. -/
theorem own_measure_spec (b : Base) :
    ir.types.own_measure b ⦃ r => ∀ m, r = some m ↔ b = .Measure m ⦄ := by
  cases b <;> simp [ir.types.own_measure]

/-- The type is neither of instances nor of lists of them. -/
@[step]
theorem has_item_base_spec (T : Ty) : ir.types.has_item_base T
    ⦃ r => r = true ↔ Rowless T ∧ ∀ ds, T.base ≠ .Instance ds ⦄ := by
  unfold ir.types.has_item_base ir.types.is_item_base Rowless
  cases T.base <;> simp

/-- The elements of a list type are no instances and no rows. -/
@[step]
theorem has_item_elements_spec (T : Ty) : ir.types.has_item_elements T
    ⦃ r => r = true ↔ T.list ≠ none ∧ Rowless T ∧ ∀ ds, T.base ≠ .Instance ds ⦄ := by
  unfold ir.types.has_item_elements
  simp only [isSome_iff]
  refine guard_spec fun _ => ?_
  exact has_item_base_spec T

/-! ## Ranges (4.1, 7.12) -/

/-- The type is of ranges. -/
theorem is_range_spec (b : Base) : ir.types.is_range b ⦃ r => r = true ↔ ∃ x, b = .Range x ⦄ := by
  cases b <;> simp [ir.types.is_range]

theorem base_ends_spec (b : Base) :
    ir.types.base_ends b ⦃ r => ∀ x, r = some x ↔ b = .Range x ⦄ := by
  cases b <;> simp [ir.types.base_ends]

/-- 4.1: the type of the ends of a range type. -/
@[step]
theorem ends_of_spec (T : Ty) : ir.types.ends_of T ⦃ r => ∀ x, r = some x ↔ IsRange T x ⦄ := by
  unfold ir.types.ends_of IsRange
  cases T.list with
  | some n => simp
  | none =>
    simp only [true_and]
    exact base_ends_spec T.base

theorem end_measure_spec (x : EndType) :
    ir.types.end_measure x ⦃ r => ∀ m, r = some m ↔ x = .Measure m ⦄ := by
  cases x <;> simp [ir.types.end_measure]

/-- The type fits that of the ends of a range type. -/
@[step]
theorem is_end_of_spec (a T : Ty) : ir.types.is_end_of a T
    ⦃ r => r = true ↔ ∃ x, IsRange T x ∧ Specification.Subtype a ⟨none, endBase x⟩ ⦄ := by
  unfold ir.types.is_end_of
  step as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨x, hx, -⟩
    cases (ho x).mpr hx
  | some x =>
    refine spec_mono (guard_spec fun _ => base_end_fits_spec a.base x) fun r hr => ?_
    rw [hr, Option.isNone_iff_eq_none]
    have hx := (ho x).mp rfl
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x, hx, by simp [ListFits, h1], h2⟩
    · rintro ⟨y, hy, h1, h2⟩
      cases (ho y).mpr hy
      refine ⟨?_, h2⟩
      cases hl : a.list with
      | none => rfl
      | some n => simp [hl, ListFits] at h1

/-- The type of the ends of a range type fits. -/
@[step]
theorem ends_fit_spec (T b : Ty) : ir.types.ends_fit T b
    ⦃ r => r = true ↔ b.list = none ∧ ∃ x, IsRange T x ∧ BaseFits (endBase x) b.base ⦄ := by
  unfold ir.types.ends_fit
  step as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨-, x, hx, -⟩
    cases (ho x).mpr hx
  | some x =>
    refine spec_mono (guard_spec fun _ => end_base_fits_spec x b.base) fun r hr => ?_
    rw [hr, Option.isNone_iff_eq_none]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, x, (ho x).mp rfl, h2⟩
    · rintro ⟨h1, y, hy, h2⟩
      cases (ho y).mpr hy
      exact ⟨h1, h2⟩

/-- The ends of a range type are of the kind. -/
@[step]
theorem has_ends_spec (T : Ty) (k : Kind) : ir.types.has_ends T k
    ⦃ r => r = true ↔ ∃ x, IsRange T x ∧ baseKind (endBase x) = some k ⦄ := by
  unfold ir.types.has_ends
  step as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨x, hx, -⟩
    cases (ho x).mpr hx
  | some x =>
    refine spec_mono (is_end_kind_spec x k) fun r hr => ?_
    rw [hr]
    constructor
    · exact fun h => ⟨x, (ho x).mp rfl, h⟩
    · rintro ⟨y, hy, h⟩
      cases (ho y).mpr hy
      exact h

/-- The measure type of the ends of a range type. -/
@[step]
theorem end_measure_of_spec (T : Ty) : ir.types.end_measure_of T
    ⦃ r => ∀ m, r = some m ↔ IsRange T (.Measure m) ⦄ := by
  unfold ir.types.end_measure_of
  step as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok, reduceCtorEq, false_iff]
    intro m hm
    cases (ho _).mpr hm
  | some x =>
    refine spec_mono (end_measure_spec x) fun r hr m => ?_
    rw [hr, ← ho]
    simp

@[simp] theorem same_family_kind_eq (a b : FamilyKind) :
    ir.types.same_family_kind a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> rfl

/-- 3.3: the family is of the kind. -/
@[step]
theorem is_family_kind_spec (p : Program) (f : Usize) (k : FamilyKind) :
    ir.types.is_family_kind (alloc.vec.Vec.deref p.families) f k
      ⦃ r => r = true ↔ FamilyIs p f k ⦄ := by
  unfold ir.types.is_family_kind FamilyIs
  simp only
  split_ifs with h
  · have hf : f.val < p.families.val.length := by
      rw [← deref_val p.families]
      scalar_tac
    step as ⟨family, hx⟩
    rw [List.getElem?_eq_getElem hf]
    simp only [same_family_kind_eq, spec_ok, decide_eq_true_eq, Option.some.injEq]
    simp [hx]
  · have hf : ¬ f.val < p.families.val.length := by
      rw [← deref_val p.families]
      scalar_tac
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hf)]

/-- The type is of instances of the definition. -/
@[step]
theorem has_instance_spec (T : Ty) (d : Usize) : ir.types.has_instance T d
    ⦃ r => r = true ↔ T.list = none ∧ ∃ ds, T.base = .Instance ds ∧ d ∈ ds.val ⦄ := by
  unfold ir.types.has_instance
  simp only [isNone_iff]
  refine guard_spec fun _ => ?_
  unfold ir.types.base_has
  cases T.base with
  | Instance ds =>
    simp only
    step as ⟨r, hr⟩
    simp [hr]
  | _ => simp

@[step]
theorem is_instance_of_spec (T : Ty) (ds : alloc.vec.Vec Usize) :
    ir.types.is_instance_of T (alloc.vec.Vec.deref ds)
      ⦃ r => r = true ↔ T.list = none ∧ BaseFits T.base (.Instance ds) ⦄ := by
  unfold ir.types.is_instance_of
  simp only [isNone_iff]
  refine guard_spec fun _ => ?_
  unfold ir.types.base_within
  cases T.base with
  | Instance own =>
    simp only
    step as ⟨r, hr⟩
    rw [hr, deref_val, deref_val]
    exact ⟨.instance', fun h => by cases h; assumption⟩
  | Row d =>
    simp only
    step as ⟨r, hr⟩
    rw [hr, deref_val]
    exact ⟨.rowInstance, fun h => by cases h; assumption⟩
  | _ => simp; intro h; cases h

@[step]
theorem is_instance_spec (T : Ty) :
    ir.types.is_instance T ⦃ r => r = true ↔ IsInstanceType T ⦄ := by
  unfold ir.types.is_instance IsInstanceType
  cases T.base <;> simp

theorem are_below_spec (ds : Slice Usize) (n : Usize) :
    ir.types.are_below ds n ⦃ r => r = true ↔ ∀ d ∈ ds.val, d.val < n.val ⦄ := by
  unfold ir.types.are_below
  exact each_spec ds (fun d => ok (decide (d < n))) (fun d _ => by simp)

/-- The definitions of a type. -/
theorem are_definitions_spec {p : Program} (ds : Slice Usize) (n : Usize)
    (hn : n.val = p.definitions.val.length) :
    ir.types.are_definitions ds n ⦃ r => r = true ↔ DefinitionsIn p ds.val ⦄ := by
  unfold ir.types.are_definitions DefinitionsIn
  have hascend : ir.types.do_ascend ds ⦃ r => r = true ↔ ds.val.Pairwise fun a b => a.val < b.val ⦄ := by
    unfold ir.types.do_ascend
    refine spec_mono (all_loop_spec (Slice.len ds) (ir.types.comes_after ds)
      (P := fun i => ∀ h : i < ds.val.length, i = 0 ∨ (ds.val[i - 1]).val < (ds.val[i]).val)
      (fun i hi => ?_)) fun r hr => ?_
    · have hi' : i.val < ds.val.length := by scalar_tac
      unfold ir.types.comes_after
      split_ifs with h0
      · have : i.val = 0 := by scalar_tac
        simp [this]
      · have hn0 : i.val ≠ 0 := by scalar_tac
        step as ⟨j, hj⟩
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        have hj' : j.val = i.val - 1 := by scalar_tac
        simp only [decide_eq_true_eq, hx, hy, hj', hn0, false_or]
        exact ⟨fun h _ => by scalar_tac, fun h => by have := h hi'; scalar_tac⟩
    · rw [hr, ← ascending_iff]
      exact ⟨fun h i hi => h i (by simpa using hi) hi, fun h i _ hi => h i hi⟩
  have hb := are_below_spec ds n
  simp only [hn] at hb
  step as ⟨b, he⟩
  cases b with
  | true =>
    have : ds.val = [] := by simpa using he
    simp [this]
  | false =>
    have hne : ds.val ≠ [] := by simpa using he
    simp only [Bool.false_eq_true, ite_false]
    refine spec_mono (and_spec hb fun _ => hascend) fun r hr => ?_
    rw [hr]
    simp [hne]

/-! ## Families (3.3) -/

/-- The term by which a definition gives a scale. -/
@[step]
theorem find_declarer_spec (ds : Slice Declarer) (d : Usize) :
    ir.types.find_declarer ds d ⦃ r => r = declarerOf ds.val d ⦄ := by
  unfold ir.types.find_declarer
  refine spec_mono (find_loop_spec (Slice.len ds) (ir.types.declarer_at ds d)
    (g := fun i => (ds.val[i]?).bind fun a =>
      if a.definition = d then some a.term else none) (fun i hi => ?_)) fun r hr => ?_
  · have hi' : i.val < ds.val.length := by scalar_tac
    unfold ir.types.declarer_at
    step as ⟨a, ha⟩
    rw [List.getElem?_eq_getElem hi', Option.bind_some, ← ha]
    split_ifs <;> simp
  · have hl : (Slice.len ds).val = ds.val.length := by scalar_tac
    rw [hr, hl, findSome_range, declarerOf, ← findSome_if]
    simp

/-- A loop that looks for an element of a slice. -/
theorem some_spec {α F : Type} {inst : core.ops.function.Fn F Usize Bool} {holds : F}
    (s : Slice α) (g : α → Result Bool) {P : α → Prop}
    (hg : ∀ a ∈ s.val, g a ⦃ b => b = true ↔ P a ⦄)
    (hcall : ∀ i, inst.call holds i = (do let a ← Slice.index_usize s i; g a) := by
      intro; rfl) :
    math.loops.any inst (Slice.len s) holds
      ⦃ r => r = true ↔ ∃ a ∈ s.val, P a ⦄ := by
  refine spec_mono (any_loop_spec (Slice.len s) (inst.call holds)
    (P := fun i => ∃ h : i < s.val.length, P s.val[i]) (fun i hi => ?_) fun _ => rfl) fun b hb => ?_
  · have hi' : i.val < s.val.length := by scalar_tac
    rw [hcall]
    step as ⟨a, ha⟩
    refine spec_mono (hg a (ha ▸ List.getElem_mem hi')) fun b hb => ?_
    rw [hb, ha]
    exact ⟨fun h => ⟨hi', h⟩, fun h => h.2⟩
  · rw [hb, ← exists_getElem]
    constructor
    · rintro ⟨i, -, h⟩; exact ⟨i, h⟩
    · rintro ⟨i, h, hp⟩; exact ⟨i, by simpa using h, h, hp⟩

/-- 3.3: the unit of a family has a literal scale. -/
@[step]
theorem is_literal_unit_spec (family : Family) (u : Usize) : ir.types.is_literal_unit family u
    ⦃ r => r = true ↔ ∃ unit, family.units.val[u.val]? = some unit ∧
      ∃ q, unit.scale = .Literal q ⦄ :=
  at_spec family.units u fun unit _ => by
    unfold ir.types.is_literal
    cases unit.scale <;> simp

theorem unitOf_eq {p : Program} {f : Usize} {family : Family}
    (h : p.families.val[f.val]? = some family) (u : Usize) :
    unitOf p f u = family.units.val[u.val]? := by
  simp [unitOf, h]

theorem unitOf_none {p : Program} {f : Usize} (h : p.families.val[f.val]? = none) (u : Usize) :
    unitOf p f u = none := by
  simp [unitOf, h]

theorem isLiteralUnit_iff {p : Program} {f : Usize} {family : Family}
    (h : p.families.val[f.val]? = some family) (u : Usize) :
    IsLiteralUnit p f u ↔ ∃ unit, family.units.val[u.val]? = some unit ∧
      ∃ q, unit.scale = .Literal q := by
  simp [IsLiteralUnit, unitOf_eq h]

theorem is_declared_spec (unit : ir.program.Unit) (d : Usize) : ir.types.is_declared unit d
    ⦃ r => r = true ↔ ∀ ds, unit.scale = .Dynamic ds → declarerOf ds.val d ≠ none ⦄ := by
  unfold ir.types.is_declared
  cases unit.scale with
  | Literal q => simp
  | Dynamic ds =>
    simp only
    step as ⟨o, ho⟩
    rw [ho, deref_val]
    simp [Option.isSome_iff_ne_none]

theorem gives_scale_spec (unit : ir.program.Unit) (d : Usize) : ir.types.gives_scale unit d
    ⦃ r => r = true ↔ ∃ ds, unit.scale = .Dynamic ds ∧ declarerOf ds.val d ≠ none ⦄ := by
  unfold ir.types.gives_scale
  cases unit.scale with
  | Literal q => simp
  | Dynamic ds =>
    simp only
    step as ⟨o, ho⟩
    rw [ho, deref_val]
    simp [Option.isSome_iff_ne_none]

/-- 3.3: the definition is an owner of the family. -/
theorem is_owner_spec {p : Program} {f : Usize} {family : Family}
    (h : p.families.val[f.val]? = some family) (d : Usize) :
    ir.types.is_owner (alloc.vec.Vec.deref family.units) d ⦃ r => r = true ↔ IsOwner p f d ⦄ := by
  unfold ir.types.is_owner
  refine spec_mono (some_spec (alloc.vec.Vec.deref family.units) _
    (fun unit _ => gives_scale_spec unit d)) fun r hr => ?_
  rw [hr, deref_val]
  unfold IsOwner
  simp only [unitOf_eq h]
  constructor
  · rintro ⟨unit, hu, ds, hs, hd⟩
    obtain ⟨n, hn, hg⟩ := List.getElem_of_mem hu
    obtain ⟨u, rfl⟩ := exists_index family.units hn
    exact ⟨u, unit, ds, List.getElem?_eq_some_iff.mpr ⟨hn, hg⟩, hs, hd⟩
  · rintro ⟨u, unit, ds, hu, hs, hd⟩
    exact ⟨unit, List.mem_of_getElem? hu, ds, hs, hd⟩

theorem are_owners_spec {p : Program} {f : Usize} {family : Family}
    (h : p.families.val[f.val]? = some family) (ds : Slice Usize) :
    ir.types.are_owners family ds ⦃ r => r = true ↔ ∀ d ∈ ds.val, IsOwner p f d ⦄ := by
  unfold ir.types.are_owners
  exact each_spec ds (fun d => ir.types.is_owner (alloc.vec.Vec.deref family.units) d)
    (fun d _ => is_owner_spec h d)

theorem is_declared_by_all_spec {family : Family} {u : Usize} {unit : ir.program.Unit}
    (h : family.units.val[u.val]? = some unit) (ds : Slice Usize) :
    ir.types.is_declared_by_all family u ds ⦃ r => r = true ↔ ∀ d ∈ ds.val,
      ∀ xs, unit.scale = .Dynamic xs → declarerOf xs.val d ≠ none ⦄ := by
  unfold ir.types.is_declared_by_all
  exact each_spec ds (fun d => ir.types.is_declared unit d) (fun d _ => is_declared_spec unit d)
    (fun i => by
      change ir.types.is_declared_by family u ds i = _
      unfold ir.types.is_declared_by
      rw [index_eq h, bind_ok])

theorem units_declared_spec {p : Program} {f : Usize} {family : Family}
    (h : p.families.val[f.val]? = some family) (us ds : Slice Usize) :
    ir.types.units_declared family us ds ⦃ r => r = true ↔ ∀ u ∈ us.val,
      u.val < family.units.val.length ∧ ∀ d ∈ ds.val, IsDeclared p f u d ⦄ := by
  unfold ir.types.units_declared
  refine each_spec us (fun u => if u < alloc.vec.Vec.len family.units then
    ir.types.is_declared_by_all family u ds else ok false) (fun u _ => ?_)
  split_ifs with hc
  · have hu : u.val < family.units.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hu
    refine spec_mono (is_declared_by_all_spec hg ds) fun r hr => ?_
    rw [hr]
    unfold IsDeclared
    rw [unitOf_eq h, hg]
    simp [hu]
  · have hu : ¬ u.val < family.units.val.length := by scalar_tac
    simp [hu]

theorem has_literal_spec {p : Program} {f : Usize} {family : Family}
    (h : p.families.val[f.val]? = some family) (us : Slice Usize) :
    ir.types.has_literal family us ⦃ r => r = true ↔ ∃ u ∈ us.val, IsLiteralUnit p f u ⦄ := by
  unfold ir.types.has_literal
  exact some_spec us (fun u => ir.types.is_literal_unit family u) (fun u _ => by
      rw [isLiteralUnit_iff h]
      exact is_literal_unit_spec family u)

/-! ## Well-formed types (4.3) -/

/-- What a type is well formed in is what the scope says. -/
structure IsWithin (p : Program) (scope : Usize) (w : ir.types.Within) : Prop where
  count : w.count.val = p.definitions.val.length
  families : w.families.val = p.families.val
  definition : w.definition = definitionIn p scope
  fields : w.fields.val = fieldsIn p scope
  variables' : w.variables.val = (variablesOf p scope).length

theorem is_root_within_spec {p : Program} {scope : Usize} {w : ir.types.Within}
    (h : IsWithin p scope w) (r : Root) :
    ir.types.is_root_within w r ⦃ b => b = true ↔ RootIn p scope r ⦄ := by
  unfold ir.types.is_root_within
  cases r with
  | Own => simp [RootIn, Option.isSome_iff_ne_none, h.definition]
  | Field l => simp [RootIn, UScalar.lt_equiv, h.fields]
  | Variable k => simp [RootIn, UScalar.lt_equiv, h.variables']

theorem is_owned_within_spec {p : Program} {scope : Usize} {w : ir.types.Within}
    (h : IsWithin p scope w) {m : MeasureType} {family : Family}
    (hf : p.families.val[m.family.val]? = some family)
    (hu : ∀ u ∈ m.units.val, u.val < family.units.val.length) :
    ir.types.is_owned_within w family (alloc.vec.Vec.deref m.units) m.owned
      ⦃ b => b = true ↔ OwnedIn p scope m ⦄ := by
  have hl := has_literal_spec hf (alloc.vec.Vec.deref m.units)
  rw [deref_val] at hl
  unfold ir.types.is_owned_within OwnedIn
  cases ho : m.owned with
  | None => exact hl
  | Several => exact hl
  | By path =>
    have h1 := are_below_spec (alloc.vec.Vec.deref path.definitions) w.count
    have h2 := are_owners_spec hf (alloc.vec.Vec.deref path.definitions)
    have h3 := units_declared_spec hf (alloc.vec.Vec.deref m.units)
      (alloc.vec.Vec.deref path.definitions)
    simp only [deref_val] at h1 h2 h3
    refine and_spec (is_root_within_spec h path.root) fun _ => ?_
    step as ⟨b, hb⟩
    split_ifs with he
    · have : path.definitions.val = [] := by simp_all
      simp [this]
    · have hne : path.definitions.val ≠ [] := by simp_all
      refine spec_mono (and_spec h1 fun _ => and_spec h2 fun _ => h3) fun r hr => ?_
      rw [hr, h.count]
      constructor
      · rintro ⟨a, b, c⟩
        exact ⟨hne, fun d hd => ⟨a d hd, b d hd, fun u hu => (c u hu).2 d hd⟩⟩
      · rintro ⟨-, a⟩
        exact ⟨fun d hd => (a d hd).1, fun d hd => (a d hd).2.1,
          fun u hm => ⟨hu u hm, fun d hd => (a d hd).2.2 u hm⟩⟩

/-- 4.3: the measure type names a family, units of it, and an origin of the scope. -/
theorem is_measure_within_spec {p : Program} {scope : Usize} {w : ir.types.Within}
    (h : IsWithin p scope w) (m : MeasureType) :
    ir.types.is_measure_within w m ⦃ r => r = true ↔ MeasureIn p scope m ⦄ := by
  unfold ir.types.is_measure_within MeasureIn
  simp only
  have hlen : m.family < Slice.len w.families ↔ m.family.val < p.families.val.length := by
    rw [← h.families]
    scalar_tac
  split_ifs with hc
  · have hf : m.family.val < p.families.val.length := hlen.mp hc
    have hg := List.getElem?_eq_getElem hf
    step as ⟨b, hb⟩
    split_ifs with he
    · have : m.units.val = [] := by simp_all
      simp [this]
    · have hne : m.units.val ≠ [] := by simp_all
      have hi : m.family.val < w.families.val.length := by rw [h.families]; exact hf
      step as ⟨family, hx⟩
      have hx : p.families.val[m.family.val]? = some family := by
        rw [← h.families, List.getElem?_eq_getElem hi, hx]
      have h1 := are_below_spec (alloc.vec.Vec.deref m.units) (alloc.vec.Vec.len family.units)
      rw [deref_val] at h1
      refine spec_mono (and_spec h1 fun hu => is_owned_within_spec h hx (by simpa using hu))
        fun r hr => ?_
      rw [hr]
      simp [hne, unitOf_eq hx]
  · have hf : ¬ m.family.val < p.families.val.length := fun hf => hc (hlen.mpr hf)
    have hn : p.families.val[m.family.val]? = none := List.getElem?_eq_none (by omega)
    simp only [spec_ok, Bool.false_eq_true, false_iff, unitOf_none hn]
    rintro ⟨h1, h2, -⟩
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ h1
    exact h2 u hu rfl

/-- 4.3: the key of an index type is well formed. -/
theorem is_key_within_spec {p : Program} {families : Slice Family} (h : families.val = p.families.val)
    (key : Slice KeyPart) :
    ir.types.is_key_within families key ⦃ r => r = true ↔ KeyIn p key.val ⦄ := by
  unfold ir.types.is_key_within
  refine spec_mono (all_loop_spec (Slice.len key) (ir.types.key_part_within families key)
    (P := fun i => ∀ part, key.val[i]? = some part →
      (∀ family, part.kind = .Measure family → family.val < p.families.val.length) ∧
      (part.range = true → i + 1 = key.val.length)) (fun i hi => ?_)) fun r hr => ?_
  · have hk : i.val < key.val.length := by scalar_tac
    unfold ir.types.key_part_within
    step as ⟨x, hx⟩
    have hkind : ir.types.is_kind_within families x.kind ⦃ r => r = true ↔
        ∀ family, x.kind = .Measure family → family.val < p.families.val.length ⦄ := by
      unfold ir.types.is_kind_within
      cases x.kind with
      | Measure f =>
        simp only [spec_ok, KeyKind.Measure.injEq, forall_eq', ← h]
        simp
      | _ => simp
    rw [List.getElem?_eq_getElem hk, ← hx]
    simp only [Option.some.injEq, forall_eq']
    refine and_spec hkind fun _ => ?_
    cases hr : x.range with
    | false => simp
    | true =>
      simp only [ite_true]
      step as ⟨j, hj⟩
      simp only [decide_eq_true_eq]
      constructor <;> intro h <;> scalar_tac
  · rw [hr]
    unfold KeyIn
    constructor
    · intro h i part hp
      have hl := (List.getElem?_eq_some_iff.mp hp).1
      exact h i (by simpa using hl) part hp
    · intro h i _ part hp
      exact h i part hp

/-- 4.3: the type is well formed in a scope. -/
theorem is_well_formed_spec {p : Program} {scope : Usize} {w : ir.types.Within}
    (h : IsWithin p scope w) (T : Ty) :
    ir.types.is_well_formed T w ⦃ r => r = true ↔ WellFormedType p scope T ⦄ := by
  unfold ir.types.is_well_formed WellFormedType
  cases T.base with
  | Instance ds =>
    simp only
    have h1 := are_definitions_spec (alloc.vec.Vec.deref ds) w.count h.count
    rw [deref_val] at h1
    exact h1
  | Row d =>
    unfold ir.types.is_definition
    simp only [h.definition]
    cases definitionIn p scope <;> simp
  | Measure m => exact is_measure_within_spec h m
  | Range x =>
    unfold ir.types.is_end_within
    cases x with
    | Measure m => exact is_measure_within_spec h m
    | _ => simp
  | Index x =>
    simp only
    have h1 := are_definitions_spec (alloc.vec.Vec.deref x.definitions) w.count h.count
    have h2 := is_key_within_spec h.families (alloc.vec.Vec.deref x.key)
    rw [deref_val] at h1 h2
    exact and_spec h1 fun _ => h2
  | _ => simp

/-! ## Indices (4.1) -/

theorem index_base_spec (b : Base) :
    ir.types.index_base b ⦃ r => ∀ x, r = some x ↔ b = .Index x ⦄ := by
  cases b <;> simp [ir.types.index_base]

/-- The type is of indices. -/
theorem index_of_spec (T : Ty) : ir.types.index_of T ⦃ r => ∀ x, r = some x ↔ IsIndex T x ⦄ := by
  unfold ir.types.index_of IsIndex
  cases T.list with
  | some n => simp
  | none =>
    simp only [true_and]
    exact index_base_spec T.base

/-- The type is of indices of one row. -/
theorem is_entry_spec (T : Ty) :
    ir.types.is_entry T ⦃ r => r = true ↔ ∃ x, IsIndex T x ∧ x.length.val ≤ 1 ⦄ := by
  unfold ir.types.is_entry
  have hi := index_of_spec T
  step with hi as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro x hx
    exact absurd ((ho x).mpr hx) (by simp)
  | some x =>
    have hx : IsIndex T x := (ho x).mp rfl
    simp only [spec_ok, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨x, hx, by scalar_tac⟩
    · rintro ⟨y, hy, h⟩
      obtain rfl : y = x := (Option.some.inj ((ho y).mpr hy)).symm
      scalar_tac

@[step]
theorem has_index_spec (T : Ty) :
    ir.types.has_index T ⦃ r => r = true ↔ ∃ x, T.base = .Index x ⦄ := by
  unfold ir.types.has_index
  cases T.base <;> simp [ir.types.index_base]

theorem is_key_kind_spec (o : Option KeyKind) (k : KeyKind) :
    ir.types.is_key_kind o k ⦃ r => r = true ↔ o = some k ⦄ := by
  unfold ir.types.is_key_kind
  cases o with
  | none => simp
  | some a => simpa using same_key_kind_spec a k

theorem base_key_spec (b : Base) : ir.types.base_key b = ok (keyKind b) := by
  cases b <;> rfl

theorem end_key_spec (x : EndType) :
    ir.types.end_key x ⦃ r => keyKind (endBase x) = some r ⦄ := by
  cases x <;> simp [ir.types.end_key, keyKind, endBase]

/-- 6.3: the values of the type match parts of keys. -/
theorem is_key_value_spec (T : Ty) (part : KeyPart) :
    ir.types.is_key_value T part ⦃ r => r = true ↔ KeyValueType T part ⦄ := by
  unfold ir.types.is_key_value KeyValueType
  simp only [isNone_iff]
  refine guard_spec fun _ => ?_
  rw [base_key_spec, Std.bind_ok]
  exact is_key_kind_spec _ _

/-- 6.3: the values of the type are parts of keys. -/
theorem is_key_part_spec (T : Ty) (part : KeyPart) :
    ir.types.is_key_part T part ⦃ r => r = true ↔ KeyPartType T part ⦄ := by
  unfold ir.types.is_key_part KeyPartType
  split_ifs with h
  · unfold ir.types.is_range_key
    have he := ends_of_spec T
    step with he as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro x hx
      exact absurd ((ho x).mpr hx) (by simp)
    | some x =>
      have hx : IsRange T x := (ho x).mp rfl
      have hk := end_key_spec x
      step with hk as ⟨k, hk⟩
      refine spec_mono (same_key_kind_spec k part.kind) fun r hr => ?_
      rw [hr]
      constructor
      · rintro rfl
        exact ⟨x, hx, hk⟩
      · rintro ⟨y, hy, hk'⟩
        have : y = x := by
          have := (ho y).mpr hy
          exact (Option.some.inj this).symm
        subst this
        rw [hk] at hk'
        exact Option.some.inj hk'
  · exact is_key_value_spec T part

/-- The type is of instances of all the definitions. -/
theorem is_instances_spec (T : Ty) (ds : alloc.vec.Vec Usize) :
    ir.types.is_instances T (alloc.vec.Vec.deref ds)
      ⦃ r => r = true ↔ T.list = none ∧ BaseFits (.Instance ds) T.base ⦄ := by
  unfold ir.types.is_instances
  simp only [isNone_iff]
  refine guard_spec fun _ => ?_
  unfold ir.types.instance_fits
  cases T.base with
  | Instance es =>
    step as ⟨r, hr⟩
    rw [hr, deref_val, deref_val]
    exact ⟨.instance', fun h => by cases h; assumption⟩
  | _ => simp; intro h; cases h

theorem is_dynamic_spec (u : ir.program.Unit) : ir.types.is_dynamic u
    ⦃ b => b = true ↔ ∃ ds, u.scale = .Dynamic ds ⦄ := by
  unfold ir.types.is_dynamic
  cases u.scale <;> simp

theorem is_comparison_spec (op : Operator) :
    ir.queries.is_comparison op ⦃ b => b = true ↔ Comparison op ⦄ := by
  cases op <;> simp [ir.queries.is_comparison, Comparison]

end Lemma.Proofs
