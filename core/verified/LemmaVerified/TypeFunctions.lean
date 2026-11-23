import LemmaVerified.Types

/-! How checks are put together, and the functions on types (`core/src/types.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open programs Rules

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
theorem each_spec {α : Type} (s : Slice α) (g : α → Result Bool) {P : α → Prop}
    (hg : ∀ a ∈ s.val, g a ⦃ b => b = true ↔ P a ⦄) (f : Usize → Result Bool)
    (hf : ∀ i, f i = do let a ← Slice.index_usize s i; g a)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (hbody : ∀ all i, body all i =
      if i < Slice.len s then
        if all = true then do
          let all1 ← f i
          let i1 ← i + 1#usize
          ok (cont (all1, i1))
        else ok (done all)
      else ok (done all)) :
    loop (fun x => match x with | (all, i) => body all i) (true, 0#usize)
      ⦃ r => r = true ↔ ∀ a ∈ s.val, P a ⦄ := by
  refine all_elements_spec s f (fun i hi => ?_) body hbody
  rw [hf]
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

/-! ## Types (4) -/

@[simp] theorem same_eq (a b : Kind) : operators.same a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> rfl

@[step]
theorem same_spec (a b : Kind) : operators.same a b ⦃ r => r = true ↔ a = b ⦄ := by simp

@[simp] theorem base_kind_eq (b : Base) : types.base_kind b = ok (baseKind b) := by
  cases b <;> rfl

theorem same_kind_eq (a : Option Kind) (b : Kind) :
    types.same_kind a b = ok (decide (a = some b)) := by
  cases a <;> simp [types.same_kind]

theorem is_kind_spec (b : Base) (k : Kind) :
    types.is_kind b k ⦃ r => r = true ↔ baseKind b = some k ⦄ := by
  simp [types.is_kind, same_kind_eq]

theorem row_fits_spec (d : Usize) (b : Base) :
    types.row_fits d b ⦃ r => r = true ↔ BaseFits (.Row d) b ⦄ := by
  unfold types.row_fits
  cases b with
  | Instance es =>
    refine spec_mono (is_among_spec (alloc.vec.Vec.deref es) d) fun r hr => ?_
    rw [hr, deref_val]
    exact ⟨.rowInstance, fun h => by cases h; assumption⟩
  | Row other =>
    simp only [spec_ok, decide_eq_true_eq]
    exact ⟨fun h => h ▸ .row, fun h => by cases h; rfl⟩
  | _ => simp; intro h; cases h

@[step]
theorem base_fits_spec (a b : Base) : types.base_fits a b ⦃ r => r = true ↔ BaseFits a b ⦄ := by
  unfold types.base_fits
  cases a with
  | Boolean =>
    refine spec_mono (is_kind_spec b _) fun r hr => ?_
    rw [hr]
    cases b <;> simp [baseKind] <;> first | exact .boolean | (intro h; cases h)
  | Number =>
    refine spec_mono (is_kind_spec b _) fun r hr => ?_
    rw [hr]
    cases b <;> simp [baseKind] <;> first | exact .number | (intro h; cases h)
  | Ratio =>
    refine spec_mono (is_kind_spec b _) fun r hr => ?_
    rw [hr]
    cases b <;> simp [baseKind] <;> first | exact .ratio | (intro h; cases h)
  | Instance ds =>
    unfold types.instance_fits
    cases b with
    | Instance es =>
      step as ⟨r, hr⟩
      rw [hr, deref_val, deref_val]
      exact ⟨.instance', fun h => by cases h; assumption⟩
    | _ => simp; intro h; cases h
  | Row d => exact row_fits_spec d b

@[step]
theorem is_at_most_spec (n : Usize) (o : Option Usize) :
    types.is_at_most n o ⦃ r => r = true ↔ ListFits (some n) o ⦄ := by
  unfold types.is_at_most ListFits
  cases o <;> simp

@[step]
theorem list_fits_spec (a b : Option Usize) :
    types.list_fits a b ⦃ r => r = true ↔ ListFits a b ⦄ := by
  unfold types.list_fits
  cases a with
  | none => cases b <;> simp [ListFits]
  | some n => exact is_at_most_spec n b

/-- `T ≼ T'` (4.2). -/
@[step]
theorem type_fits_spec (a b : Ty) : types.fits a b ⦃ r => r = true ↔ Rules.Subtype a b ⦄ :=
  and_spec (list_fits_spec _ _) fun _ => base_fits_spec _ _

@[step]
theorem is_rowless_spec (T : Ty) : types.is_rowless T ⦃ r => r = true ↔ Rowless T ⦄ := by
  unfold types.is_rowless Rowless
  cases T.base <;> simp

@[step]
theorem is_row_spec (T : Ty) : types.is_row T ⦃ r => r = true ↔ ¬ Rowless T ⦄ := by
  unfold types.is_row
  step as ⟨b, hb⟩
  simp [← hb]

/-- The type, read in another instance, fits (6.3, projection). -/
@[step]
theorem lifted_fits_spec (a b : Ty) : types.lifted_fits a b
    ⦃ r => r = true ↔ Rules.Subtype a b ∧ Rowless b ⦄ :=
  and_spec (type_fits_spec a b) fun _ => is_rowless_spec b

theorem isSome_iff {α : Type} (o : Option α) : core.option.Option.is_some o = true ↔ o ≠ none := by
  cases o <;> simp

theorem isNone_iff {α : Type} (o : Option α) : core.option.Option.is_none o = true ↔ o = none := by
  cases o <;> simp

/-- The elements of the first type, which is of lists, fit the second (4.2). -/
@[step]
theorem element_fits_spec (a b : Ty) :
    types.element_fits a b ⦃ r => r = true ↔ ElementFits a b ⦄ := by
  unfold types.element_fits ElementFits
  simp only [isSome_iff, isNone_iff]
  exact guard_spec fun _ => guard_spec fun _ => base_fits_spec _ _

/-- The first type is of elements of the second, which is of lists (4.2). -/
@[step]
theorem is_item_of_spec (a b : Ty) :
    types.is_item_of a b ⦃ r => r = true ↔ ItemFits a b ⦄ := by
  unfold types.is_item_of ItemFits
  simp only [isSome_iff, isNone_iff]
  exact guard_spec fun _ => guard_spec fun _ => base_fits_spec _ _

theorem listFits_length (n : Usize) (T : Ty) :
    ListFits (some n) T.list ↔ T.list ≠ none ∧ n.val ≤ lengthOf T := by
  unfold ListFits lengthOf
  cases T.list <;> simp

/-- Lists of so many of the first type fit the second. -/
@[step]
theorem listed_fits_spec (a : Ty) (n : Usize) (b : Ty) : types.listed_fits a n b
    ⦃ r => r = true ↔ ItemFits a b ∧ n.val ≤ lengthOf b ⦄ := by
  unfold types.listed_fits ItemFits
  simp only [isNone_iff]
  refine spec_mono (and_spec (is_at_most_spec n b.list) fun _ =>
    guard_spec fun _ => base_fits_spec _ _) fun r hr => ?_
  rw [hr, listFits_length]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h3, h1, h4⟩, h2⟩
  · rintro ⟨⟨h3, h1, h4⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- The elements of the first type, which is of lists, fit those of the second. -/
@[step]
theorem elements_fit_spec (a b : Ty) : types.elements_fit a b
    ⦃ r => r = true ↔ a.list ≠ none ∧ b.list ≠ none ∧ BaseFits a.base b.base ⦄ := by
  unfold types.elements_fit
  simp only [isSome_iff]
  exact guard_spec fun _ => guard_spec fun _ => base_fits_spec _ _

/-- The greatest length of the lists of a type. -/
@[step]
theorem length_spec (T : Ty) : types.length T ⦃ r => r.val = lengthOf T ⦄ := by
  unfold types.length lengthOf
  cases T.list <;> simp

/-- 4.1: the definition whose instances the rows of a list type are. -/
@[step]
theorem row_definition_spec (T : Ty) :
    types.row_definition T ⦃ r => r = rowDefinition T ⦄ := by
  unfold types.row_definition rowDefinition
  cases T.list with
  | none => simp
  | some n =>
    unfold types.base_row
    cases T.base with
    | Instance ds =>
      unfold types.only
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

@[simp] theorem kind_of_eq (T : Ty) : types.kind_of T = ok (kindOfType T) := by
  unfold types.kind_of kindOfType
  cases T.list <;> simp

@[step]
theorem kind_of_spec (T : Ty) : types.kind_of T ⦃ r => r = kindOfType T ⦄ := by simp

@[step]
theorem is_spec (T : Ty) (k : Kind) : types.is T k ⦃ r => r = true ↔ kindOfType T = some k ⦄ := by
  simp [types.is, same_kind_eq]

/-- The elements of a list type have the kind. -/
@[step]
theorem is_element_spec (T : Ty) (k : Kind) : types.is_element T k
    ⦃ r => r = true ↔ T.list ≠ none ∧ baseKind T.base = some k ⦄ := by
  unfold types.is_element
  simp only [isSome_iff]
  exact guard_spec fun _ => is_kind_spec _ _

/-- The elements of a list type have a kind. -/
@[step]
theorem has_item_elements_spec (T : Ty) : types.has_item_elements T
    ⦃ r => r = true ↔ T.list ≠ none ∧ baseKind T.base ≠ none ⦄ := by
  unfold types.has_item_elements
  simp only [isSome_iff]
  refine guard_spec fun _ => ?_
  simp only [base_kind_eq, bind_ok, spec_ok, isSome_iff]

/-- The type is of instances of the definition. -/
@[step]
theorem has_instance_spec (T : Ty) (d : Usize) : types.has_instance T d
    ⦃ r => r = true ↔ T.list = none ∧ ∃ ds, T.base = .Instance ds ∧ d ∈ ds.val ⦄ := by
  unfold types.has_instance
  simp only [isNone_iff]
  refine guard_spec fun _ => ?_
  unfold types.base_has
  cases T.base with
  | Instance ds =>
    simp only
    step as ⟨r, hr⟩
    simp [hr]
  | _ => simp

@[step]
theorem is_instance_of_spec (T : Ty) (ds : alloc.vec.Vec Usize) :
    types.is_instance_of T (alloc.vec.Vec.deref ds)
      ⦃ r => r = true ↔ T.list = none ∧ BaseFits T.base (.Instance ds) ⦄ := by
  unfold types.is_instance_of
  simp only [isNone_iff]
  refine guard_spec fun _ => ?_
  unfold types.base_within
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
    types.is_instance T ⦃ r => r = true ↔ IsInstanceType T ⦄ := by
  unfold types.is_instance IsInstanceType
  cases T.base <;> simp

theorem are_below_spec (ds : Slice Usize) (n : Usize) :
    types.are_below ds n ⦃ r => r = true ↔ ∀ d ∈ ds.val, d.val < n.val ⦄ := by
  unfold types.are_below types.are_below_loop
  exact each_spec ds (fun d => ok (decide (d < n))) (fun d _ => by simp)
    (types.is_below ds n) (fun _ => rfl) (types.are_below_loop.body ds n) fun _ _ => rfl

/-- 4.3: the type is well formed. -/
@[step]
theorem is_well_formed_spec (p : Program) (T : Ty) (o : Option Usize) :
    types.is_well_formed T (alloc.vec.Vec.len p.definitions) o
      ⦃ r => r = true ↔ WellFormedType p o T ⦄ := by
  unfold types.is_well_formed WellFormedType
  cases T.base with
  | Instance ds =>
    refine spec_mono (are_below_spec _ _) fun r hr => ?_
    rw [hr, deref_val]
    simp
  | Row d =>
    unfold types.is_definition
    cases o <;> simp
  | _ => simp

end Lemma.Proofs
