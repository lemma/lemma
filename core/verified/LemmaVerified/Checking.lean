import LemmaVerified.Numbers
import LemmaVerified.Types

/-! The premises of terms (`core/src/checking.rs`), with the subtyping they use
(`core/src/types.rs`) and the operator table (`core/src/operators.rs`). -/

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

/-- `T ≼ T'` (4.2). -/
@[step]
theorem type_fits_spec (a b : Ty) : types.fits a b ⦃ r => r = true ↔ Rules.Subtype a b ⦄ := by
  unfold types.fits Rules.Subtype
  exact guard_spec fun _ => base_fits_spec _ _

theorem lists_eq_zero {T : Ty} : T.lists = 0#usize ↔ T.lists.val = 0 := by scalar_tac

@[simp] theorem kind_of_eq (T : Ty) : types.kind_of T = ok (kindOfType T) := by
  unfold types.kind_of kindOfType
  simp only [← lists_eq_zero]
  split_ifs <;> simp

@[step]
theorem kind_of_spec (T : Ty) : types.kind_of T ⦃ r => r = kindOfType T ⦄ := by simp

@[step]
theorem is_spec (T : Ty) (k : Kind) : types.is T k ⦃ r => r = true ↔ kindOfType T = some k ⦄ := by
  simp [types.is, same_kind_eq]

/-- The type is of instances of the definition. -/
@[step]
theorem has_instance_spec (T : Ty) (d : Usize) : types.has_instance T d
    ⦃ r => r = true ↔ T.lists.val = 0 ∧ ∃ ds, T.base = .Instance ds ∧ d ∈ ds.val ⦄ := by
  unfold types.has_instance
  simp only [← lists_eq_zero]
  refine guard_spec fun _ => ?_
  unfold types.base_has
  cases T.base with
  | Instance ds =>
    simp only
    step as ⟨r, hr⟩
    simp [hr]
  | _ => simp

@[step]
theorem is_instance_of_spec (T : Ty) (ds : Slice Usize) : types.is_instance_of T ds
    ⦃ r => r = true ↔ T.lists.val = 0 ∧ ∃ own, T.base = .Instance own ∧
      ∀ d ∈ own.val, d ∈ ds.val ⦄ := by
  unfold types.is_instance_of
  simp only [← lists_eq_zero]
  refine guard_spec fun _ => ?_
  unfold types.base_within
  cases T.base with
  | Instance own =>
    simp only
    step as ⟨r, hr⟩
    simp [hr]
  | _ => simp

@[step]
theorem is_instance_spec (T : Ty) :
    types.is_instance T ⦃ r => r = true ↔ IsInstanceType T ⦄ := by
  unfold types.is_instance IsInstanceType
  simp only [← lists_eq_zero]
  cases T.base <;> simp

theorem are_below_spec (ds : Slice Usize) (n : Usize) :
    types.are_below ds n ⦃ r => r = true ↔ ∀ d ∈ ds.val, d.val < n.val ⦄ := by
  unfold types.are_below types.are_below_loop
  exact each_spec ds (fun d => ok (decide (d < n))) (fun d _ => by simp)
    (types.is_below ds n) (fun _ => rfl) (types.are_below_loop.body ds n) fun _ _ => rfl

/-- 4.3: the type is well formed. -/
@[step]
theorem is_well_formed_spec (p : Program) (T : Ty) :
    types.is_well_formed T (alloc.vec.Vec.len p.definitions)
      ⦃ r => r = true ↔ WellFormedType p T ⦄ := by
  unfold types.is_well_formed WellFormedType
  cases T.base with
  | Instance ds =>
    refine spec_mono (are_below_spec _ _) fun r hr => ?_
    rw [hr, deref_val]
    simp
  | _ => simp

/-! ## The operator table (8.2) -/

/-- 8.2 as a function. -/
def rowOf : Operator → List Kind → Option Kind
  | .Not, [.Boolean] => some .Boolean
  | .ToNumber, [.Ratio] => some .Number
  | .ToRatio, [.Number] => some .Ratio
  | .Absolute, [.Number] => some .Number
  | .Absolute, [.Ratio] => some .Ratio
  | .Round, [.Number] => some .Number
  | .Round, [.Ratio] => some .Ratio
  | .Floor, [.Number] => some .Number
  | .Floor, [.Ratio] => some .Ratio
  | .Ceiling, [.Number] => some .Number
  | .Ceiling, [.Ratio] => some .Ratio
  | .Is, [a, b] => if a = b then some .Boolean else none
  | .Multiply, [.Number, .Number] => some .Number
  | .Multiply, [.Number, .Ratio] => some .Number
  | .Multiply, [.Ratio, .Number] => some .Number
  | .Multiply, [.Ratio, .Ratio] => some .Ratio
  | .Divide, [.Number, .Number] => some .Number
  | .Divide, [.Number, .Ratio] => some .Number
  | .Divide, [.Ratio, .Number] => some .Ratio
  | .Divide, [.Ratio, .Ratio] => some .Ratio
  | .Add, [.Number, .Number] => some .Number
  | .Add, [.Ratio, .Ratio] => some .Ratio
  | .Subtract, [.Number, .Number] => some .Number
  | .Subtract, [.Ratio, .Ratio] => some .Ratio
  | .Modulo, [.Number, .Number] => some .Number
  | .Modulo, [.Ratio, .Ratio] => some .Ratio
  | .Round, [.Number, .Number] => some .Number
  | .Round, [.Ratio, .Ratio] => some .Ratio
  | .Floor, [.Number, .Number] => some .Number
  | .Floor, [.Ratio, .Ratio] => some .Ratio
  | .Ceiling, [.Number, .Number] => some .Number
  | .Ceiling, [.Ratio, .Ratio] => some .Ratio
  | .Less, [.Number, .Number] => some .Boolean
  | .Less, [.Ratio, .Ratio] => some .Boolean
  | .AtMost, [.Number, .Number] => some .Boolean
  | .AtMost, [.Ratio, .Ratio] => some .Boolean
  | .Greater, [.Number, .Number] => some .Boolean
  | .Greater, [.Ratio, .Ratio] => some .Boolean
  | .AtLeast, [.Number, .Number] => some .Boolean
  | .AtLeast, [.Ratio, .Ratio] => some .Boolean
  | _, _ => none

theorem row_rowOf {op ks k} (h : Row op ks k) : rowOf op ks = some k := by
  cases h with
  | additive ho hk => rcases hk with rfl | rfl <;> simp at ho <;> rcases ho with rfl | rfl | rfl <;> rfl
  | product hk => rcases hk with rfl | rfl <;> rfl
  | productRight => rfl
  | productRatio => rfl
  | quotient hk hl => rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> rfl
  | absolute hk => rcases hk with rfl | rfl <;> rfl
  | rounding ho hk => rcases hk with rfl | rfl <;> simp at ho <;> rcases ho with rfl | rfl | rfl <;> rfl
  | stepping ho hk => rcases hk with rfl | rfl <;> simp at ho <;> rcases ho with rfl | rfl | rfl <;> rfl
  | ordering ho hk =>
    rcases hk with rfl | rfl <;> simp at ho <;> rcases ho with rfl | rfl | rfl | rfl <;> rfl
  | is => simp [rowOf]
  | not => rfl
  | toNumber => rfl
  | toRatio => rfl

theorem rowOf_row {op ks k} (h : rowOf op ks = some k) : Row op ks k := by
  unfold rowOf at h
  split at h <;> first
    | (injection h with h; subst h;
       first
       | exact .not | exact .toNumber | exact .toRatio | exact .productRight
       | exact .productRatio | exact .product (.inl rfl) | exact .product (.inr rfl)
       | exact .absolute (.inl rfl) | exact .absolute (.inr rfl)
       | (refine .rounding ?_ (.inl rfl); decide) | (refine .rounding ?_ (.inr rfl); decide)
       | (refine .stepping ?_ (.inl rfl); decide) | (refine .stepping ?_ (.inr rfl); decide)
       | (refine .additive ?_ (.inl rfl); decide) | (refine .additive ?_ (.inr rfl); decide)
       | (refine .ordering ?_ (.inl rfl); decide) | (refine .ordering ?_ (.inr rfl); decide)
       | exact .quotient (.inl rfl) (.inl rfl) | exact .quotient (.inl rfl) (.inr rfl)
       | exact .quotient (.inr rfl) (.inl rfl) | exact .quotient (.inr rfl) (.inr rfl))
    | (split_ifs at h with hab; subst hab; injection h with h; subst h; exact .is)
    | simp at h

theorem row_iff {op ks k} : Row op ks k ↔ rowOf op ks = some k := ⟨row_rowOf, rowOf_row⟩

theorem when_eq (b : Bool) (k : Kind) : operators.when b k = ok (if b then some k else none) := by
  cases b <;> rfl

theorem unary_eq (op : Operator) (a : Kind) : operators.unary op a = ok (rowOf op [a]) := by
  cases op <;> cases a <;> simp [operators.unary, operators.is_numeric, same_eq, when_eq, rowOf]

theorem binary_eq (op : Operator) (a b : Kind) : operators.binary op a b = ok (rowOf op [a, b]) := by
  cases op <;> cases a <;> cases b <;>
    simp [operators.binary, operators.is_numeric, operators.is_ordered, operators.both_numeric,
      operators.product, same_eq, when_eq, rowOf]

/-- `row` gives the row of the table. -/
@[step]
theorem row_spec (op : Operator) (ks : Slice Kind) :
    operators.row op ks ⦃ r => r = rowOf op ks.val ⦄ := by
  unfold operators.row
  simp only
  split_ifs with h1 h2
  · have hl : ks.val.length = 1 := by scalar_tac
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
    step as ⟨x, hx⟩
    have : x = a := by simpa [ha] using hx
    rw [this, unary_eq, ha]
    simp
  · have hl : ks.val.length = 2 := by scalar_tac
    obtain ⟨a, b, ha⟩ := List.length_eq_two.mp hl
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hxa : x = a := by simpa [ha] using hx
    have hyb : y = b := by simpa [ha] using hy
    rw [hxa, hyb, binary_eq, ha]
    simp
  · simp only [spec_ok]
    have hl1 : ks.val.length ≠ 1 := by scalar_tac
    have hl2 : ks.val.length ≠ 2 := by scalar_tac
    match hks : ks.val with
    | [] => cases op <;> rfl
    | [a] => simp [hks] at hl1
    | [a, b] => simp [hks] at hl2
    | a :: b :: c :: l => cases op <;> simp [rowOf]

/-! ## What terms have -/

@[step]
theorem has_scope_spec (p : Program) (e scope : Usize) :
    checking.has_scope p e scope ⦃ b => b = true ↔ HasScope p e scope ⦄ :=
  at_spec p.terms e fun _ _ => by simp

@[step]
theorem has_rank_below_spec (p : Program) (e rank : Usize) :
    checking.has_rank_below p e rank ⦃ b => b = true ↔ HasRankBelow p e rank ⦄ :=
  at_spec p.terms e fun _ _ => by simp

@[step]
theorem has_type_spec (p : Program) (e : Usize) (T : Ty) :
    checking.has_type p e T ⦃ b => b = true ↔ HasType p e T ⦄ :=
  at_spec p.terms e fun _ _ => type_fits_spec _ _

@[step]
theorem has_kind_spec (p : Program) (e : Usize) (k : Kind) :
    checking.has_kind p e k ⦃ b => b = true ↔ HasKind p e k ⦄ :=
  at_spec p.terms e fun _ _ => is_spec _ _

@[simp] theorem definition_of_eq (s : Scope) : checking.definition_of s = ok (definitionOf s) := by
  cases s <;> rfl

/-- The definition of a scope, as an index. -/
def scopeIndex (p : Program) (scope : Usize) : Option Usize :=
  (p.scopes.val[scope.val]?).bind fun s =>
    (definitionOf s).filter fun d => d.val < p.definitions.val.length

@[step]
theorem valid_definition_spec (p : Program) (scope : Usize) :
    checking.valid_definition p scope ⦃ r => r = scopeIndex p scope ⦄ := by
  unfold checking.valid_definition scopeIndex
  simp only
  split_ifs with h
  · have hi : scope.val < p.scopes.val.length := by scalar_tac
    step as ⟨s, hs⟩
    rw [List.getElem?_eq_getElem hi, ← hs]
    simp only [definition_of_eq, checking.below, Option.bind_some, bind_ok]
    cases definitionOf s with
    | none => simp
    | some d =>
      change (if d < p.definitions.len then ok (some d) else ok none) ⦃ _ ⦄
      split_ifs with hd
      · have : d.val < p.definitions.val.length := by scalar_tac
        simp [Option.filter, this]
      · have : ¬ d.val < p.definitions.val.length := by scalar_tac
        simp [Option.filter, this]
  · have hi : p.scopes.val.length ≤ scope.val := by scalar_tac
    simp [List.getElem?_eq_none hi]

theorem scopeIndex_some {p : Program} {scope d : Usize} (h : scopeIndex p scope = some d) :
    ∃ definition, p.definitions.val[d.val]? = some definition ∧
      scopeDefinition p scope = some definition := by
  unfold scopeIndex at h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h, hd⟩ := Option.filter_eq_some_iff.mp h
  have hd : d.val < p.definitions.val.length := by simpa using hd
  refine ⟨_, List.getElem?_eq_getElem hd, ?_⟩
  simp [scopeDefinition, hs, h, hd]

theorem scopeIndex_none {p : Program} {scope : Usize} (h : scopeIndex p scope = none) :
    scopeDefinition p scope = none := by
  unfold scopeIndex at h
  unfold scopeDefinition
  cases hs : p.scopes.val[scope.val]? with
  | none => simp
  | some s =>
    rw [hs] at h
    cases hd : definitionOf s with
    | none => simp [hd]
    | some d =>
      simpa [hd, Option.filter] using h

/-! ## Fields (5.1) -/

/-- The definition is small enough to number its fields. -/
def FieldsSized (d : Definition) : Prop :=
  d.parameters.val.length + d.outlets.val.length ≤ Usize.max

theorem Sized.fields {p : Program} (hs : Sized p) {i : Nat} {d : Definition}
    (h : p.definitions.val[i]? = some d) : FieldsSized d := by
  have := hs.parameters d (List.mem_of_getElem? h)
  unfold FieldsSized
  scalar_tac

theorem fields_length (d : Definition) :
    (fields d).length = d.parameters.val.length + d.outlets.val.length := by
  simp [fields]

theorem fields_parameter {d : Definition} {x : Nat} (h : x < d.parameters.val.length) :
    (fields d)[x]? = some (d.parameters.val[x].label, d.parameters.val[x].declared,
      d.parameters.val[x].term) := by
  rw [fields, List.getElem?_append_left (by simpa using h)]
  simp [h]

theorem fields_outlet {d : Definition} {x : Nat} (h : d.parameters.val.length ≤ x)
    (h' : x - d.parameters.val.length < d.outlets.val.length) :
    (fields d)[x]? = some (d.outlets.val[x - d.parameters.val.length].label,
      d.outlets.val[x - d.parameters.val.length].declared,
      d.outlets.val[x - d.parameters.val.length].body) := by
  rw [fields, List.getElem?_append_right (by simpa using h)]
  simp [h']

theorem field_count_eq {d : Definition} (hd : FieldsSized d) :
    ∃ n : Usize, checking.field_count d = ok n ∧ n.val = (fields d).length := by
  unfold FieldsSized at hd
  apply spec_imp_exists
  unfold checking.field_count
  step as ⟨n, hn⟩
  rw [fields_length]
  scalar_tac

@[step]
theorem field_count_spec {d : Definition} (hd : FieldsSized d) :
    checking.field_count d ⦃ n => n.val = (fields d).length ⦄ := by
  obtain ⟨n, hn, hv⟩ := field_count_eq hd
  simp [hn, hv]

@[step]
theorem field_term_spec {d : Definition} {l : Usize} {f : Usize × Ty × Usize}
    (h : (fields d)[l.val]? = some f) : checking.field_term d l ⦃ t => t = f.2.2 ⦄ := by
  have hl := (List.getElem?_eq_some_iff.mp h).1
  rw [fields_length] at hl
  unfold checking.field_term
  simp only
  split_ifs with hc
  · have hc' : l.val < d.parameters.val.length := by scalar_tac
    rw [fields_parameter hc'] at h
    step as ⟨x, hx⟩
    rw [hx, ← Option.some.inj h]
  · have hc' : d.parameters.val.length ≤ l.val := by scalar_tac
    step as ⟨k, hk⟩
    have hk' : k.val = l.val - d.parameters.val.length := by scalar_tac
    rw [fields_outlet hc' (by omega)] at h
    step as ⟨x, hx⟩
    rw [hx, ← Option.some.inj h]
    simp only [hk']

@[step]
theorem field_label_spec {d : Definition} {l : Usize} {f : Usize × Ty × Usize}
    (h : (fields d)[l.val]? = some f) : checking.field_label d l ⦃ t => t = f.1 ⦄ := by
  have hl := (List.getElem?_eq_some_iff.mp h).1
  rw [fields_length] at hl
  unfold checking.field_label
  simp only
  split_ifs with hc
  · have hc' : l.val < d.parameters.val.length := by scalar_tac
    rw [fields_parameter hc'] at h
    step as ⟨x, hx⟩
    rw [hx, ← Option.some.inj h]
  · have hc' : d.parameters.val.length ≤ l.val := by scalar_tac
    step as ⟨k, hk⟩
    have hk' : k.val = l.val - d.parameters.val.length := by scalar_tac
    rw [fields_outlet hc' (by omega)] at h
    step as ⟨x, hx⟩
    rw [hx, ← Option.some.inj h]
    simp only [hk']

@[step]
theorem field_fits_spec {d : Definition} {l : Usize} {f : Usize × Ty × Usize} (T : Ty)
    (h : (fields d)[l.val]? = some f) :
    checking.field_fits d l T ⦃ b => b = true ↔ Rules.Subtype f.2.1 T ⦄ := by
  have hl := (List.getElem?_eq_some_iff.mp h).1
  rw [fields_length] at hl
  unfold checking.field_fits
  simp only
  split_ifs with hc
  · have hc' : l.val < d.parameters.val.length := by scalar_tac
    rw [fields_parameter hc'] at h
    step as ⟨x, hx⟩
    rw [hx, ← Option.some.inj h]
    exact type_fits_spec _ _
  · have hc' : d.parameters.val.length ≤ l.val := by scalar_tac
    step as ⟨k, hk⟩
    have hk' : k.val = l.val - d.parameters.val.length := by scalar_tac
    rw [fields_outlet hc' (by omega)] at h
    step as ⟨x, hx⟩
    rw [hx, ← Option.some.inj h]
    simp only [hk']
    exact type_fits_spec _ _

/-- The position of the first field with a label. -/
def fieldIndex (d : Definition) (label : Usize) : Option Nat :=
  (fields d).findIdx? (fun f => f.1 = label)

theorem fieldIndex_some {d : Definition} {label : Usize} {l : Nat}
    (h : fieldIndex d label = some l) :
    ∃ f, (fields d)[l]? = some f ∧ fieldOf d label = some f ∧ f.1 = label := by
  unfold fieldIndex at h
  obtain ⟨hl, hp, hn⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  refine ⟨_, List.getElem?_eq_getElem hl, ?_, by simpa using hp⟩
  unfold fieldOf
  rw [List.find?_eq_some_iff_getElem]
  exact ⟨hp, l, hl, rfl, fun j hj => by simpa using hn j hj⟩

theorem fieldIndex_none {d : Definition} {label : Usize} (h : fieldIndex d label = none) :
    fieldOf d label = none := by
  unfold fieldIndex at h
  unfold fieldOf
  simpa [List.findIdx?_eq_none_iff, List.find?_eq_none] using h

theorem fieldOf_eq (d : Definition) (label : Usize) :
    fieldOf d label = (fieldIndex d label).bind fun l => (fields d)[l]? := by
  cases h : fieldIndex d label with
  | none => rw [fieldIndex_none h]; rfl
  | some l =>
    obtain ⟨f, hf, ho, -⟩ := fieldIndex_some h
    rw [ho, Option.bind_some, hf]

theorem findSome_congr {α β : Type} {l : List α} {g h : α → Option β}
    (hg : ∀ a ∈ l, g a = h a) : l.findSome? g = l.findSome? h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons, List.findSome?_cons, hg a List.mem_cons_self,
      ih fun b hb => hg b (List.mem_cons_of_mem _ hb)]

theorem findSome_findIdx {α : Type} (l : List α) (q : α → Bool) :
    (List.range l.length).findSome? (fun i => l[i]?.bind fun a => if q a then some i else none) =
      l.findIdx? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.findSome?_cons, List.findSome?_map,
      List.findIdx?_cons, ← ih]
    simp only [List.getElem?_cons_zero, Option.bind_some, Function.comp_def, Nat.succ_eq_add_one,
      List.getElem?_cons_succ]
    cases q a
    · simp only [Bool.false_eq_true, ite_false]
      rw [List.map_findSome?]
      congr 1
      funext i
      rw [Function.comp_apply]
      generalize l[i]? = o
      cases o with
      | none => rfl
      | some b => cases h : q b <;> simp [h]
    · simp

/-- The `Usize` of a number. -/
def usize (i : Nat) : Usize := ⟨BitVec.ofNat _ i⟩

theorem usize_val (i : Usize) : usize i.val = i := by
  unfold usize
  rw [UScalar.val, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem val_usize {i : Nat} (h : i ≤ Usize.max) : (usize i).val = i := by
  unfold usize
  rw [UScalar.val, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  scalar_tac

/-- `find_field` gives the position of the first field with the label. -/
@[step]
theorem find_field_spec {d : Definition} (hd : FieldsSized d) (label : Usize) :
    checking.find_field d label ⦃ r => r.map (·.val) = fieldIndex d label ⦄ := by
  obtain ⟨n, hn, hv⟩ := field_count_eq hd
  unfold checking.find_field checking.find_field_loop
  refine spec_mono (find_loop_spec n (checking.field_at d label)
    (g := fun i => ((fields d)[i]?).bind fun f =>
      if f.1 = label then some (usize i) else none) (fun i hi => ?_)
    (checking.find_field_loop.body d label) fun found i => ?_) fun r hr => ?_
  · have hf := List.getElem?_eq_getElem (hv ▸ hi)
    unfold checking.field_at
    step with field_label_spec hf as ⟨t, ht⟩
    rw [hf, Option.bind_some, ← ht, usize_val]
    split_ifs <;> simp
  · simp only [checking.find_field_loop.body, hn, bind_ok]
    rfl
  · rw [hr, hv, List.map_findSome?, fieldIndex, ← findSome_findIdx]
    refine findSome_congr fun i hi => ?_
    have hi : i < (fields d).length := by simpa using hi
    rw [Function.comp_apply, List.getElem?_eq_getElem hi, Option.bind_some, Option.bind_some]
    split_ifs with h h' h'
    · simp [val_usize (show i ≤ Usize.max by scalar_tac)]
    · simp [h] at h'
    · simp [h] at h'
    · rfl

theorem label_first_spec {d : Definition} (hd : FieldsSized d) {l : Usize}
    {f : Usize × Ty × Usize} (h : (fields d)[l.val]? = some f) :
    checking.label_first d l ⦃ b => b = true ↔ fieldIndex d f.1 = some l.val ⦄ := by
  unfold checking.label_first
  step with field_label_spec h as ⟨t, ht⟩
  step with find_field_spec hd t as ⟨r, hr⟩
  rw [← ht, ← hr]
  unfold checking.is_position
  cases r with
  | none => simp
  | some k => simp only [spec_ok, decide_eq_true_eq, Option.map_some, Option.some.injEq]; scalar_tac

/-- 5.1: the labels of a definition are distinct. -/
@[step]
theorem are_labels_distinct_spec {d : Definition} (hd : FieldsSized d) :
    checking.are_labels_distinct d ⦃ b => b = true ↔ ((fields d).map (·.1)).Nodup ⦄ := by
  obtain ⟨n, hn, hv⟩ := field_count_eq hd
  unfold checking.are_labels_distinct checking.are_labels_distinct_loop
  refine spec_mono (all_loop_spec n (checking.label_first d)
    (P := fun l => ∀ h : l < (fields d).length, fieldIndex d (fields d)[l].1 = some l)
    (fun l hl => ?_) (checking.are_labels_distinct_loop.body d) fun all l => ?_) fun b hb => ?_
  · have hl' : l.val < (fields d).length := hv ▸ hl
    refine spec_mono (label_first_spec hd (List.getElem?_eq_getElem hl')) fun b hb => ?_
    rw [hb]
    exact ⟨fun h _ => h, fun h => h hl'⟩
  · simp only [checking.are_labels_distinct_loop.body, hn, bind_ok]
  · rw [hb, hv, List.Nodup, List.pairwise_iff_getElem]
    simp only [fieldIndex, List.findIdx?_eq_some_iff_getElem, List.length_map, List.getElem_map]
    constructor
    · intro h i j hi hj hij
      obtain ⟨_, _, hl⟩ := h j hj hj
      simpa using hl i hij
    · intro h l _ hl
      exact ⟨hl, by simp, fun j hj => by simpa using h j l (by omega) hl hj⟩

/-- The term that binds a parameter. -/
@[step]
theorem find_argument_spec (arguments : Slice Argument) (x : Usize) :
    checking.find_argument arguments x ⦃ r => r = argumentOf arguments.val x ⦄ := by
  unfold checking.find_argument checking.find_argument_loop
  refine spec_mono (find_loop_spec (Slice.len arguments) (checking.argument_at arguments x)
    (g := fun i => (arguments.val[i]?).bind fun a =>
      if a.parameter = x then some a.term else none) (fun i hi => ?_)
    (checking.find_argument_loop.body arguments x) fun _ _ => rfl) fun r hr => ?_
  · have hi' : i.val < arguments.val.length := by scalar_tac
    unfold checking.argument_at
    step as ⟨a, ha⟩
    rw [List.getElem?_eq_getElem hi', Option.bind_some, ← ha]
    split_ifs <;> simp
  · have hl : (Slice.len arguments).val = arguments.val.length := by scalar_tac
    rw [hr, hl, findSome_range, argumentOf, ← findSome_if]
    simp

/-! ## Scopes (6.1) -/

@[step]
theorem operands_scoped_spec (p : Program) (es : Slice Usize) (scope : Usize) :
    checking.operands_scoped p es scope ⦃ b => b = true ↔ ∀ e ∈ es.val, HasScope p e scope ⦄ := by
  unfold checking.operands_scoped checking.operands_scoped_loop
  exact each_spec es _ (fun e _ => has_scope_spec p e scope)
    (checking.operand_scoped p es scope) (fun _ => rfl)
    (checking.operands_scoped_loop.body p es scope) fun _ _ => rfl

@[step]
theorem branches_scoped_spec (p : Program) (bs : Slice Branch) (scope : Usize) :
    checking.branches_scoped p bs scope ⦃ b => b = true ↔ ∀ a ∈ bs.val,
      HasScope p a.condition scope ∧ HasScope p a.body scope ⦄ := by
  unfold checking.branches_scoped checking.branches_scoped_loop
  exact each_spec bs _
    (fun a _ => and_spec (has_scope_spec p a.condition scope) fun _ => has_scope_spec p a.body scope)
    (checking.branch_scoped p bs scope) (fun _ => rfl)
    (checking.branches_scoped_loop.body p bs scope) fun _ _ => rfl

/-- The parameter of a definition, when both are of the program. -/
def parameterOf (p : Program) (d x : Usize) : Option Parameter :=
  (p.definitions.val[d.val]?).bind fun definition => definition.parameters.val[x.val]?

/-- What is checked of the parameter of a definition, when both are of the program. -/
theorem parameter_check_spec (p : Program) (d x : Usize) {f : Parameter → Result Bool}
    {P : Parameter → Prop}
    (hf : ∀ a, parameterOf p d x = some a → f a ⦃ b => b = true ↔ P a ⦄) :
    (do
      let b ← (if d < alloc.vec.Vec.len p.definitions then do
        let d1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Definition)
          p.definitions d
        ok (decide (x < alloc.vec.Vec.len d1.parameters))
        else ok false)
      if b = true then do
        let d1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Definition)
          p.definitions d
        let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Parameter)
          d1.parameters x
        f a
      else ok false) ⦃ b => b = true ↔ ∃ a, parameterOf p d x = some a ∧ P a ⦄ := by
  have h1 := at_spec p.definitions d (f := fun d1 => ok (decide (x < alloc.vec.Vec.len d1.parameters)))
    (P := fun d1 => x.val < d1.parameters.val.length) fun _ _ => by simp
  refine spec_mono (and_spec h1 (Q := ∃ a, parameterOf p d x = some a ∧ P a) ?_) fun b hb => ?_
  · rintro ⟨d1, hd, hx⟩
    have ha := List.getElem?_eq_getElem hx
    have hp : parameterOf p d x = some d1.parameters.val[x.val] := by
      rw [parameterOf, hd, Option.bind_some, ha]
    rw [index_eq hd, bind_ok]
    rw [index_eq ha, bind_ok]
    refine spec_mono (hf _ hp) fun b hb => ?_
    rw [hb, hp]
    simp
  · rw [hb]
    constructor
    · exact fun h => h.2
    · rintro ⟨a, hp, ha⟩
      refine ⟨?_, a, hp, ha⟩
      obtain ⟨d1, hd, hx⟩ := Option.bind_eq_some_iff.mp hp
      exact ⟨d1, hd, (List.getElem?_eq_some_iff.mp hx).1⟩

/-- What is checked of the parameter whose place a term of a scope is. -/
theorem scopeParameter_iff {p : Program} {s : Scope} {x : Usize} {P : Parameter → Prop} :
    (∃ a, scopeParameter p s x = some a ∧ P a) ↔
      ∃ d, s = .Definition d ∧ ∃ a, parameterOf p d x = some a ∧ P a := by
  cases s <;> simp [scopeParameter, parameterOf]

theorem binderParameter_iff {p : Program} {s : Scope} {P : Parameter → Prop} :
    (∃ a, binderParameter p s = some a ∧ P a) ↔
      ∃ d x, s = .Predicate d x ∧ ∃ a, parameterOf p d x = some a ∧ P a := by
  cases s <;> simp [binderParameter, parameterOf]

@[step]
theorem parameter_scoped_spec (p : Program) (e : Usize) (s : Scope) (x : Usize) :
    checking.parameter_scoped p e s x ⦃ b => b = true ↔
      ∃ a, scopeParameter p s x = some a ∧ a.term = e ⦄ := by
  simp only [scopeParameter_iff]
  unfold checking.parameter_scoped checking.parameter_at
  cases s with
  | Definition d =>
    refine spec_mono (parameter_check_spec p d x (P := fun a => a.term = e)
      fun a _ => by simp) fun b hb => ?_
    rw [hb]
    simp
  | _ => simp

@[step]
theorem binder_scoped_spec (p : Program) (s : Scope) :
    checking.binder_scoped p s ⦃ b => b = true ↔ binderParameter p s ≠ none ⦄ := by
  unfold checking.binder_scoped binderParameter
  cases s with
  | Predicate d x =>
    refine spec_mono (at_spec p.definitions d (P := fun d1 => x.val < d1.parameters.val.length)
      fun d1 _ => by simp) fun b hb => ?_
    rw [hb]
    cases hd : p.definitions.val[d.val]? with
    | none => simp [hd]
    | some d1 => simp [hd]
  | _ => simp

@[step]
theorem read_scoped_spec {p : Program} (hs : Sized p) (scope l : Usize) :
    checking.read_scoped p scope l ⦃ b => b = true ↔ ∃ definition,
      scopeDefinition p scope = some definition ∧ l.val < (fields definition).length ⦄ := by
  unfold checking.read_scoped
  step as ⟨o, ho⟩
  cases h : scopeIndex p scope with
  | none => rw [ho, h]; simp [scopeIndex_none h]
  | some d =>
    obtain ⟨definition, hd, hsd⟩ := scopeIndex_some h
    rw [ho, h]
    simp only
    rw [index_usize_eq hd, bind_ok]
    step with field_count_spec (Sized.fields hs hd) as ⟨n, hn⟩
    rw [hsd]
    simp only [Option.some.injEq, exists_eq_left', decide_eq_true_eq, ← hn]
    scalar_tac

@[step]
theorem have_field_spec {p : Program} (hs : Sized p) (ds : Slice Usize) (label : Usize) :
    checking.have_field p ds label ⦃ b => b = true ↔ ∀ d ∈ ds.val, ∃ definition,
      p.definitions.val[d.val]? = some definition ∧ fieldOf definition label ≠ none ⦄ := by
  unfold checking.have_field checking.have_field_loop
  refine each_spec ds _ (fun d _ => at_spec p.definitions d fun definition hd => ?_)
    (checking.has_field p ds label) (fun _ => rfl)
    (checking.have_field_loop.body p ds label) fun _ _ => rfl
  step with find_field_spec (Sized.fields hs hd) as ⟨r, hr⟩
  cases r with
  | none => simp [fieldIndex_none hr.symm]
  | some l =>
    obtain ⟨f, -, hf, -⟩ := fieldIndex_some hr.symm
    simp [hf]

/-- Whether an element is above the one before it. -/
theorem after_spec {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.val.length)
    (f : α → Usize) :
    (if i = 0#usize then ok true else do
      let j ← i - 1#usize
      let a ← Slice.index_usize s j
      ok (decide (f a < f s.val[i.val]))) ⦃ b => b = true ↔
        (i.val = 0 ∨ (f s.val[i.val - 1]).val < (f s.val[i.val]).val) ⦄ := by
  split_ifs with h
  · have : i.val = 0 := by scalar_tac
    simp [this]
  · have h0 : i.val ≠ 0 := by scalar_tac
    step as ⟨j, hj⟩
    step as ⟨a, ha⟩
    have hj' : j.val = i.val - 1 := by scalar_tac
    simp only [ha, hj', h0, false_or, decide_eq_true_eq]
    scalar_tac

theorem arguments_scoped_spec (p : Program) (xs : Slice Argument) (scope : Usize) :
    checking.arguments_scoped p xs scope ⦃ b => b = true ↔
      (∀ a ∈ xs.val, HasScope p a.term scope) ∧
      xs.val.Pairwise (fun a b => a.parameter.val < b.parameter.val) ⦄ := by
  unfold checking.arguments_scoped checking.arguments_scoped_loop
  refine spec_mono (all_loop_spec (Slice.len xs) (checking.argument_scoped p xs scope)
    (P := fun i => ∀ h : i < xs.val.length, HasScope p xs.val[i].term scope ∧
      (i = 0 ∨ xs.val[i - 1].parameter.val < xs.val[i].parameter.val)) (fun i hi => ?_)
    (checking.arguments_scoped_loop.body p xs scope) fun _ _ => rfl) fun b hb => ?_
  · have hi' : i.val < xs.val.length := by scalar_tac
    unfold checking.argument_scoped
    step as ⟨a, ha⟩
    rw [ha]
    refine spec_mono (and_spec (has_scope_spec p _ scope) fun _ =>
      after_spec xs i hi' (·.parameter)) fun b hb => ?_
    rw [hb]
    exact ⟨fun h _ => h, fun h => h hi'⟩
  · rw [hb, ← ascending_iff, ← forall_getElem xs.val fun a => HasScope p a.term scope]
    constructor
    · intro h
      exact ⟨fun i hi => (h i (by simpa using hi) hi).1, fun i hi => (h i (by simpa using hi) hi).2⟩
    · rintro ⟨h1, h2⟩ i - hi
      exact ⟨h1 i hi, h2 i hi⟩

theorem arguments_exist_spec (callee : Definition) (xs : Slice Argument) :
    checking.arguments_exist callee xs ⦃ b => b = true ↔
      ∀ a ∈ xs.val, a.parameter.val < callee.parameters.val.length ⦄ := by
  unfold checking.arguments_exist checking.arguments_exist_loop
  exact each_spec xs (fun a => ok (decide (a.parameter < alloc.vec.Vec.len callee.parameters)))
    (fun a _ => by simp) (checking.parameters_exist callee xs) (fun _ => rfl)
    (checking.arguments_exist_loop.body callee xs) fun _ _ => rfl

@[step]
theorem providers_scoped_spec (p : Program) (bs : Slice Provider) (scope : Usize) :
    checking.providers_scoped p bs scope ⦃ b => b = true ↔
      ProvidersScoped p scope bs.val ⦄ := by
  unfold checking.providers_scoped checking.providers_scoped_loop
  refine spec_mono (all_loop_spec (Slice.len bs) (checking.provider_scoped p bs scope)
    (P := fun i => ∀ h : i < bs.val.length, HasScope p bs.val[i].term scope ∧
      bs.val[i].implicit.val < p.implicits.val.length ∧
      (i = 0 ∨ bs.val[i - 1].implicit.val < bs.val[i].implicit.val)) (fun i hi => ?_)
    (checking.providers_scoped_loop.body p bs scope) fun _ _ => rfl) fun b hb => ?_
  · have hi' : i.val < bs.val.length := by scalar_tac
    unfold checking.provider_scoped
    step as ⟨a, ha⟩
    rw [ha]
    refine spec_mono (and_spec (has_scope_spec p _ scope) fun _ =>
      guard_spec fun _ => after_spec bs i hi' (·.implicit)) fun b hb => ?_
    rw [hb]
    have hc : bs.val[i.val].implicit < alloc.vec.Vec.len p.implicits ↔
        bs.val[i.val].implicit.val < p.implicits.val.length := by scalar_tac
    rw [hc]
    exact ⟨fun h _ => h, fun h => h hi'⟩
  · rw [hb, ProvidersScoped, ← ascending_iff, ← forall_getElem bs.val fun a =>
      HasScope p a.term scope ∧ a.implicit.val < p.implicits.val.length]
    constructor
    · intro h
      exact ⟨fun i hi => ⟨(h i (by simpa using hi) hi).1, (h i (by simpa using hi) hi).2.1⟩,
        fun i hi => (h i (by simpa using hi) hi).2.2⟩
    · rintro ⟨h1, h2⟩ i - hi
      exact ⟨(h1 i hi).1, (h1 i hi).2, h2 i hi⟩

theorem is_named_spec (applications : alloc.vec.Vec Usize) (n e : Usize) :
    checking.is_named (alloc.vec.Vec.deref applications) n e
      ⦃ b => b = true ↔ applications.val[n.val]? = some e ⦄ := by
  unfold checking.is_named
  simp only
  split_ifs with h
  · have hi : n.val < applications.val.length := by
      have := deref_val applications
      scalar_tac
    step as ⟨a, ha⟩
    rw [List.getElem?_eq_getElem hi]
    simp [ha]
  · have hi : applications.val.length ≤ n.val := by
      have := deref_val applications
      scalar_tac
    simp [List.getElem?_eq_none hi]

theorem application_scoped_spec (p : Program) (e : Usize) (s : Scope) (a : Application) :
    checking.application_scoped p e s a ⦃ b => b = true ↔ ApplicationScoped p e s a ⦄ := by
  unfold checking.application_scoped ApplicationScoped
  rw [definition_of_eq, bind_ok]
  cases definitionOf s with
  | none =>
    refine spec_mono (guard_spec fun _ => is_named_spec p.applications a.name e) fun b hb => ?_
    rw [hb]
    simp
  | some d =>
    simp only
    split_ifs with h1 h2
    · have hd : d.val < p.definitions.val.length := by scalar_tac
      have hg := List.getElem?_eq_getElem hd
      rw [index_eq hg, bind_ok]
      refine spec_mono (is_named_spec _ a.name e) fun b hb => ?_
      rw [hb, hg]
      have : a.definition.val < d.val := by scalar_tac
      simp [this]
    · have : ¬ a.definition.val < d.val := by scalar_tac
      simp [this]
    · have : p.definitions.val.length ≤ d.val := by scalar_tac
      simp [List.getElem?_eq_none this]

theorem ApplicationScoped.definition {p : Program} {e : Usize} {s : Scope} {a : Application}
    (h : ApplicationScoped p e s a) : a.definition.val < p.definitions.val.length := by
  unfold ApplicationScoped at h
  split at h
  · exact h.1
  · obtain ⟨hl, definition, hd, -⟩ := h
    have := (List.getElem?_eq_some_iff.mp hd).1
    omega

theorem apply_scoped_spec {p : Program} (e : Usize) {node : Node} (a : Application) {s : Scope}
    (hs : p.scopes.val[node.scope.val]? = some s) :
    checking.apply_scoped p e node a ⦃ b => b = true ↔ ApplicationScoped p e s a ∧
      ProvidersScoped p node.scope a.providers.val ∧
      ∃ callee, p.definitions.val[a.definition.val]? = some callee ∧
        ArgumentsScoped p callee node.scope a.arguments.val ⦄ := by
  unfold checking.apply_scoped
  rw [index_eq hs, bind_ok]
  cases hg : p.definitions.val[a.definition.val]? with
  | some callee =>
    rw [index_eq hg]
    have h1 := application_scoped_spec p e s a
    have h2 := arguments_scoped_spec p (alloc.vec.Vec.deref a.arguments) node.scope
    have h3 := arguments_exist_spec callee (alloc.vec.Vec.deref a.arguments)
    have h4 := providers_scoped_spec p (alloc.vec.Vec.deref a.providers) node.scope
    rw [deref_val] at h2 h3 h4
    simp only [bind_ok]
    refine spec_mono (and_spec h1 fun _ => and_spec h2 fun _ => and_spec h3 fun _ => h4)
      fun b hb => ?_
    rw [hb]
    simp only [Option.some.injEq, exists_eq_left', ArgumentsScoped]
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
      exact ⟨h1, h5, fun x hx => ⟨h2 x hx, h4 x hx⟩, h3⟩
    · rintro ⟨h1, h5, h2, h3⟩
      exact ⟨h1, ⟨fun x hx => (h2 x hx).1, h3⟩, fun x hx => (h2 x hx).2, h5⟩
  | none =>
    step with application_scoped_spec p e s a as ⟨b, hb⟩
    have hn : ¬ ApplicationScoped p e s a := by
      intro h
      have := List.getElem?_eq_none_iff.mp hg
      have := ApplicationScoped.definition h
      omega
    have : ¬ b = true := fun h => hn (hb.mp h)
    simp [this, hn]

theorem forall_parts_choose {d : Usize} {bs : alloc.vec.Vec Branch} {P : Usize → Prop} :
    (∀ a ∈ parts (.Choose d bs), P a) ↔ P d ∧ ∀ b ∈ bs.val, P b.condition ∧ P b.body := by
  simp only [parts, List.mem_cons, List.mem_flatMap]
  constructor
  · intro h
    exact ⟨h _ (.inl rfl), fun b hb => ⟨h _ (.inr ⟨b, hb, .inl rfl⟩),
      h _ (.inr ⟨b, hb, .inr (.inl rfl)⟩)⟩⟩
  · rintro ⟨hd, hb⟩ a (rfl | ⟨b, hm, rfl | rfl | h⟩)
    · exact hd
    · exact (hb b hm).1
    · exact (hb b hm).2
    · simp at h

/-- 6.1, for one term. -/
@[step]
theorem is_scoped_spec {p : Program} (hp : Sized p) {e : Usize} {node : Node}
    (he : p.terms.val[e.val]? = some node) :
    checking.is_scoped p e ⦃ b => b = true ↔ Scoped p e node ⦄ := by
  unfold checking.is_scoped Scoped
  rw [index_eq he, bind_ok]
  simp only
  split_ifs with hc
  · have hl : node.scope.val < p.scopes.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hl
    obtain ⟨s, hs⟩ : ∃ s, p.scopes.val[node.scope.val]? = some s := ⟨_, hg⟩
    simp only [hs, Option.some.injEq, exists_eq_left']
    unfold checking.term_scoped
    cases ht : node.term with
    | Parameter x =>
      simp only
      rw [index_eq hs, bind_ok]
      refine spec_mono (parameter_scoped_spec p e s x) fun b hb => ?_
      simp [hb, parts]
    | Read l =>
      simp only
      step with read_scoped_spec hp node.scope l as ⟨b, hb⟩
      simp [hb, parts]
    | Binder =>
      simp only
      rw [index_eq hs, bind_ok]
      refine spec_mono (binder_scoped_spec p s) fun b hb => ?_
      simp [hb, parts]
    | Project a label ds =>
      refine spec_mono (and_spec (has_scope_spec p a node.scope) fun _ =>
        have_field_spec hp _ label) fun b hb => ?_
      rw [hb, deref_val]
      simp [parts]
    | Apply a =>
      refine spec_mono (apply_scoped_spec e a hs) fun b hb => ?_
      rw [hb]
      simp [parts]
    | Primitive op es =>
      refine spec_mono (operands_scoped_spec p _ _) fun b hb => ?_
      rw [hb, deref_val]
      simp [parts]
    | Junction β es =>
      refine spec_mono (operands_scoped_spec p _ _) fun b hb => ?_
      rw [hb, deref_val]
      simp [parts]
    | Choose d bs =>
      refine spec_mono (and_spec (has_scope_spec p d node.scope) fun _ =>
        branches_scoped_spec p _ _) fun b hb => ?_
      rw [hb, deref_val, forall_parts_choose]
      simp
    | Probe a =>
      refine spec_mono (has_scope_spec p a node.scope) fun b hb => ?_
      rw [hb]
      simp [parts]
    | Implicit g => simp [parts]
    | Veto k m => simp [parts]
    | _ => simp [parts]
  · have hl : p.scopes.val.length ≤ node.scope.val := by scalar_tac
    simp [List.getElem?_eq_none hl]

/-! ## Ranks (6.2) -/

@[step]
theorem operands_ranked_spec (p : Program) (es : Slice Usize) (rank : Usize) :
    checking.operands_ranked p es rank
      ⦃ b => b = true ↔ ∀ e ∈ es.val, HasRankBelow p e rank ⦄ := by
  unfold checking.operands_ranked checking.operands_ranked_loop
  exact each_spec es _ (fun e _ => has_rank_below_spec p e rank)
    (checking.operand_ranked p es rank) (fun _ => rfl)
    (checking.operands_ranked_loop.body p es rank) fun _ _ => rfl

@[step]
theorem branches_ranked_spec (p : Program) (bs : Slice Branch) (rank : Usize) :
    checking.branches_ranked p bs rank ⦃ b => b = true ↔ ∀ a ∈ bs.val,
      HasRankBelow p a.condition rank ∧ HasRankBelow p a.body rank ⦄ := by
  unfold checking.branches_ranked checking.branches_ranked_loop
  exact each_spec bs _
    (fun a _ => and_spec (has_rank_below_spec p a.condition rank)
      fun _ => has_rank_below_spec p a.body rank)
    (checking.branch_ranked p bs rank) (fun _ => rfl)
    (checking.branches_ranked_loop.body p bs rank) fun _ _ => rfl

@[step]
theorem predicates_ranked_spec (p : Program) (cs : Slice Predicate) (rank : Usize) :
    checking.predicates_ranked p cs rank
      ⦃ b => b = true ↔ ∀ c ∈ cs.val, HasRankBelow p c.condition rank ⦄ := by
  unfold checking.predicates_ranked checking.predicates_ranked_loop
  exact each_spec cs _ (fun c _ => has_rank_below_spec p c.condition rank)
    (checking.predicate_ranked p cs rank) (fun _ => rfl)
    (checking.predicates_ranked_loop.body p cs rank) fun _ _ => rfl

theorem parameter_ranked_spec (p : Program) (x : Parameter) (rank : Usize) :
    checking.parameter_ranked p x rank ⦃ b => b = true ↔
      (∀ t, x.default = some t → HasRankBelow p t rank) ∧
      ∀ c ∈ x.predicates.val, HasRankBelow p c.condition rank ⦄ := by
  unfold checking.parameter_ranked
  have h := predicates_ranked_spec p (alloc.vec.Vec.deref x.predicates) rank
  rw [deref_val] at h
  refine and_spec ?_ fun _ => h
  unfold checking.default_ranked
  cases x.default with
  | none => simp
  | some t =>
    refine spec_mono (has_rank_below_spec p t rank) fun b hb => ?_
    simp [hb]

/-- The scope at an index, if there is one, is as good as the root scope. -/
theorem scope_at_spec (p : Program) (scope : Usize) : checking.scope_at p scope
    ⦃ s => (∃ x, p.scopes.val[scope.val]? = some x ∧ s = x) ∨
      (p.scopes.val[scope.val]? = none ∧ s = .Root) ⦄ := by
  unfold checking.scope_at
  simp only
  split_ifs with h
  · have hi : scope.val < p.scopes.val.length := by scalar_tac
    rw [index_eq (List.getElem?_eq_getElem hi)]
    simp [hi]
  · have hi : p.scopes.val.length ≤ scope.val := by scalar_tac
    simp [hi]

/-- What is checked of the parameter whose place a term of a scope is. -/
theorem own_check_spec (p : Program) (scope x : Usize) {f : Parameter → Result Bool}
    {P : Parameter → Prop} (hf : ∀ a, f a ⦃ b => b = true ↔ P a ⦄) :
    (do
      let s ← checking.scope_at p scope
      match s with
      | .Root => ok false
      | .Definition d =>
        let b ← checking.parameter_at p s x
        if b = true then do
          let d1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Definition)
            p.definitions d
          let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Parameter)
            d1.parameters x
          f a
        else ok false
      | .Provider _ => ok false
      | .Predicate _ _ => ok false) ⦃ b => b = true ↔ ∃ s a, p.scopes.val[scope.val]? = some s ∧
        scopeParameter p s x = some a ∧ P a ⦄ := by
  obtain ⟨s, ho, hs⟩ := spec_imp_exists (scope_at_spec p scope)
  rw [ho, bind_ok]
  clear ho
  rcases hs with ⟨y, hy, rfl⟩ | ⟨hn, rfl⟩
  · simp only [hy, Option.some.injEq, exists_and_left, exists_eq_left']
    rw [scopeParameter_iff]
    clear hy
    unfold checking.parameter_at
    cases s with
    | Definition d =>
      refine spec_mono (parameter_check_spec p d x (P := P) fun a _ => hf a) fun b hb => ?_
      rw [hb]
      simp
    | _ => simp
  · simp [hn]

/-- What is checked of the parameter whose value the binder of a scope is. -/
theorem binder_check_spec (p : Program) (scope : Usize) {f : Parameter → Result Bool}
    {P : Parameter → Prop} (hf : ∀ a, f a ⦃ b => b = true ↔ P a ⦄) :
    (do
      let s ← checking.scope_at p scope
      match s with
      | .Root => ok false
      | .Definition _ => ok false
      | .Provider _ => ok false
      | .Predicate d x =>
        let b ← checking.binder_scoped p s
        if b = true then do
          let d1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Definition)
            p.definitions d
          let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Parameter)
            d1.parameters x
          f a
        else ok false) ⦃ b => b = true ↔ ∃ s a, p.scopes.val[scope.val]? = some s ∧
        binderParameter p s = some a ∧ P a ⦄ := by
  obtain ⟨s, ho, hs⟩ := spec_imp_exists (scope_at_spec p scope)
  rw [ho, bind_ok]
  clear ho
  rcases hs with ⟨y, hy, rfl⟩ | ⟨hn, rfl⟩
  · simp only [hy, Option.some.injEq, exists_and_left, exists_eq_left']
    rw [binderParameter_iff]
    clear hy
    unfold checking.binder_scoped
    cases s with
    | Predicate d x =>
      refine spec_mono (parameter_check_spec p d x (P := P) fun a _ => hf a) fun b hb => ?_
      rw [hb]
      simp
    | _ => simp
  · simp [hn]

/-- What is checked of the field that a read in a scope reads. -/
theorem read_check_spec {p : Program} (hp : Sized p) (scope l : Usize)
    {f : Definition → Result Bool} {P : Usize × Ty × Usize → Prop}
    (hf : ∀ d g, (fields d)[l.val]? = some g → f d ⦃ b => b = true ↔ P g ⦄) :
    (do
      let o ← checking.valid_definition p scope
      match o with
      | none => ok false
      | some d =>
        let d1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Definition)
          p.definitions d
        let i ← checking.field_count d1
        if l < i then f d1 else ok false) ⦃ b => b = true ↔ ∃ definition g,
          scopeDefinition p scope = some definition ∧ (fields definition)[l.val]? = some g ∧
          P g ⦄ := by
  obtain ⟨o, ho, hx⟩ := spec_imp_exists (valid_definition_spec p scope)
  rw [ho, bind_ok]
  cases h : scopeIndex p scope with
  | none => rw [hx, h]; simp [scopeIndex_none h]
  | some d =>
    obtain ⟨definition, hd, hsd⟩ := scopeIndex_some h
    rw [hx, h]
    obtain ⟨n, hn, hv⟩ := field_count_eq (Sized.fields hp hd)
    simp only [index_eq hd, hn, bind_ok, hsd, Option.some.injEq, exists_and_left, exists_eq_left']
    split_ifs with hl
    · have hl' : l.val < (fields definition).length := by scalar_tac
      have hg := List.getElem?_eq_getElem hl'
      refine spec_mono (hf definition _ hg) fun b hb => ?_
      rw [hb, hg]
      simp
    · have hl' : (fields definition).length ≤ l.val := by scalar_tac
      simp [List.getElem?_eq_none hl']

/-- What is checked of the field with a label. -/
theorem label_check_spec {d : Definition} (hd : FieldsSized d) (label : Usize)
    {f : Usize → Result Bool} {P : Usize × Ty × Usize → Prop}
    (hf : ∀ l g, (fields d)[l.val]? = some g → f l ⦃ b => b = true ↔ P g ⦄) :
    (do
      let o ← checking.find_field d label
      match o with
      | none => ok false
      | some l => f l) ⦃ b => b = true ↔ ∃ g, fieldOf d label = some g ∧ P g ⦄ := by
  step with find_field_spec hd as ⟨r, hr⟩
  cases r with
  | none => simp [fieldIndex_none hr.symm]
  | some l =>
    obtain ⟨g, hg, ho, -⟩ := fieldIndex_some hr.symm
    refine spec_mono (hf l g hg) fun b hb => ?_
    rw [hb, ho]
    simp

theorem exists_and_assoc {α β : Type} {P : α → Prop} {Q : α → β → Prop} {R : β → Prop} :
    (∃ a, P a ∧ ∃ b, Q a b ∧ R b) ↔ ∃ a b, P a ∧ Q a b ∧ R b := by
  constructor
  · rintro ⟨a, ha, b, hb⟩; exact ⟨a, b, ha, hb⟩
  · rintro ⟨a, b, ha, hb⟩; exact ⟨a, ha, b, hb⟩

theorem fields_ranked_spec {p : Program} (hp : Sized p) (ds : Slice Usize) (label rank : Usize) :
    checking.fields_ranked p ds label rank ⦃ b => b = true ↔ ∀ d ∈ ds.val, ∃ definition f,
      p.definitions.val[d.val]? = some definition ∧ fieldOf definition label = some f ∧
      HasRankBelow p f.2.2 rank ⦄ := by
  unfold checking.fields_ranked checking.fields_ranked_loop
  simp only [← exists_and_assoc]
  refine each_spec ds _ (fun d _ => at_spec p.definitions d fun definition hd =>
      label_check_spec (Sized.fields hp hd) label fun l g hg => ?_)
    (checking.field_ranked p ds label rank) (fun _ => rfl)
    (checking.fields_ranked_loop.body p ds label rank) fun _ _ => rfl
  step with field_term_spec hg as ⟨t, ht⟩
  rw [← ht]
  exact has_rank_below_spec p t rank

theorem arguments_ranked_spec (p : Program) (callee : Definition) (xs : Slice Argument) :
    checking.arguments_ranked p callee xs ⦃ b => b = true ↔ ∀ a ∈ xs.val, ∃ parameter own,
      callee.parameters.val[a.parameter.val]? = some parameter ∧
      p.terms.val[parameter.term.val]? = some own ∧ HasRankBelow p a.term own.rank ⦄ := by
  unfold checking.arguments_ranked checking.arguments_ranked_loop
  simp only [← exists_and_assoc]
  exact each_spec xs _ (fun a _ => at_spec callee.parameters a.parameter fun parameter _ =>
      at_spec p.terms parameter.term fun own _ => has_rank_below_spec p a.term own.rank)
    (checking.argument_ranked p callee xs) (fun _ => rfl)
    (checking.arguments_ranked_loop.body p callee xs) fun _ _ => rfl

@[step]
theorem providers_ranked_spec (p : Program) (bs : Slice Provider) :
    checking.providers_ranked p bs ⦃ b => b = true ↔ ProvidersRanked p bs.val ⦄ := by
  unfold checking.providers_ranked checking.providers_ranked_loop
  exact each_spec bs _ (fun b _ => at_spec p.implicits b.implicit fun i _ =>
      has_rank_below_spec p b.term i.rank)
    (checking.provider_ranked p bs) (fun _ => rfl)
    (checking.providers_ranked_loop.body p bs) fun _ _ => rfl

theorem apply_ranked_spec (p : Program) (a : Application) :
    checking.apply_ranked p a ⦃ b => b = true ↔ ProvidersRanked p a.providers.val ∧
      ∃ callee, p.definitions.val[a.definition.val]? = some callee ∧
        ∀ x ∈ a.arguments.val, ∃ parameter own,
          callee.parameters.val[x.parameter.val]? = some parameter ∧
          p.terms.val[parameter.term.val]? = some own ∧ HasRankBelow p x.term own.rank ⦄ := by
  unfold checking.apply_ranked
  refine spec_mono (at_spec p.definitions a.definition fun callee _ =>
    and_spec (arguments_ranked_spec p callee _) fun _ => providers_ranked_spec p _) fun b hb => ?_
  rw [hb, deref_val, deref_val]
  constructor
  · rintro ⟨c, h1, h2, h3⟩; exact ⟨h3, c, h1, h2⟩
  · rintro ⟨h3, c, h1, h2⟩; exact ⟨c, h1, h2, h3⟩

/-- 6.2, for one term. -/
@[step]
theorem is_ranked_spec {p : Program} (hp : Sized p) {e : Usize} {node : Node}
    (he : p.terms.val[e.val]? = some node) :
    checking.is_ranked p e ⦃ b => b = true ↔ Ranked p node ⦄ := by
  unfold checking.is_ranked Ranked
  rw [index_eq he, bind_ok]
  cases ht : node.term with
  | Parameter x =>
    have h := own_check_spec p node.scope x fun a => parameter_ranked_spec p a node.rank
    refine spec_mono h fun b hb => ?_
    rw [hb]
    simp [parts]
  | Read l =>
    unfold checking.read_ranked
    refine spec_mono (read_check_spec hp node.scope l (P := fun f => HasRankBelow p f.2.2 node.rank)
      fun d g hg => ?_) fun b hb => ?_
    · step with field_term_spec hg as ⟨t, ht⟩
      rw [← ht]
      exact has_rank_below_spec p t node.rank
    · rw [hb]
      simp [parts]
  | Implicit g =>
    refine spec_mono (at_spec p.implicits g (P := fun i => i.rank.val < node.rank.val)
      fun i _ => by simp) fun b hb => ?_
    rw [hb]
    simp [parts]
  | Project a label ds =>
    refine spec_mono (and_spec (has_rank_below_spec p a node.rank) fun _ =>
      fields_ranked_spec hp _ label node.rank) fun b hb => ?_
    rw [hb, deref_val]
    simp [parts]
  | Apply a =>
    refine spec_mono (apply_ranked_spec p a) fun b hb => ?_
    rw [hb]
    simp [parts]
  | Primitive op es =>
    refine spec_mono (operands_ranked_spec p _ _) fun b hb => ?_
    rw [hb, deref_val]
    simp [parts]
  | Junction β es =>
    refine spec_mono (operands_ranked_spec p _ _) fun b hb => ?_
    rw [hb, deref_val]
    simp [parts]
  | Choose d bs =>
    refine spec_mono (and_spec (has_rank_below_spec p d node.rank) fun _ =>
      branches_ranked_spec p _ _) fun b hb => ?_
    rw [hb, deref_val, forall_parts_choose]
    simp
  | Probe a =>
    refine spec_mono (has_rank_below_spec p a node.rank) fun b hb => ?_
    rw [hb]
    simp [parts]
  | _ => simp [parts]

/-! ## Types (6.3) -/

theorem fields_typed_spec {p : Program} (hp : Sized p) (ds : Slice Usize) (label : Usize) (T : Ty) :
    checking.fields_typed p ds label T ⦃ b => b = true ↔ ∀ d ∈ ds.val, ∃ definition f,
      p.definitions.val[d.val]? = some definition ∧ fieldOf definition label = some f ∧
      Rules.Subtype f.2.1 T ⦄ := by
  unfold checking.fields_typed checking.fields_typed_loop
  simp only [← exists_and_assoc]
  exact each_spec ds _ (fun d _ => at_spec p.definitions d fun definition hd =>
      label_check_spec (Sized.fields hp hd) label fun l g hg => field_fits_spec T hg)
    (checking.field_typed p ds label T) (fun _ => rfl)
    (checking.fields_typed_loop.body p ds label T) fun _ _ => rfl

theorem operand_is_instance_spec (p : Program) (a : Usize) (ds : Slice Usize) :
    checking.operand_is_instance p a ds ⦃ b => b = true ↔ ∃ operand own,
      p.terms.val[a.val]? = some operand ∧ operand.ty.lists.val = 0 ∧
      operand.ty.base = .Instance own ∧ ∀ d ∈ own.val, d ∈ ds.val ⦄ := by
  refine spec_mono (at_spec p.terms a fun n _ => is_instance_of_spec n.ty ds) fun b hb => ?_
  rw [hb]
  simp only [exists_and_left]

theorem arguments_typed_spec (p : Program) (callee : Definition) (xs : Slice Argument) :
    checking.arguments_typed p callee xs ⦃ b => b = true ↔ ∀ a ∈ xs.val, ∃ parameter,
      callee.parameters.val[a.parameter.val]? = some parameter ∧
      HasType p a.term parameter.declared ⦄ := by
  unfold checking.arguments_typed checking.arguments_typed_loop
  exact each_spec xs _ (fun a _ => at_spec callee.parameters a.parameter fun parameter _ =>
      has_type_spec p a.term parameter.declared)
    (checking.argument_typed p callee xs) (fun _ => rfl)
    (checking.arguments_typed_loop.body p callee xs) fun _ _ => rfl

@[step]
theorem providers_typed_spec (p : Program) (bs : Slice Provider) :
    checking.providers_typed p bs ⦃ b => b = true ↔ ProvidersTyped p bs.val ⦄ := by
  unfold checking.providers_typed checking.providers_typed_loop
  exact each_spec bs _ (fun b _ => at_spec p.implicits b.implicit fun i _ =>
      has_type_spec p b.term i.declared)
    (checking.provider_typed p bs) (fun _ => rfl)
    (checking.providers_typed_loop.body p bs) fun _ _ => rfl

theorem is_provided_spec (x : Parameter) (bound : Bool) : checking.is_provided x bound
    ⦃ b => b = true ↔ bound = true ∨ x.default ≠ none ∨ ¬ IsInstanceType x.declared ⦄ := by
  unfold checking.is_provided
  cases bound with
  | true => simp
  | false =>
    cases x.default with
    | some t => simp
    | none =>
      simp only [Bool.false_eq_true, ite_false, core.option.Option.is_some, Option.isSome_none]
      step as ⟨b, hb⟩
      simp [← hb]

/-- 6.4, rule 6: the parameters of instance types have a term. -/
@[step]
theorem all_provided_spec (callee : Definition) (xs : Slice Argument) :
    checking.all_provided callee xs ⦃ b => b = true ↔ Provided callee xs.val ⦄ := by
  unfold checking.all_provided checking.all_provided_loop
  refine spec_mono (all_loop_spec (alloc.vec.Vec.len callee.parameters)
    (checking.parameter_provided callee xs)
    (P := fun i => ∀ parameter, callee.parameters.val[i]? = some parameter →
      argumentOf xs.val (usize i) ≠ none ∨ parameter.default ≠ none ∨
        ¬ IsInstanceType parameter.declared) (fun i hi => ?_)
    (checking.all_provided_loop.body callee xs) fun _ _ => rfl) fun b hb => ?_
  · have hi' : i.val < callee.parameters.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hi'
    unfold checking.parameter_provided
    rw [index_eq hg, bind_ok]
    step as ⟨o, ho⟩
    refine spec_mono (is_provided_spec _ _) fun b hb => ?_
    rw [hb, usize_val, hg, ← ho]
    cases o <;> simp
  · rw [hb, Provided]
    constructor
    · intro h x parameter hx
      have := h x.val (by have := (List.getElem?_eq_some_iff.mp hx).1; scalar_tac) parameter hx
      rwa [usize_val] at this
    · intro h i hi parameter hx
      exact h (usize i) parameter (by rwa [val_usize (by scalar_tac)])

theorem apply_typed_spec (p : Program) (a : Application) (T : Ty) :
    checking.apply_typed p a T ⦃ b => b = true ↔
      (T.lists.val = 0 ∧ ∃ ds, T.base = .Instance ds ∧ a.definition ∈ ds.val) ∧
      ProvidersTyped p a.providers.val ∧
      ∃ callee, p.definitions.val[a.definition.val]? = some callee ∧
        Provided callee a.arguments.val ∧
        ∀ x ∈ a.arguments.val, ∃ parameter,
          callee.parameters.val[x.parameter.val]? = some parameter ∧
          HasType p x.term parameter.declared ⦄ := by
  unfold checking.apply_typed
  cases hg : p.definitions.val[a.definition.val]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp hg
    simp only
    split_ifs with h
    · scalar_tac
    · simp
  | some callee =>
    rw [index_eq hg]
    simp only [bind_ok]
    refine spec_mono (guard_spec fun _ => and_spec (has_instance_spec T _) fun _ =>
      and_spec (arguments_typed_spec p callee _) fun _ => and_spec (all_provided_spec callee _)
        fun _ => providers_typed_spec p _) fun b hb => ?_
    have h : a.definition < alloc.vec.Vec.len p.definitions := by
      have := (List.getElem?_eq_some_iff.mp hg).1
      scalar_tac
    rw [hb]
    simp only [h, deref_val, true_and, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h4, h3, h2⟩
    · rintro ⟨h1, h4, h3, h2⟩; exact ⟨h1, h2, h3, h4⟩

/-- The kind of a term, when it has one. -/
def kindAt (p : Program) (e : Usize) : Option Kind :=
  (p.terms.val[e.val]?).bind fun node => kindOfType node.ty

theorem hasKind_iff {p : Program} {e : Usize} {k : Kind} :
    HasKind p e k ↔ kindAt p e = some k := by
  simp [HasKind, kindAt, Option.bind_eq_some_iff]

theorem operand_kind_spec (p : Program) (e : Usize) :
    checking.operand_kind p e ⦃ r => r = kindAt p e ⦄ := by
  unfold checking.operand_kind kindAt
  simp only
  split_ifs with h
  · have hi : e.val < p.terms.val.length := by scalar_tac
    rw [index_eq (List.getElem?_eq_getElem hi)]
    simp [hi]
  · have hi : p.terms.val.length ≤ e.val := by scalar_tac
    simp [hi]

theorem row_gives_spec (o : Option Kind) (T : Ty) : checking.row_gives o T
    ⦃ b => b = true ↔ ∃ k, o = some k ∧ kindOfType T = some k ⦄ := by
  unfold checking.row_gives
  cases o with
  | none => simp
  | some k =>
    refine spec_mono (is_spec T k) fun b hb => ?_
    simp [hb]

theorem unary_typed_spec (p : Program) (op : Operator) (a : Usize) (T : Ty) :
    checking.unary_typed p op a T ⦃ b => b = true ↔ ∃ ks k,
      List.Forall₂ (HasKind p) [a] ks ∧ Row op ks k ∧ kindOfType T = some k ⦄ := by
  unfold checking.unary_typed
  step with operand_kind_spec p a as ⟨o, ho⟩
  cases o with
  | none => simp [List.forall₂_cons_left_iff, hasKind_iff, ← ho]
  | some x =>
    simp only [lift, bind_ok]
    step with row_spec as ⟨o1, ho1⟩
    refine spec_mono (row_gives_spec _ T) fun b hb => ?_
    rw [hb, ho1]
    simp [List.forall₂_cons_left_iff, hasKind_iff, ← ho, row_iff]

theorem binary_typed_spec (p : Program) (op : Operator) (a b : Usize) (T : Ty) :
    checking.binary_typed p op a b T ⦃ r => r = true ↔ ∃ ks k,
      List.Forall₂ (HasKind p) [a, b] ks ∧ Row op ks k ∧ kindOfType T = some k ⦄ := by
  unfold checking.binary_typed
  step with operand_kind_spec p a as ⟨o, ho⟩
  cases o with
  | none => simp [List.forall₂_cons_left_iff, hasKind_iff, ← ho]
  | some x =>
    simp only
    step with operand_kind_spec p b as ⟨o', ho'⟩
    cases o' with
    | none => simp [List.forall₂_cons_left_iff, hasKind_iff, ← ho']
    | some y =>
      simp only [lift, bind_ok]
      step with row_spec as ⟨o1, ho1⟩
      refine spec_mono (row_gives_spec _ T) fun r hr => ?_
      rw [hr, ho1]
      simp [List.forall₂_cons_left_iff, hasKind_iff, ← ho, ← ho', row_iff]

/-- 6.3, primitive. -/
theorem primitive_typed_spec (p : Program) (op : Operator) (es : Slice Usize) (T : Ty) :
    checking.primitive_typed p op es T ⦃ b => b = true ↔ ∃ ks k,
      List.Forall₂ (HasKind p) es.val ks ∧ Row op ks k ∧ kindOfType T = some k ⦄ := by
  unfold checking.primitive_typed
  simp only
  split_ifs with h1 h2
  · have hl : es.val.length = 1 := by scalar_tac
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
    step as ⟨x, hx⟩
    have : x = a := by simpa [ha] using hx
    rw [this, ha]
    exact unary_typed_spec p op a T
  · have hl : es.val.length = 2 := by scalar_tac
    obtain ⟨a, b, ha⟩ := List.length_eq_two.mp hl
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hxa : x = a := by simpa [ha] using hx
    have hyb : y = b := by simpa [ha] using hy
    rw [hxa, hyb, ha]
    exact binary_typed_spec p op a b T
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨ks, k, hf, hr, -⟩
    have hl := hf.length_eq
    have hl1 : es.val.length ≠ 1 := by scalar_tac
    have hl2 : es.val.length ≠ 2 := by scalar_tac
    cases hr <;> simp_all

theorem operands_boolean_spec (p : Program) (es : Slice Usize) :
    checking.operands_boolean p es ⦃ b => b = true ↔ ∀ e ∈ es.val, HasKind p e .Boolean ⦄ := by
  unfold checking.operands_boolean checking.operands_boolean_loop
  exact each_spec es _ (fun e _ => has_kind_spec p e .Boolean)
    (checking.operand_boolean p es) (fun _ => rfl)
    (checking.operands_boolean_loop.body p es) fun _ _ => rfl

theorem branches_typed_spec (p : Program) (bs : Slice Branch) (T : Ty) :
    checking.branches_typed p bs T ⦃ b => b = true ↔ ∀ a ∈ bs.val,
      HasKind p a.condition .Boolean ∧ HasType p a.body T ⦄ := by
  unfold checking.branches_typed checking.branches_typed_loop
  exact each_spec bs _
    (fun a _ => and_spec (has_kind_spec p a.condition .Boolean) fun _ => has_type_spec p a.body T)
    (checking.branch_typed p bs T) (fun _ => rfl)
    (checking.branches_typed_loop.body p bs T) fun _ _ => rfl

/-- 6.3, for one term. -/
@[step]
theorem is_typed_spec {p : Program} (hp : Sized p) {e : Usize} {node : Node}
    (he : p.terms.val[e.val]? = some node) :
    checking.is_typed p e ⦃ b => b = true ↔ Typed p node ⦄ := by
  unfold checking.is_typed Typed
  rw [index_eq he, bind_ok]
  cases ht : node.term with
  | Boolean b => exact is_spec _ _
  | Number r => exact and_spec (is_spec _ _) fun _ => is_exact_spec r
  | Ratio r => exact and_spec (is_spec _ _) fun _ => is_exact_spec r
  | Parameter x =>
    unfold checking.own_typed
    have h := own_check_spec p node.scope x fun a => type_fits_spec a.declared node.ty
    exact h
  | Read l =>
    unfold checking.read_typed
    have h := read_check_spec hp node.scope l (P := fun f => Rules.Subtype f.2.1 node.ty)
      fun d g hg => field_fits_spec node.ty hg
    exact h
  | Binder =>
    unfold checking.binder_typed
    have h := binder_check_spec p node.scope fun a => type_fits_spec a.declared node.ty
    exact h
  | Implicit g => exact at_spec p.implicits g fun i _ => type_fits_spec i.declared node.ty
  | Project a label ds =>
    have h1 := operand_is_instance_spec p a (alloc.vec.Vec.deref ds)
    have h2 := fields_typed_spec hp (alloc.vec.Vec.deref ds) label node.ty
    rw [deref_val] at h1 h2
    exact and_spec h1 fun _ => h2
  | Apply a => exact apply_typed_spec p a node.ty
  | Primitive op es =>
    have h := primitive_typed_spec p op (alloc.vec.Vec.deref es) node.ty
    rw [deref_val] at h
    exact h
  | Junction β es =>
    have h := operands_boolean_spec p (alloc.vec.Vec.deref es)
    rw [deref_val] at h
    exact and_spec (is_spec _ _) fun _ => h
  | Choose d bs =>
    have h := branches_typed_spec p (alloc.vec.Vec.deref bs) node.ty
    rw [deref_val] at h
    exact and_spec (has_type_spec p d node.ty) fun _ => h
  | Veto k m => simp
  | Probe a => exact and_spec (is_spec _ _) fun _ => by simp

end Lemma.Proofs
