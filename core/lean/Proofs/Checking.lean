import Proofs.Dates
import Proofs.Numbers
import Proofs.TypeFunctions

/-! The premises of terms (`core/src/checking.rs`), with the operator table
(`core/src/operators.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open programs Specification

/-- A loop that checks every element of a vector. -/
theorem each_vec_spec {α : Type} (v : alloc.vec.Vec α) (g : α → Result Bool) {P : α → Prop}
    (hg : ∀ a ∈ v.val, g a ⦃ b => b = true ↔ P a ⦄) (f : Usize → Result Bool)
    (hf : ∀ i, f i = do
      let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
      g a)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (hbody : ∀ all i, body all i =
      if i < alloc.vec.Vec.len v then
        if all = true then do
          let all1 ← f i
          let i1 ← i + 1#usize
          ok (cont (all1, i1))
        else ok (done all)
      else ok (done all)) :
    loop (fun x => match x with | (all, i) => body all i) (true, 0#usize)
      ⦃ r => r = true ↔ ∀ a ∈ v.val, P a ⦄ := by
  refine spec_mono (all_loop_spec (alloc.vec.Vec.len v) f
    (P := fun i => ∀ h : i < v.val.length, P v.val[i]) (fun i hi => ?_) body hbody) fun b hb => ?_
  · have hi' : i.val < v.val.length := by scalar_tac
    rw [hf, index_eq (List.getElem?_eq_getElem hi'), bind_ok]
    refine spec_mono (hg _ (List.getElem_mem hi')) fun b hb => ?_
    rw [hb]
    exact ⟨fun h _ => h, fun h => h hi'⟩
  · rw [hb, ← forall_getElem]
    constructor
    · intro h i hi; exact h i (by simpa using hi) hi
    · intro h i _ hi; exact h i hi

/-- A loop that looks for an element of a vector. -/
theorem some_vec_spec {α : Type} (v : alloc.vec.Vec α) (g : α → Result Bool) {P : α → Prop}
    (hg : ∀ a ∈ v.val, g a ⦃ b => b = true ↔ P a ⦄) (f : Usize → Result Bool)
    (hf : ∀ i, f i = do
      let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
      g a)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (hbody : ∀ any i, body any i =
      if i < alloc.vec.Vec.len v then
        if any = true then ok (done any)
        else do
          let any1 ← f i
          let i1 ← i + 1#usize
          ok (cont (any1, i1))
      else ok (done any)) :
    loop (fun x => match x with | (any, i) => body any i) (false, 0#usize)
      ⦃ r => r = true ↔ ∃ a ∈ v.val, P a ⦄ := by
  refine spec_mono (any_loop_spec (alloc.vec.Vec.len v) f
    (P := fun i => ∃ h : i < v.val.length, P v.val[i]) (fun i hi => ?_) body hbody) fun b hb => ?_
  · have hi' : i.val < v.val.length := by scalar_tac
    rw [hf, index_eq (List.getElem?_eq_getElem hi'), bind_ok]
    refine spec_mono (hg _ (List.getElem_mem hi')) fun b hb => ?_
    rw [hb]
    exact ⟨fun h => ⟨hi', h⟩, fun h => h.2⟩
  · rw [hb, ← exists_getElem]
    constructor
    · rintro ⟨i, -, h⟩; exact ⟨i, h⟩
    · rintro ⟨i, h, hp⟩; exact ⟨i, by simpa using h, h, hp⟩

/-! ## The operator table (8.2) -/

/-- 8.2 as a function. -/
def rowOf : Operator → List Kind → Option Kind
  | .Not, [.Boolean] => some .Boolean
  | .ToNumber, [.Ratio] => some .Number
  | .ToRatio, [.Number] => some .Ratio
  | .Sqrt, [.Number] => some .Number
  | .Sin, [.Number] => some .Number
  | .Cos, [.Number] => some .Number
  | .Tan, [.Number] => some .Number
  | .Asin, [.Number] => some .Number
  | .Acos, [.Number] => some .Number
  | .Atan, [.Number] => some .Number
  | .Log, [.Number] => some .Number
  | .Exp, [.Number] => some .Number
  | .TextLength, [.Text] => some .Number
  | .ToTime, [.Date] => some .Time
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
  | .Power, [.Number, .Number] => some .Number
  | .Power, [.Number, .Ratio] => some .Number
  | .Power, [.Ratio, .Number] => some .Ratio
  | .Power, [.Ratio, .Ratio] => some .Ratio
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
  | .Less, [.Date, .Date] => some .Boolean
  | .Less, [.Time, .Time] => some .Boolean
  | .AtMost, [.Number, .Number] => some .Boolean
  | .AtMost, [.Ratio, .Ratio] => some .Boolean
  | .AtMost, [.Date, .Date] => some .Boolean
  | .AtMost, [.Time, .Time] => some .Boolean
  | .Greater, [.Number, .Number] => some .Boolean
  | .Greater, [.Ratio, .Ratio] => some .Boolean
  | .Greater, [.Date, .Date] => some .Boolean
  | .Greater, [.Time, .Time] => some .Boolean
  | .AtLeast, [.Number, .Number] => some .Boolean
  | .AtLeast, [.Ratio, .Ratio] => some .Boolean
  | .AtLeast, [.Date, .Date] => some .Boolean
  | .AtLeast, [.Time, .Time] => some .Boolean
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
    simp only [Ordered, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp at ho <;> rcases ho with rfl | rfl | rfl | rfl <;> rfl
  | is => simp [rowOf]
  | not => rfl
  | toNumber => rfl
  | toRatio => rfl
  | function ho =>
    simp at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | power hk hl => rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> rfl
  | textLength => rfl
  | toTime => rfl

theorem rowOf_row {op ks k} (h : rowOf op ks = some k) : Row op ks k := by
  unfold rowOf at h
  split at h <;> first
    | (injection h with h; subst h;
       first
       | exact .not | exact .toNumber | exact .toRatio | exact .productRight
       | exact .textLength | exact .toTime | exact .function (by decide)
       | exact .productRatio | exact .product (.inl rfl) | exact .product (.inr rfl)
       | exact .absolute (.inl rfl) | exact .absolute (.inr rfl)
       | (refine .rounding ?_ (.inl rfl); decide) | (refine .rounding ?_ (.inr rfl); decide)
       | (refine .stepping ?_ (.inl rfl); decide) | (refine .stepping ?_ (.inr rfl); decide)
       | (refine .additive ?_ (.inl rfl); decide) | (refine .additive ?_ (.inr rfl); decide)
       | exact .ordering (by decide) (by simp [Ordered])
       | exact .quotient (.inl rfl) (.inl rfl) | exact .quotient (.inl rfl) (.inr rfl)
       | exact .quotient (.inr rfl) (.inl rfl) | exact .quotient (.inr rfl) (.inr rfl)
       | exact .power (.inl rfl) (.inl rfl) | exact .power (.inl rfl) (.inr rfl)
       | exact .power (.inr rfl) (.inl rfl) | exact .power (.inr rfl) (.inr rfl))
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

/-- The term of the node is a request value. -/
@[step]
theorem is_request_value_spec (node : Node) :
    checking.is_given_term node ⦃ b => b = true ↔ ∃ x, node.term = .Given x ⦄ := by
  unfold checking.is_given_term
  cases node.term <;> simp

@[step]
theorem has_scope_spec (p : Program) (e scope : Usize) :
    checking.has_scope p e scope ⦃ b => b = true ↔ HasScope p e scope ⦄ :=
  at_spec p.terms e fun node _ => guard_spec fun _ => by
    step as ⟨b, hb⟩
    rw [decide_eq_true_iff, hb, not_exists]

@[step]
theorem has_rank_below_spec (p : Program) (e rank : Usize) :
    checking.has_rank_below p e rank ⦃ b => b = true ↔ HasRankBelow p e rank ⦄ :=
  at_spec p.terms e fun _ _ => by simp

/-- A rank and a layer as a level. -/
def level (l : checking.Level) : Specification.Level := ⟨l.rank.val, l.layer.val⟩

theorem level_below_spec (a b : checking.Level) : checking.level_below a b
    ⦃ r => r = true ↔ (level a).Below (level b) ⦄ := by
  unfold checking.level_below Specification.Level.Below level
  simp only [UScalar.lt_equiv, UScalar.eq_equiv]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

theorem level_at_most_spec (a b : checking.Level) : checking.level_at_most a b
    ⦃ r => r = true ↔ (level a).AtMost (level b) ⦄ := by
  unfold checking.level_at_most Specification.Level.AtMost level
  simp only [UScalar.lt_equiv, UScalar.eq_equiv]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

/-- The level of a term is that of its rank and its layer. -/
def nodeLevel (node : Node) : checking.Level := ⟨node.rank, node.layer⟩

theorem level_of_eq (node : Node) : checking.level_of node = ok (nodeLevel node) := rfl

theorem level_nodeLevel (node : Node) : level (nodeLevel node) = levelOf node := rfl

/-- The level of a variable is that of its rank and its layer. -/
def ownLevel (v : Variable) : checking.Level := ⟨v.rank, v.layer⟩

theorem variable_level_eq (v : Variable) : checking.variable_level v = ok (ownLevel v) := rfl

theorem level_ownLevel (v : Variable) : level (ownLevel v) = variableLevel v := rfl

@[step]
theorem is_below_spec (p : Program) (e : Usize) (l : checking.Level) :
    checking.is_below p e l ⦃ b => b = true ↔ IsBelow p e (level l) ⦄ :=
  at_spec p.terms e fun node _ => by
    rw [level_of_eq, bind_ok]
    exact level_below_spec (nodeLevel node) l

/-- The term is at most at the level. -/
theorem is_at_most_level_spec (p : Program) (e : Usize) (l : checking.Level) :
    checking.is_at_most p e l ⦃ b => b = true ↔ ∃ node, p.terms.val[e.val]? = some node ∧
      (levelOf node).AtMost (level l) ⦄ :=
  at_spec p.terms e fun node _ => by
    rw [level_of_eq, bind_ok]
    exact level_at_most_spec (nodeLevel node) l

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

@[step]
theorem valid_definition_spec (p : Program) (scope : Usize) :
    checking.valid_definition p scope ⦃ r => r = definitionIn p scope ⦄ := by
  unfold checking.valid_definition definitionIn
  simp only
  split_ifs with h
  · have hi : scope.val < p.scopes.val.length := by scalar_tac
    step as ⟨s, hs⟩
    rw [List.getElem?_eq_getElem hi, ← hs]
    simp only [definition_of_eq, checking.below, bind_ok, Option.bind_eq_bind, Option.bind_some]
    cases definitionOf s with
    | none => simp
    | some d =>
      change (if d < p.definitions.len then ok (some d) else ok none) ⦃ _ ⦄
      rw [Option.bind_some]
      split_ifs with hd hd' hd'
      · simp
      · scalar_tac
      · scalar_tac
      · simp
  · have hi : p.scopes.val.length ≤ scope.val := by scalar_tac
    simp [List.getElem?_eq_none hi]

theorem definitionIn_some {p : Program} {scope d : Usize} (h : definitionIn p scope = some d) :
    ∃ definition, p.definitions.val[d.val]? = some definition ∧
      scopeDefinition p scope = some definition := by
  unfold definitionIn at h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d', hd', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hd
  obtain rfl := Option.some.inj h
  refine ⟨_, List.getElem?_eq_getElem hd, ?_⟩
  simp [scopeDefinition, hs, hd', hd]

theorem definitionIn_none {p : Program} {scope : Usize} (h : definitionIn p scope = none) :
    scopeDefinition p scope = none := by
  unfold definitionIn at h
  unfold scopeDefinition
  cases hs : p.scopes.val[scope.val]? with
  | none => simp
  | some s =>
    rw [hs] at h
    cases hd : definitionOf s with
    | none => simp [hd]
    | some d => simpa [hd] using h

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
theorem field_type_spec {d : Definition} {l : Usize} {f : Usize × Ty × Usize}
    (h : (fields d)[l.val]? = some f) : checking.field_type d l ⦃ T => T = f.2.1 ⦄ := by
  have hl := (List.getElem?_eq_some_iff.mp h).1
  rw [fields_length] at hl
  unfold checking.field_type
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

theorem is_position_spec (o : Option Usize) (l : Usize) :
    checking.is_position o l ⦃ b => b = true ↔ o = some l ⦄ := by
  unfold checking.is_position
  cases o <;> simp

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

/-- The argument that binds a parameter. -/
@[step]
theorem find_argument_spec (arguments : Slice Argument) (x : Usize) :
    checking.find_argument arguments x ⦃ r => r = argumentOf arguments.val x ⦄ := by
  unfold checking.find_argument checking.find_argument_loop
  refine spec_mono (find_loop_spec (Slice.len arguments) (checking.argument_at arguments x)
    (g := fun i => (arguments.val[i]?).bind fun a =>
      if a.parameter = x then some a else none) (fun i hi => ?_)
    (checking.find_argument_loop.body arguments x) fun _ _ => rfl) fun r hr => ?_
  · have hi' : i.val < arguments.val.length := by scalar_tac
    unfold checking.argument_at
    step as ⟨a, ha⟩
    rw [List.getElem?_eq_getElem hi', Option.bind_some, ← ha]
    split_ifs <;> simp
  · have hl : (Slice.len arguments).val = arguments.val.length := by scalar_tac
    rw [hr, hl, findSome_range, argumentOf]
    simpa using findSome_if arguments.val (fun a => decide (a.parameter = x)) id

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
theorem given_scoped_spec (p : Program) (e : Usize) (s : Scope) (x : Usize) :
    checking.given_scoped p e s x ⦃ b => b = true ↔
      ∃ a, scopeParameter p s x = some a ∧ a.given = e ⦄ := by
  simp only [scopeParameter_iff]
  unfold checking.given_scoped checking.parameter_at
  cases s with
  | Definition d =>
    refine spec_mono (parameter_check_spec p d x (P := fun a => a.given = e)
      fun a _ => by simp) fun b hb => ?_
    rw [hb]
    simp
  | _ => simp

/-! ### Variables -/

theorem variablesOf_some {p : Program} {scope : Usize} {vs : alloc.vec.Vec Variable}
    (h : p.variables.val[scope.val]? = some vs) : variablesOf p scope = vs.val := by
  simp [variablesOf, h]

theorem variablesOf_none {p : Program} {scope : Usize}
    (h : p.variables.val[scope.val]? = none) : variablesOf p scope = [] := by
  simp [variablesOf, h]

/-- The number of the variables of a scope. -/
@[step]
theorem variable_count_spec (p : Program) (scope : Usize) :
    checking.variable_count p scope ⦃ n => n.val = (variablesOf p scope).length ⦄ := by
  unfold checking.variable_count
  simp only
  split_ifs with h
  · have hi : scope.val < p.variables.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hi
    rw [index_eq hg, bind_ok, variablesOf_some hg]
    simp
  · have hi : p.variables.val.length ≤ scope.val := by scalar_tac
    rw [variablesOf_none (List.getElem?_eq_none hi)]
    simp

/-- What is checked of a variable of a scope. -/
theorem variable_check_spec (p : Program) (scope k : Usize) {f : Variable → Result Bool}
    {P : Variable → Prop} (hf : ∀ v, f v ⦃ b => b = true ↔ P v ⦄) :
    (do
      let i ← checking.variable_count p scope
      if k < i then do
        let vs ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Variable)) p.variables scope
        let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Variable) vs k
        f v
      else ok false) ⦃ b => b = true ↔ ∃ v, (variablesOf p scope)[k.val]? = some v ∧ P v ⦄ := by
  step with variable_count_spec as ⟨n, hn⟩
  split_ifs with h
  · have hk : k.val < (variablesOf p scope).length := by scalar_tac
    have hv := List.getElem?_eq_getElem hk
    cases hg : p.variables.val[scope.val]? with
    | none =>
      rw [variablesOf_none hg] at hk
      simp at hk
    | some vs =>
      rw [index_usize_eq hg, bind_ok]
      rw [index_usize_eq (a := (variablesOf p scope)[k.val]) (by
        rw [← variablesOf_some hg]; exact hv), bind_ok]
      refine spec_mono (hf _) fun b hb => ?_
      rw [hb, hv]
      simp
  · have hk : (variablesOf p scope).length ≤ k.val := by scalar_tac
    simp [List.getElem?_eq_none hk]

/-- What holds of every variable of a scope and the one at its place among others. -/
def Alike (P : Variable → Variable → Prop) (outer inner : List Variable) : Prop :=
  ∀ (k : Nat) v, outer[k]? = some v → ∃ w, inner[k]? = some w ∧ P v w

/-- A loop that checks every variable with the one at its place among others. -/
theorem alike_spec (outer inner : Slice Variable) (g : Variable → Variable → Result Bool)
    {P : Variable → Variable → Prop} (hg : ∀ v w, g v w ⦃ b => b = true ↔ P v w ⦄)
    (f : Usize → Result Bool)
    (hf : ∀ k, f k = if k < Slice.len inner then do
      let v ← Slice.index_usize outer k
      let w ← Slice.index_usize inner k
      g v w
      else ok false)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (hbody : ∀ all i, body all i =
      if i < Slice.len outer then
        if all = true then do
          let all1 ← f i
          let i1 ← i + 1#usize
          ok (cont (all1, i1))
        else ok (done all)
      else ok (done all)) :
    loop (fun x => match x with | (all, i) => body all i) (true, 0#usize)
      ⦃ r => r = true ↔ Alike P outer.val inner.val ⦄ := by
  refine spec_mono (all_loop_spec (Slice.len outer) f
    (P := fun k => ∀ v, outer.val[k]? = some v → ∃ w, inner.val[k]? = some w ∧ P v w)
    (fun k hk => ?_) body hbody) fun r hr => ?_
  · have hk' : k.val < outer.val.length := by scalar_tac
    have hv := List.getElem?_eq_getElem hk'
    rw [hf]
    split_ifs with hc
    · have hc' : k.val < inner.val.length := by scalar_tac
      have hw := List.getElem?_eq_getElem hc'
      step as ⟨v, hv'⟩
      step as ⟨w, hw'⟩
      refine spec_mono (hg v w) fun b hb => ?_
      rw [hb, hv, hw, ← hv', ← hw']
      simp
    · have hc' : inner.val.length ≤ k.val := by scalar_tac
      simp [List.getElem?_eq_none hc', hv]
  · rw [hr, Alike]
    constructor
    · intro h k v hv
      have := (List.getElem?_eq_some_iff.mp hv).1
      exact h k (by simpa using this) v hv
    · intro h k _ v hv
      exact h k v hv

/-- A check of the last variable of a scope. -/
theorem last_spec (inner : Slice Variable) (g : Variable → Result Bool) {P : Variable → Prop}
    (hg : ∀ w, g w ⦃ b => b = true ↔ P w ⦄) :
    (do
      let b ← core.slice.Slice.is_empty inner
      if b = true then ok false
      else do
        let i1 ← Slice.len inner - 1#usize
        let v ← Slice.index_usize inner i1
        g v) ⦃ b => b = true ↔ ∃ w, inner.val.getLast? = some w ∧ P w ⦄ := by
  step as ⟨b, hb⟩
  split_ifs with h
  · have he : inner.val = [] := by simp_all
    simp [he]
  · have hl : inner.val.length ≠ 0 := by
      intro hl
      have : inner.val = [] := List.length_eq_zero_iff.mp hl
      simp_all
    step as ⟨k, hk⟩
    step as ⟨w, hw⟩
    refine spec_mono (hg w) fun c hc => ?_
    have hg' : inner.val.getLast? = some w := by
      have hk' : k.val = inner.val.length - 1 := by scalar_tac
      rw [List.getLast?_eq_getElem?, ← hk', hw]
      simp
    rw [hc, hg']
    simp

/-- A check of the variables of two scopes, and of the last of the second. -/
theorem body_check_spec (p : Program) (outer scope : Usize)
    {f : Slice Variable → Slice Variable → Result Bool} {g : Slice Variable → Result Bool}
    {P : Variable → Variable → Prop} {Q : Variable → Prop}
    (hf : ∀ a b, f a b ⦃ r => r = true ↔ Alike P a.val b.val ⦄)
    (hg : ∀ b, g b ⦃ r => r = true ↔ ∃ w, b.val.getLast? = some w ∧ Q w ⦄) :
    (if outer < alloc.vec.Vec.len p.variables then
      if scope < alloc.vec.Vec.len p.variables then do
        let a ← checking.scope_variables p outer
        let b ← checking.scope_variables p scope
        let r ← f a b
        if r = true then g b else ok false
      else ok false
    else ok false) ⦃ r => r = true ↔ outer.val < p.variables.val.length ∧
      scope.val < p.variables.val.length ∧ Alike P (variablesOf p outer) (variablesOf p scope) ∧
      ∃ w, (variablesOf p scope).getLast? = some w ∧ Q w ⦄ := by
  refine spec_mono (guard_spec fun h1 => guard_spec (Q :=
    Alike P (variablesOf p outer) (variablesOf p scope) ∧
      ∃ w, (variablesOf p scope).getLast? = some w ∧ Q w) fun h2 => ?_) fun r hr => ?_
  · have ha := List.getElem?_eq_getElem (show outer.val < p.variables.val.length by scalar_tac)
    have hb := List.getElem?_eq_getElem (show scope.val < p.variables.val.length by scalar_tac)
    unfold checking.scope_variables
    rw [index_eq ha, index_eq hb, variablesOf_some ha, variablesOf_some hb]
    simp only [bind_ok]
    have h3 := hf (alloc.vec.Vec.deref p.variables.val[outer.val])
      (alloc.vec.Vec.deref p.variables.val[scope.val])
    have h4 := hg (alloc.vec.Vec.deref p.variables.val[scope.val])
    rw [deref_val] at h3 h4
    rw [deref_val] at h3
    exact and_spec h3 fun _ => h4
  · rw [hr]
    simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val]

/-- The variables of a scope with one more than another. -/
theorem body_iff {p : Program} {outer scope : Usize} {P : Variable → Variable → Prop}
    {Q : Variable → Prop} (ho : outer.val < scope.val)
    (hl : (variablesOf p scope).length = (variablesOf p outer).length + 1) :
    (outer.val < p.variables.val.length ∧ scope.val < p.variables.val.length ∧
      Alike P (variablesOf p outer) (variablesOf p scope) ∧
      ∃ w, (variablesOf p scope).getLast? = some w ∧ Q w) ↔
    (∀ (k : Nat) v w, (variablesOf p outer)[k]? = some v →
      (variablesOf p scope)[k]? = some w → P v w) ∧
    ∃ w, (variablesOf p scope)[(variablesOf p outer).length]? = some w ∧ Q w := by
  have hs : scope.val < p.variables.val.length := by
    by_contra h
    rw [variablesOf_none (List.getElem?_eq_none (by omega))] at hl
    simp at hl
  have hw : (variablesOf p scope).getLast? =
      (variablesOf p scope)[(variablesOf p outer).length]? := by
    rw [List.getLast?_eq_getElem?, hl, Nat.add_sub_cancel]
  rw [hw]
  constructor
  · rintro ⟨-, -, h, hq⟩
    refine ⟨fun k v w hv hk => ?_, hq⟩
    obtain ⟨w', hw', hp⟩ := h k v hv
    rw [hk] at hw'
    exact Option.some.inj hw' ▸ hp
  · rintro ⟨h, hq⟩
    refine ⟨by omega, hs, fun k v hv => ?_, hq⟩
    have hk := (List.getElem?_eq_some_iff.mp hv).1
    have hg := List.getElem?_eq_getElem (show k < (variablesOf p scope).length by omega)
    exact ⟨_, hg, h k v _ hv hg⟩

theorem is_body_scope_spec (p : Program) (e outer scope : Usize) {s : Scope}
    (hs : p.scopes.val[outer.val]? = some s) : checking.is_body_scope p e outer scope
      ⦃ b => b = true ↔ ∃ d, definitionOf s = some d ∧
        p.scopes.val[scope.val]? = some (.Body e d) ⦄ := by
  refine spec_mono (at_spec p.scopes scope
    (P := fun t => ∃ d, definitionOf s = some d ∧ t = .Body e d) fun t _ => ?_) fun b hb => ?_
  · cases t with
    | Body other d =>
      refine spec_mono (guard_spec (Q := definitionOf s = some d) fun _ => ?_) fun b hb => ?_
      · rw [index_eq hs, bind_ok, definition_of_eq, bind_ok]
        exact is_position_spec _ d
      · rw [hb]
        constructor
        · rintro ⟨rfl, h⟩; exact ⟨d, h, rfl⟩
        · rintro ⟨d', h, ht⟩
          injection ht with h1 h2
          exact ⟨h1, h2 ▸ h⟩
    | _ => simp
  · rw [hb]
    constructor
    · rintro ⟨t, ht, d, hd, rfl⟩; exact ⟨d, hd, ht⟩
    · rintro ⟨d, hd, ht⟩; exact ⟨_, ht, d, hd, rfl⟩

theorem reads_variable_spec (node : Node) (k : Usize) :
    checking.reads_variable node k ⦃ b => b = true ↔ node.term = .Binder k ⦄ := by
  unfold checking.reads_variable
  cases node.term <;> simp

theorem scope_last_spec (p : Program) (scope : Usize) : checking.scope_last p scope
    ⦃ k => k.val = (variablesOf p scope).length - 1 ⦄ := by
  unfold checking.scope_last
  step with variable_count_spec as ⟨n, hn⟩
  split_ifs with h
  · have hz : (variablesOf p scope).length = 0 := by scalar_tac
    simp [hz]
  · step as ⟨k, hk⟩
    omega

theorem total_scoped_spec (p : Program) (total : Total) (outer : Usize) :
    checking.total_scoped p total outer ⦃ b => b = true ↔
      match total with
      | .Amount _ => True
      | .Loose family => family.val < p.families.val.length
      | .Owned family o => family.val < p.families.val.length ∧ HasScope p o outer ⦄ := by
  unfold checking.total_scoped
  cases total with
  | Amount kind => simp
  | Loose family => simp [UScalar.lt_equiv]
  | Owned family o =>
    refine spec_mono (guard_spec fun _ => has_scope_spec p o outer) fun b hb => ?_
    rw [hb]
    simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val]

theorem operator_scoped_spec (p : Program) (op : ListOperator) (scope outer : Usize)
    (hl : (variablesOf p scope).length = (variablesOf p outer).length + 1) :
    checking.operator_scoped p op outer scope ⦃ b => b = true ↔
      match op with
      | .Find y => HasScope p y scope ∧ ∃ node k, p.terms.val[y.val]? = some node ∧
          node.term = .Binder k ∧ k.val = (variablesOf p outer).length
      | .Sum (.Loose family) => family.val < p.families.val.length
      | .Sum (.Owned family o) => family.val < p.families.val.length ∧ HasScope p o outer
      | _ => True ⦄ := by
  unfold checking.operator_scoped
  cases op with
  | Find y =>
    refine and_spec (has_scope_spec p y scope) ?_
    rintro ⟨node, hn, -⟩
    rw [index_eq hn, bind_ok]
    step with scope_last_spec as ⟨n, hk⟩
    refine spec_mono (reads_variable_spec node n) fun b hb => ?_
    rw [hb, hn]
    have hk : n.val = (variablesOf p outer).length := by omega
    constructor
    · intro h; exact ⟨node, n, rfl, h, hk⟩
    · rintro ⟨node', k, hn', ht, hv⟩
      obtain rfl := Option.some.inj hn'
      rw [ht, (UScalar.eq_equiv k n).mpr (hv.trans hk.symm)]
  | Sum total =>
    refine spec_mono (total_scoped_spec p total outer) fun b hb => ?_
    rw [hb]
    cases total <;> exact Iff.rfl
  | _ => simp

/-- 6.1, for a list operator. -/
theorem each_scoped_spec (p : Program) (e outer : Usize) (each : Each) {s : Scope}
    (hs : p.scopes.val[outer.val]? = some s) : checking.each_scoped p e outer each
      ⦃ b => b = true ↔ HasScope p each.list outer ∧ EachScoped p e outer s each ⦄ := by
  unfold checking.each_scoped
  refine and_spec (has_scope_spec p each.list outer) fun _ => ?_
  refine spec_mono (and_spec (is_body_scope_spec p e outer each.scope hs) fun _ =>
    guard_spec fun _ => and_spec (has_scope_spec p each.body each.scope)
      (Q := (variablesOf p each.scope).length = (variablesOf p outer).length + 1 ∧
        match each.operator with
        | .Find y => HasScope p y each.scope ∧ ∃ node k, p.terms.val[y.val]? = some node ∧
            node.term = .Binder k ∧ k.val = (variablesOf p outer).length
        | .Sum (.Loose family) => family.val < p.families.val.length
        | .Sum (.Owned family o) => family.val < p.families.val.length ∧ HasScope p o outer
        | _ => True) fun _ => ?_) fun b hb => ?_
  · step with variable_count_spec as ⟨n, hn⟩
    step with variable_count_spec as ⟨m, hm⟩
    split_ifs with hc
    · step as ⟨k, hk⟩
      split_ifs with hk1
      · have hl : (variablesOf p each.scope).length = (variablesOf p outer).length + 1 := by
          scalar_tac
        refine spec_mono (operator_scoped_spec p each.operator each.scope outer hl) fun b hb => ?_
        rw [hb]
        simp only [hl, true_and]
      · have hl : ¬ (variablesOf p each.scope).length = (variablesOf p outer).length + 1 := by
          scalar_tac
        simp [hl]
    · have hl : ¬ (variablesOf p each.scope).length = (variablesOf p outer).length + 1 := by
        scalar_tac
      simp [hl]
  · rw [hb, EachScoped]
    simp only [UScalar.lt_equiv]
    exact Iff.rfl

@[step]
theorem read_scoped_spec {p : Program} (hs : Sized p) (scope l : Usize) :
    checking.read_scoped p scope l ⦃ b => b = true ↔ ∃ definition,
      scopeDefinition p scope = some definition ∧ l.val < (fields definition).length ⦄ := by
  unfold checking.read_scoped
  step as ⟨o, ho⟩
  cases h : definitionIn p scope with
  | none => rw [ho, h]; simp [definitionIn_none h]
  | some d =>
    obtain ⟨definition, hd, hsd⟩ := definitionIn_some h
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

theorem is_quantity_at_spec (p : Program) (e : Usize) :
    checking.is_quantity_at p e ⦃ b => b = true ↔ IsQuantity p e ⦄ := by
  refine spec_mono (at_spec p.terms e (P := fun node => ∃ q, node.term = .Quantity q)
    fun node _ => ?_) fun b hb => ?_
  · unfold checking.is_quantity
    cases node.term <;> simp
  · rw [hb]
    simp [IsQuantity]

theorem are_two_quantities_spec (p : Program) (es : Slice Usize) :
    checking.are_two_quantities p es
      ⦃ r => r = true ↔ ∃ a b, es.val = [a, b] ∧ IsQuantity p a ∧ IsQuantity p b ⦄ := by
  unfold checking.are_two_quantities
  simp only
  split_ifs with h
  · have hl : es.val.length = 2 := by scalar_tac
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hl
    step as ⟨x, hx⟩
    have hx : x = a := by simpa [hab] using hx
    step with is_quantity_at_spec p x as ⟨r, hr⟩
    rw [hx] at hr
    split_ifs with hc
    · step as ⟨y, hy⟩
      have hy : y = b := by simpa [hab] using hy
      refine spec_mono (is_quantity_at_spec p y) fun r' hr' => ?_
      rw [hr', hy, hab]
      simp [hr.mp hc]
    · have hn : ¬ IsQuantity p a := fun ha => hc (hr.mpr ha)
      simp [hab, hn]
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨a, b, hab, -⟩
    have : es.val.length = 2 := by rw [hab]; rfl
    scalar_tac

/-- The term of an argument is a literal. -/
theorem is_literal_term_spec {p : Program} {e : Usize} {node : Node}
    (he : p.terms.val[e.val]? = some node) :
    checking.is_literal_term p node ⦃ r => r = true ↔ LiteralTerm p e ⦄ := by
  unfold checking.is_literal_term LiteralTerm IsQuantity
  simp only [he, Option.some.injEq, exists_and_left, exists_eq_left']
  cases node.term with
  | Primitive op es =>
    cases op with
    | Range =>
      have h := are_two_quantities_spec p (alloc.vec.Vec.deref es)
      rw [deref_val] at h
      simpa [IsQuantity] using h
    | _ => simp
  | _ => simp

/-- The argument is literal only if its term is. -/
theorem is_literal_argument_spec (p : Program) (a : Argument) :
    checking.is_literal_argument p a
      ⦃ b => b = true ↔ (a.literal = true → LiteralTerm p a.term) ⦄ := by
  unfold checking.is_literal_argument
  cases a.literal with
  | false => simp
  | true =>
    simp only [ite_true, forall_const]
    refine spec_mono (at_spec p.terms a.term (P := fun _ => LiteralTerm p a.term)
      fun node hn => is_literal_term_spec hn) fun b hb => ?_
    rw [hb]
    refine ⟨fun ⟨_, _, h⟩ => h, fun h => ?_⟩
    have hn : ∃ node, p.terms.val[a.term.val]? = some node := by
      rcases h with ⟨node, _, hn, _⟩ | ⟨node, _, _, _, hn, _⟩ <;> exact ⟨node, hn⟩
    exact hn.imp fun node hn => ⟨hn, h⟩

theorem arguments_scoped_spec (p : Program) (xs : Slice Argument) (scope inner : Usize) :
    checking.arguments_scoped p xs scope inner ⦃ b => b = true ↔
      (∀ a ∈ xs.val, HasScope p a.term (if a.literal then inner else scope) ∧
        (a.literal = true → LiteralTerm p a.term)) ∧
      xs.val.Pairwise (fun a b => a.parameter.val < b.parameter.val) ⦄ := by
  unfold checking.arguments_scoped checking.arguments_scoped_loop
  refine spec_mono (all_loop_spec (Slice.len xs) (checking.argument_scoped p xs scope inner)
    (P := fun i => ∀ h : i < xs.val.length,
      HasScope p xs.val[i].term (if xs.val[i].literal then inner else scope) ∧
      (xs.val[i].literal = true → LiteralTerm p xs.val[i].term) ∧
      (i = 0 ∨ xs.val[i - 1].parameter.val < xs.val[i].parameter.val)) (fun i hi => ?_)
    (checking.arguments_scoped_loop.body p xs scope inner) fun _ _ => rfl) fun b hb => ?_
  · have hi' : i.val < xs.val.length := by scalar_tac
    unfold checking.argument_scoped
    step as ⟨a, ha⟩
    have hs : checking.argument_scope a scope inner =
        ok (if a.literal then inner else scope) := by
      unfold checking.argument_scope
      split_ifs <;> rfl
    rw [hs, bind_ok, ha]
    refine spec_mono (and_spec (has_scope_spec p _ _) fun _ =>
      and_spec (is_literal_argument_spec p _) fun _ => after_spec xs i hi' (·.parameter))
      fun b hb => ?_
    rw [hb]
    exact ⟨fun h _ => h, fun h => h hi'⟩
  · rw [hb, ← ascending_iff, ← forall_getElem xs.val fun a =>
      HasScope p a.term (if a.literal then inner else scope) ∧ (a.literal = true →
        LiteralTerm p a.term)]
    constructor
    · intro h
      exact ⟨fun i hi => ⟨(h i (by simpa using hi) hi).1, (h i (by simpa using hi) hi).2.1⟩,
        fun i hi => (h i (by simpa using hi) hi).2.2⟩
    · rintro ⟨h1, h2⟩ i - hi
      exact ⟨(h1 i hi).1, (h1 i hi).2, h2 i hi⟩

theorem arguments_exist_spec (callee : Definition) (xs : Slice Argument) :
    checking.arguments_exist callee xs ⦃ b => b = true ↔
      ∀ a ∈ xs.val, a.parameter.val < callee.parameters.val.length ⦄ := by
  unfold checking.arguments_exist checking.arguments_exist_loop
  exact each_spec xs (fun a => ok (decide (a.parameter < alloc.vec.Vec.len callee.parameters)))
    (fun a _ => by simp) (checking.parameters_exist callee xs) (fun _ => rfl)
    (checking.arguments_exist_loop.body callee xs) fun _ _ => rfl

@[step]
theorem is_apply_spec (node : Node) : checking.is_apply node
    ⦃ b => b = true ↔ ∃ application, node.term = .Apply application ⦄ := by
  unfold checking.is_apply
  cases node.term <;> simp

/-- 6.2: a binding of an implicit that is always an application is one. -/
@[step]
theorem is_applied_spec (p : Program) (e : Usize) (applied : Bool) :
    checking.is_applied p e applied
      ⦃ b => b = true ↔ (applied = true → IsApply p e) ⦄ := by
  unfold checking.is_applied
  split_ifs with h
  · refine spec_mono (at_spec p.terms e fun node _ => is_apply_spec node) fun b hb => ?_
    rw [hb, IsApply]
    simp [h]
  · simp [h]

@[step]
theorem may_bind_spec (p : Program) (implicit : Implicit) (e : Usize) :
    checking.may_bind p implicit e ⦃ b => b = true ↔
      implicit.fixed = false ∧ (implicit.applied = true → IsApply p e) ⦄ := by
  unfold checking.may_bind
  cases implicit.fixed with
  | true => simp
  | false => simpa using is_applied_spec p e implicit.applied

@[step]
theorem providers_scoped_spec (p : Program) (bs : Slice Provider) (scope : Usize) :
    checking.providers_scoped p bs scope ⦃ b => b = true ↔
      ProvidersScoped p scope bs.val ⦄ := by
  unfold checking.providers_scoped checking.providers_scoped_loop
  refine spec_mono (all_loop_spec (Slice.len bs) (checking.provider_scoped p bs scope)
    (P := fun i => ∀ h : i < bs.val.length, HasScope p bs.val[i].term scope ∧
      ∃ implicit, p.implicits.val[bs.val[i].implicit.val]? = some implicit ∧
        implicit.fixed = false ∧ (implicit.applied = true → IsApply p bs.val[i].term) ∧
        (i = 0 ∨ bs.val[i - 1].implicit.val < bs.val[i].implicit.val)) (fun i hi => ?_)
    (checking.providers_scoped_loop.body p bs scope) fun _ _ => rfl) fun b hb => ?_
  · have hi' : i.val < bs.val.length := by scalar_tac
    unfold checking.provider_scoped
    step as ⟨a, ha⟩
    rw [ha]
    refine spec_mono (and_spec (has_scope_spec p _ scope) fun _ =>
      at_spec p.implicits _ fun implicit _ =>
        and_spec (may_bind_spec p implicit _) fun _ =>
          after_spec bs i hi' (·.implicit)) fun b hb => ?_
    rw [hb]
    simp only [and_assoc]
    exact ⟨fun h _ => h, fun h => h hi'⟩
  · rw [hb, ProvidersScoped, ← ascending_iff, ← forall_getElem bs.val fun a =>
      HasScope p a.term scope ∧ ∃ implicit, p.implicits.val[a.implicit.val]? = some implicit ∧
        implicit.fixed = false ∧ (implicit.applied = true → IsApply p a.term)]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · obtain ⟨hs, implicit, hn, hf, ha, -⟩ := h i (by simpa using hi) hi
        exact ⟨hs, implicit, hn, hf, ha⟩
      · obtain ⟨-, -, -, -, -, ho⟩ := h i (by simpa using hi) hi
        exact ho
    · rintro ⟨h1, h2⟩ i - hi
      obtain ⟨hs, implicit, hn, hf, ha⟩ := h1 i hi
      exact ⟨hs, implicit, hn, hf, ha, h2 i hi⟩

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

theorem is_bodyless_spec (s : Scope) :
    checking.is_bodyless s ⦃ b => b = true ↔ ∀ t d, s ≠ .Body t d ⦄ := by
  unfold checking.is_bodyless
  cases s <;> simp

theorem application_scoped_spec (p : Program) (e : Usize) (s : Scope) (a : Application) :
    checking.application_scoped p e s a ⦃ b => b = true ↔ ApplicationScoped p e s a ⦄ := by
  unfold checking.application_scoped ApplicationScoped
  refine and_spec (is_bodyless_spec s) fun _ => ?_
  unfold checking.application_named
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
  replace h := h.2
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
    have h2 := arguments_scoped_spec p (alloc.vec.Vec.deref a.arguments) node.scope callee.scope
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
      exact ⟨h1, h5, fun x hx => ⟨(h2 x hx).1, (h2 x hx).2, h4 x hx⟩, h3⟩
    · rintro ⟨h1, h5, h2, h3⟩
      exact ⟨h1, ⟨fun x hx => ⟨(h2 x hx).1, (h2 x hx).2.1⟩, h3⟩, fun x hx => (h2 x hx).2.2, h5⟩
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

theorem owner_scoped_spec (p : Program) (owner : Option Usize) (scope : Usize) :
    checking.owner_scoped p owner scope
      ⦃ b => b = true ↔ ∀ o ∈ owner.toList, HasScope p o scope ⦄ := by
  unfold checking.owner_scoped
  cases owner with
  | none => simp
  | some o =>
    refine spec_mono (has_scope_spec p o scope) fun b hb => ?_
    simp [hb]

/-- The unit is one of a family of the program. -/
theorem is_unit_spec (p : Program) (family unit : Usize) :
    checking.is_unit p family unit ⦃ b => b = true ↔ unitOf p family unit ≠ none ⦄ := by
  refine spec_mono (at_spec p.families family
    (P := fun f => unit.val < f.units.val.length) fun f _ => by simp) fun b hb => ?_
  rw [hb]
  cases h : p.families.val[family.val]? with
  | none => simp [unitOf_none h]
  | some f => simp [unitOf_eq h]

theorem sizing_scoped_spec (p : Program) (sizing : Sizing) (count scope : Usize) :
    checking.sizing_scoped p sizing count scope ⦃ b => b = true ↔
      match sizing with
      | .Keep j => j.val < count.val
      | .Fresh family owner => family.val < p.families.val.length ∧
          ∀ o ∈ owner.toList, HasScope p o scope ⦄ := by
  unfold checking.sizing_scoped
  cases sizing with
  | Keep j => simp [UScalar.lt_equiv]
  | Fresh family owner =>
    refine spec_mono (guard_spec fun _ => owner_scoped_spec p owner scope) fun b hb => ?_
    rw [hb]
    simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val]

theorem forall_parts_sized {op : Operator} {es : alloc.vec.Vec Usize} {sizing : Sizing}
    {P : Usize → Prop} :
    (∀ a ∈ parts (.Sized op es sizing), P a) ↔ (∀ a ∈ es.val, P a) ∧
      match sizing with
      | .Keep _ => True
      | .Fresh _ owner => ∀ o ∈ owner.toList, P o := by
  cases sizing <;> simp [parts, or_imp, forall_and]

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
    | Given x =>
      simp only
      rw [index_eq hs, bind_ok]
      refine spec_mono (given_scoped_spec p e s x) fun b hb => ?_
      simp [hb, parts]
    | Binder k =>
      unfold checking.binder_scoped
      simp only
      step with variable_count_spec as ⟨n, hn⟩
      simp [parts, ← hn, UScalar.lt_equiv]
    | List es =>
      refine spec_mono (operands_scoped_spec p _ _) fun b hb => ?_
      rw [hb, deref_val]
      simp [parts]
    | Each each =>
      refine spec_mono (each_scoped_spec p e node.scope each hs) fun b hb => ?_
      rw [hb]
      simp [parts]
    | End last list =>
      refine spec_mono (has_scope_spec p list node.scope) fun b hb => ?_
      rw [hb]
      simp [parts]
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
    | Instant =>
      simp only
      rw [index_eq hs, bind_ok]
      cases s <;> simp [parts]
    | Own =>
      simp only
      rw [index_eq hs, bind_ok, definition_of_eq, bind_ok]
      simp [parts, Option.isSome_iff_ne_none]
    | Quantity q =>
      refine spec_mono (and_spec (is_unit_spec p q.family q.unit) fun _ =>
        owner_scoped_spec p q.owner node.scope) fun b hb => ?_
      rw [hb, and_comm]
      simp only [parts]
    | Magnitude m =>
      refine spec_mono (and_spec (is_unit_spec p m.family m.unit) fun _ =>
        has_scope_spec p m.measure node.scope) fun b hb => ?_
      rw [hb, and_comm]
      simp [parts]
    | Sized op es sizing =>
      have h1 := operands_scoped_spec p (alloc.vec.Vec.deref es) node.scope
      rw [deref_val] at h1
      refine spec_mono (and_spec h1 fun _ => sizing_scoped_spec p sizing _ node.scope)
        fun b hb => ?_
      rw [hb, forall_parts_sized]
      cases sizing with
      | Keep j => simp
      | Fresh family owner => simp only [and_assoc, and_comm (a := family.val < _)]
    | _ => simp [parts]
  · have hl : p.scopes.val.length ≤ node.scope.val := by scalar_tac
    simp [List.getElem?_eq_none hl]

/-! ## Ranks (6.2) -/

@[step]
theorem operands_ranked_spec (p : Program) (es : Slice Usize) (l : checking.Level) :
    checking.operands_ranked p es l
      ⦃ b => b = true ↔ ∀ e ∈ es.val, IsBelow p e (level l) ⦄ := by
  unfold checking.operands_ranked checking.operands_ranked_loop
  exact each_spec es _ (fun e _ => is_below_spec p e l)
    (checking.operand_ranked p es l) (fun _ => rfl)
    (checking.operands_ranked_loop.body p es l) fun _ _ => rfl

@[step]
theorem branches_ranked_spec (p : Program) (bs : Slice Branch) (l : checking.Level) :
    checking.branches_ranked p bs l ⦃ b => b = true ↔ ∀ a ∈ bs.val,
      IsBelow p a.condition (level l) ∧ IsBelow p a.body (level l) ⦄ := by
  unfold checking.branches_ranked checking.branches_ranked_loop
  exact each_spec bs _
    (fun a _ => and_spec (is_below_spec p a.condition l) fun _ => is_below_spec p a.body l)
    (checking.branch_ranked p bs l) (fun _ => rfl)
    (checking.branches_ranked_loop.body p bs l) fun _ _ => rfl

@[step]
theorem predicates_ranked_spec (p : Program) (cs : Slice Predicate) (l : checking.Level) :
    checking.predicates_ranked p cs l
      ⦃ b => b = true ↔ ∀ c ∈ cs.val, IsBelow p c.condition (level l) ⦄ := by
  unfold checking.predicates_ranked checking.predicates_ranked_loop
  exact each_spec cs _ (fun c _ => is_below_spec p c.condition l)
    (checking.predicate_ranked p cs l) (fun _ => rfl)
    (checking.predicates_ranked_loop.body p cs l) fun _ _ => rfl

theorem parameter_ranked_spec (p : Program) (x : Parameter) (l : checking.Level) :
    checking.parameter_ranked p x l ⦃ b => b = true ↔ x.rank.val ≤ l.rank.val ∧
      HasRankBelow p x.given x.rank ∧
      (∀ t, x.default = some t → HasRankBelow p t x.rank) ∧
      ∀ c ∈ x.predicates.val, IsBelow p c.condition (level l) ⦄ := by
  unfold checking.parameter_ranked
  have h := predicates_ranked_spec p (alloc.vec.Vec.deref x.predicates) l
  rw [deref_val] at h
  have hd : checking.default_ranked p x.default x.rank
      ⦃ b => b = true ↔ ∀ t, x.default = some t → HasRankBelow p t x.rank ⦄ := by
    unfold checking.default_ranked
    cases x.default with
    | none => simp
    | some t =>
      refine spec_mono (has_rank_below_spec p t x.rank) fun b hb => ?_
      simp [hb]
  refine spec_mono (guard_spec fun _ => and_spec (has_rank_below_spec p x.given x.rank) fun _ =>
    and_spec hd fun _ => h) fun b hb => ?_
  rw [hb, UScalar.le_equiv]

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
      | .Predicate _ _ => ok false
      | .Body _ _ => ok false) ⦃ b => b = true ↔ ∃ s a, p.scopes.val[scope.val]? = some s ∧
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
  cases h : definitionIn p scope with
  | none => rw [hx, h]; simp [definitionIn_none h]
  | some d =>
    obtain ⟨definition, hd, hsd⟩ := definitionIn_some h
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

theorem field_term_ranked_spec (p : Program) (e rank : Usize) (row : Bool) :
    checking.field_term_ranked p e rank row ⦃ b => b = true ↔ ∃ node,
      p.terms.val[e.val]? = some node ∧
      (node.rank.val < rank.val ∨ (row = true ∧ node.rank = rank)) ⦄ := by
  unfold checking.field_term_ranked
  have h : checking.has_rank p e rank ⦃ b => b = true ↔ ∃ node,
      p.terms.val[e.val]? = some node ∧ node.rank = rank ⦄ :=
    at_spec p.terms e fun _ _ => by simp
  step with has_rank_below_spec as ⟨b, hb⟩
  split_ifs with h1 h2
  · obtain ⟨node, hn, hr⟩ := hb.mp h1
    simp [hn, hr]
  · refine spec_mono h fun c hc => ?_
    rw [hc]
    constructor
    · rintro ⟨node, hn, hr⟩; exact ⟨node, hn, .inr ⟨h2, hr⟩⟩
    · rintro ⟨node, hn, hr | hr⟩
      · exact absurd (hb.mpr ⟨node, hn, hr⟩) h1
      · exact ⟨node, hn, hr.2⟩
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨node, hn, hr | hr⟩
    · exact h1 (hb.mpr ⟨node, hn, hr⟩)
    · exact h2 hr.1

theorem fields_ranked_spec {p : Program} (hp : Sized p) (ds : Slice Usize) (label rank : Usize)
    (row : Bool) {R : Prop} (hrow : row = true ↔ R) :
    checking.fields_ranked p ds label rank row
      ⦃ b => b = true ↔ ∀ d ∈ ds.val, ∃ definition f,
        p.definitions.val[d.val]? = some definition ∧ fieldOf definition label = some f ∧
        HasFieldRank p f.2.2 rank R ⦄ := by
  unfold checking.fields_ranked checking.fields_ranked_loop
  simp only [← exists_and_assoc, HasFieldRank, ← hrow]
  refine each_spec ds _ (fun d _ => at_spec p.definitions d fun definition hd =>
      label_check_spec (Sized.fields hp hd) label fun l g hg => ?_)
    (checking.field_ranked p ds label rank row) (fun _ => rfl)
    (checking.fields_ranked_loop.body p ds label rank row) fun _ _ => rfl
  step with field_term_spec hg as ⟨t, ht⟩
  rw [← ht]
  exact field_term_ranked_spec p t rank row

theorem is_provider_spec (s : Scope) :
    checking.is_provider s ⦃ b => b = true ↔ ∃ d, s = .Provider d ⦄ := by
  unfold checking.is_provider
  cases s <;> simp

/-- The scope of a node is that of the provider terms of a definition. -/
theorem scope_at_provider_spec (p : Program) (node : Node) : checking.scope_at p node.scope
    ⦃ s => (∃ d, s = .Provider d) ↔ InProvider p node ⦄ := by
  refine spec_mono (scope_at_spec p node.scope) fun s hs => ?_
  rcases hs with ⟨x, hx, rfl⟩ | ⟨hx, rfl⟩ <;> simp [InProvider, hx]

theorem reads_applied_spec (p : Program) (node : Node) : checking.reads_applied p node
    ⦃ b => b = true ↔ ∃ g i, node.term = .Implicit g ∧ p.implicits.val[g.val]? = some i ∧
      i.applied = true ⦄ := by
  unfold checking.reads_applied
  cases node.term with
  | Implicit g =>
    refine spec_mono (at_spec p.implicits g (P := fun i => i.applied = true)
      fun i _ => by simp) fun b hb => ?_
    rw [hb]
    simp
  | _ => simp

theorem project_ranked_spec {p : Program} (hp : Sized p) (a : Usize) (ds : Slice Usize)
    (label : Usize) (node : Node) :
    checking.project_ranked p a ds label node ⦃ b => b = true ↔ IsBelow p a (levelOf node) ∧
      ∃ operand, p.terms.val[a.val]? = some operand ∧ ∀ d ∈ ds.val, ∃ definition f,
        p.definitions.val[d.val]? = some definition ∧ fieldOf definition label = some f ∧
        HasFieldRank p f.2.2 node.rank (¬ Rowless operand.ty ∨ Passed p node operand) ⦄ := by
  have h : checking.is_row_term p a ⦃ b => b = true ↔ ∃ n,
      p.terms.val[a.val]? = some n ∧ ¬ Rowless n.ty ⦄ :=
    at_spec p.terms a fun n _ => is_row_spec n.ty
  unfold checking.project_ranked
  step with h as ⟨row, hr⟩
  have hl := is_below_spec p a (nodeLevel node)
  rw [level_nodeLevel] at hl
  have hf (recursive : Bool) (hc : ∀ operand, p.terms.val[a.val]? = some operand →
      (recursive = true ↔ ¬ Rowless operand.ty ∨ Passed p node operand)) :
      (do
        let b ← checking.is_below p a (nodeLevel node)
        if b = true then checking.fields_ranked p ds label node.rank recursive else ok false)
      ⦃ b => b = true ↔ IsBelow p a (levelOf node) ∧
        ∃ operand, p.terms.val[a.val]? = some operand ∧ ∀ d ∈ ds.val, ∃ definition f,
          p.definitions.val[d.val]? = some definition ∧ fieldOf definition label = some f ∧
          HasFieldRank p f.2.2 node.rank (¬ Rowless operand.ty ∨ Passed p node operand) ⦄ := by
    refine and_spec hl ?_
    rintro ⟨operand, ho, -⟩
    rw [ho]
    simp only [Option.some.injEq, exists_eq_left']
    exact fields_ranked_spec hp ds label node.rank recursive (hc operand ho)
  split_ifs with hb
  · simp only [bind_ok, level_of_eq]
    refine hf true fun operand ho => ?_
    obtain ⟨n, hn, hw⟩ := hr.mp hb
    obtain rfl := Option.some.inj (hn.symm.trans ho)
    simp [hw]
  · step with scope_at_provider_spec as ⟨s, hs⟩
    have hp' : checking.is_passed p a s ⦃ b => ∀ operand, p.terms.val[a.val]? = some operand →
        (b = true ↔ Passed p node operand) ⦄ := by
      refine spec_mono (and_spec (is_provider_spec s) fun _ =>
        at_spec p.terms a fun n _ => reads_applied_spec p n) fun b hb operand ho => ?_
      rw [hb, hs, ho, Passed]
      simp
    step with hp' as ⟨recursive, hc⟩
    simp only [bind_ok, level_of_eq]
    refine hf recursive fun operand ho => ?_
    have hw : ¬ ¬ Rowless operand.ty := fun hw => hb (hr.mpr ⟨operand, ho, hw⟩)
    rw [hc operand ho]
    simp [hw]

theorem has_rank_at_most_spec (p : Program) (e rank : Usize) :
    checking.has_rank_at_most p e rank ⦃ b => b = true ↔ ∃ n,
      p.terms.val[e.val]? = some n ∧ n.rank.val ≤ rank.val ⦄ :=
  at_spec p.terms e fun _ _ => by simp

/-- 6.2: the rank of an argument. -/
theorem argument_below_spec (p : Program) {node : Node} (parameter : Parameter) (a : Argument)
    {s : Scope} (hs : (∃ d, s = .Provider d) ↔ InProvider p node) :
    checking.argument_below p parameter a s
      ⦃ b => b = true ↔ ArgumentRanked p node parameter a ⦄ := by
  have h : checking.argument_passed p parameter a s ⦃ b => b = true ↔ InProvider p node ∧
      a.literal = false ∧
      ∃ n, p.terms.val[a.term.val]? = some n ∧ n.rank.val ≤ parameter.rank.val ⦄ := by
    unfold checking.argument_passed
    rw [← hs]
    refine and_spec (is_provider_spec s) fun _ => ?_
    cases a.literal with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false, true_and]
      exact has_rank_at_most_spec p a.term parameter.rank
  exact or_spec (has_rank_below_spec p a.term parameter.rank) fun _ => h

theorem arguments_ranked_spec (p : Program) {node : Node} (callee : Definition)
    (xs : Slice Argument) {s : Scope} (hs : (∃ d, s = .Provider d) ↔ InProvider p node) :
    checking.arguments_ranked p callee xs s ⦃ b => b = true ↔ ∀ a ∈ xs.val, ∃ parameter,
      callee.parameters.val[a.parameter.val]? = some parameter ∧
      ArgumentRanked p node parameter a ⦄ := by
  unfold checking.arguments_ranked checking.arguments_ranked_loop
  exact each_spec xs _ (fun a _ => at_spec callee.parameters a.parameter fun parameter _ =>
      argument_below_spec p parameter a hs)
    (checking.argument_ranked p callee xs s) (fun _ => rfl)
    (checking.arguments_ranked_loop.body p callee xs s) fun _ _ => rfl

@[step]
theorem providers_ranked_spec (p : Program) (bs : Slice Provider) :
    checking.providers_ranked p bs ⦃ b => b = true ↔ ProvidersRanked p bs.val ⦄ := by
  unfold checking.providers_ranked checking.providers_ranked_loop
  exact each_spec bs _ (fun b _ => at_spec p.implicits b.implicit fun i _ =>
      has_rank_below_spec p b.term i.rank)
    (checking.provider_ranked p bs) (fun _ => rfl)
    (checking.providers_ranked_loop.body p bs) fun _ _ => rfl

theorem apply_ranked_spec (p : Program) {node : Node} (a : Application) {s : Scope}
    (hs : (∃ d, s = .Provider d) ↔ InProvider p node) :
    checking.apply_ranked p a s ⦃ b => b = true ↔ ProvidersRanked p a.providers.val ∧
      ∃ callee, p.definitions.val[a.definition.val]? = some callee ∧
        ∀ x ∈ a.arguments.val, ∃ parameter,
          callee.parameters.val[x.parameter.val]? = some parameter ∧
          ArgumentRanked p node parameter x ⦄ := by
  unfold checking.apply_ranked
  refine spec_mono (at_spec p.definitions a.definition fun callee _ =>
    and_spec (arguments_ranked_spec p callee _ hs) fun _ => providers_ranked_spec p _) fun b hb => ?_
  rw [hb, deref_val, deref_val]
  constructor
  · rintro ⟨c, h1, h2, h3⟩; exact ⟨h3, c, h1, h2⟩
  · rintro ⟨h3, c, h1, h2⟩; exact ⟨c, h1, h2, h3⟩

theorem variables_ranked_spec (outer inner : Slice Variable) :
    checking.variables_ranked outer inner ⦃ b => b = true ↔
      Alike (fun v w => (variableLevel v).AtMost (variableLevel w)) outer.val inner.val ⦄ := by
  unfold checking.variables_ranked checking.variables_ranked_loop
  exact alike_spec outer inner
    (fun v w => checking.level_at_most (ownLevel v) (ownLevel w))
    (fun v w => level_at_most_spec (ownLevel v) (ownLevel w))
    (checking.variable_ranked outer inner)
    (fun _ => by simp only [checking.variable_ranked, variable_level_eq, bind_ok])
    (checking.variables_ranked_loop.body outer inner) fun _ _ => rfl

theorem last_ranked_spec (p : Program) (list : Usize) (inner : Slice Variable) :
    checking.last_ranked p list inner ⦃ b => b = true ↔ ∃ w, inner.val.getLast? = some w ∧
      ∃ node, p.terms.val[list.val]? = some node ∧
        (levelOf node).AtMost (variableLevel w) ⦄ := by
  unfold checking.last_ranked
  simp only [variable_level_eq, bind_ok]
  exact last_spec inner (fun w => checking.is_at_most p list (ownLevel w)) fun w =>
    is_at_most_level_spec p list (ownLevel w)

theorem body_ranked_spec (p : Program) (list outer scope : Usize) :
    checking.body_ranked p list outer scope ⦃ b => b = true ↔
      outer.val < p.variables.val.length ∧ scope.val < p.variables.val.length ∧
      Alike (fun v w => (variableLevel v).AtMost (variableLevel w)) (variablesOf p outer)
        (variablesOf p scope) ∧
      ∃ w, (variablesOf p scope).getLast? = some w ∧
        ∃ node, p.terms.val[list.val]? = some node ∧
          (levelOf node).AtMost (variableLevel w) ⦄ :=
  body_check_spec p outer scope variables_ranked_spec (last_ranked_spec p list)

theorem operator_ranked_spec (p : Program) (op : ListOperator) (l : checking.Level) :
    checking.operator_ranked p op l ⦃ b => b = true ↔
      match op with
      | .Find y => IsBelow p y (level l)
      | .Sum (.Owned _ o) => IsBelow p o (level l)
      | _ => True ⦄ := by
  unfold checking.operator_ranked
  cases op with
  | Find y => exact is_below_spec p y l
  | Sum total =>
    unfold checking.total_ranked
    cases total with
    | Owned family o => exact is_below_spec p o l
    | _ => simp
  | _ => simp

theorem owner_ranked_spec (p : Program) (owner : Option Usize) (l : checking.Level) :
    checking.owner_ranked p owner l
      ⦃ b => b = true ↔ ∀ o, owner = some o → IsBelow p o (level l) ⦄ := by
  unfold checking.owner_ranked
  cases owner with
  | none => simp
  | some o =>
    refine spec_mono (is_below_spec p o l) fun b hb => ?_
    simp [hb]

theorem forall_toList {α : Type} {o : Option α} {P : α → Prop} :
    (∀ a ∈ o.toList, P a) ↔ ∀ a, o = some a → P a := by
  cases o <;> simp

theorem sizing_ranked_spec (p : Program) (sizing : Sizing) (l : checking.Level) :
    checking.sizing_ranked p sizing l ⦃ b => b = true ↔
      match sizing with
      | .Keep _ => True
      | .Fresh _ owner => ∀ o ∈ owner.toList, IsBelow p o (level l) ⦄ := by
  unfold checking.sizing_ranked
  cases sizing with
  | Keep j => simp
  | Fresh family owner =>
    simp only [forall_toList]
    exact owner_ranked_spec p owner l

/-- 6.2: a dynamic unit has a lower rank. -/
theorem unit_ranked_at_spec (p : Program) (family u rank : Usize) :
    checking.unit_ranked_at p family u rank
      ⦃ b => b = true ↔ UnitRanked p family u rank ⦄ := by
  unfold checking.unit_ranked_at UnitRanked
  step with is_unit_spec as ⟨b, hb⟩
  cases hf : p.families.val[family.val]? with
  | none =>
    have : ¬ b = true := by simp [hb, unitOf_none hf]
    simp [this, unitOf_none hf]
  | some f =>
    simp only [unitOf_eq hf] at hb ⊢
    split_ifs with h
    · obtain ⟨unit, hu⟩ := Option.ne_none_iff_exists'.mp (hb.mp h)
      rw [index_usize_eq hf, bind_ok, index_usize_eq hu, bind_ok, hu]
      unfold checking.unit_ranked
      cases hs : unit.scale <;> simp [hs, UScalar.lt_equiv]
    · have hn : f.units.val[u.val]? = none := by
        by_contra hn
        exact h (hb.mpr hn)
      simp [hn]

theorem base_ranked_spec (p : Program) (T : Ty) (rank : Usize) :
    checking.base_ranked p T rank ⦃ b => b = true ↔ ∀ m, measureOf T = some m →
      IsBy m.owned → ∀ u ∈ m.units.val, UnitRanked p m.family u rank ⦄ := by
  unfold checking.base_ranked
  step as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp
  | some m =>
    simp only [Option.some.injEq, forall_eq']
    step with is_by_spec as ⟨c, hc⟩
    rw [← hc]
    cases c with
    | false => simp
    | true =>
      simp only [ite_true, forall_const]
      unfold checking.type_units_ranked checking.type_units_ranked_loop
      exact each_vec_spec m.units (fun u => checking.unit_ranked_at p m.family u rank)
        (fun u _ => unit_ranked_at_spec p m.family u rank) (checking.type_unit_ranked p m rank)
        (fun _ => rfl) (checking.type_units_ranked_loop.body p m rank) fun _ _ => rfl

theorem Scoped.each {p : Program} {e : Usize} {node : Node} {each : Each}
    (h : Scoped p e node) (ht : node.term = .Each each) :
    node.scope.val < each.scope.val ∧
      (variablesOf p each.scope).length = (variablesOf p node.scope).length + 1 := by
  obtain ⟨s, -, -, h⟩ := h
  rw [ht] at h
  exact ⟨h.2.1, h.2.2.2.1⟩

/-- 6.2, for a list operator. -/
theorem each_ranked_spec {p : Program} {e : Usize} {node : Node} {each : Each}
    (ht : node.term = .Each each) : checking.each_ranked p node each
      ⦃ b => Scoped p e node →
        (b = true ↔ IsBelow p each.list (levelOf node) ∧ EachRanked p node each) ⦄ := by
  unfold checking.each_ranked
  rw [level_of_eq, bind_ok]
  refine spec_mono (and_spec (is_below_spec p each.list (nodeLevel node)) fun _ =>
    and_spec (is_below_spec p each.body (nodeLevel node)) fun _ =>
    and_spec (operator_ranked_spec p each.operator (nodeLevel node)) fun _ =>
    body_ranked_spec p each.list node.scope each.scope) fun b hb hs => ?_
  obtain ⟨ho, hl⟩ := Scoped.each hs ht
  rw [hb, body_iff ho hl, level_nodeLevel, EachRanked]
  constructor
  · rintro ⟨h1, h2, h3, h4, w, hw, list, hn, h5⟩
    exact ⟨h1, h2, h4, ⟨list, w, hn, hw, h5⟩, h3⟩
  · rintro ⟨h1, h2, h4, ⟨list, w, hn, hw, h5⟩, h3⟩
    exact ⟨h1, h2, h3, h4, w, hw, list, hn, h5⟩

/-- 6.2, for one term whose names are in scope. -/
@[step]
theorem is_ranked_spec {p : Program} (hp : Sized p) {e : Usize} {node : Node}
    (he : p.terms.val[e.val]? = some node) :
    checking.is_ranked p e ⦃ b => Scoped p e node → (b = true ↔ Ranked p node) ⦄ := by
  unfold checking.is_ranked Ranked
  rw [index_eq he, bind_ok, level_of_eq, bind_ok]
  simp only
  cases ht : node.term with
  | Parameter x =>
    have h := own_check_spec p node.scope x fun a => parameter_ranked_spec p a (nodeLevel node)
    refine spec_mono h fun b hb _ => ?_
    rw [hb, level_nodeLevel]
    simp [parts, nodeLevel]
  | Given x =>
    have h := own_check_spec p node.scope x fun a =>
      and_spec (owner_ranked_spec p a.owner (nodeLevel node)) fun _ =>
        base_ranked_spec p a.declared node.rank
    refine spec_mono h fun b hb _ => ?_
    rw [hb, level_nodeLevel]
    simp [parts]
  | Quantity q =>
    refine spec_mono (and_spec (owner_ranked_spec p q.owner (nodeLevel node)) fun _ =>
      unit_ranked_at_spec p q.family q.unit node.rank) fun b hb _ => ?_
    rw [hb, level_nodeLevel]
    simp only [parts, forall_toList]
  | Magnitude m =>
    refine spec_mono (and_spec (is_below_spec p m.measure (nodeLevel node)) fun _ =>
      unit_ranked_at_spec p m.family m.unit node.rank) fun b hb _ => ?_
    rw [hb, level_nodeLevel]
    simp [parts]
  | Sized op es sizing =>
    have h1 := operands_ranked_spec p (alloc.vec.Vec.deref es) (nodeLevel node)
    rw [deref_val] at h1
    refine spec_mono (and_spec h1 fun _ => sizing_ranked_spec p sizing _) fun b hb _ => ?_
    rw [hb, forall_parts_sized, level_nodeLevel, and_true]
  | Read l =>
    unfold checking.read_ranked
    refine spec_mono (read_check_spec hp node.scope l
      (P := fun f => IsBelow p f.2.2 (levelOf node)) fun d g hg => ?_) fun b hb _ => ?_
    · step with field_term_spec hg as ⟨t, ht⟩
      rw [← ht]
      exact is_below_spec p t (nodeLevel node)
    · rw [hb]
      simp [parts]
  | Binder k =>
    unfold checking.binder_ranked
    simp only [variable_level_eq, bind_ok]
    refine spec_mono (variable_check_spec p node.scope k
      (f := fun v => checking.level_at_most (ownLevel v) (nodeLevel node))
      fun v => level_at_most_spec (ownLevel v) (nodeLevel node)) fun b hb _ => ?_
    rw [hb]
    simp [parts, level_nodeLevel, level_ownLevel]
  | Implicit g =>
    refine spec_mono (at_spec p.implicits g (P := fun i => i.rank.val < node.rank.val)
      fun i _ => by simp) fun b hb _ => ?_
    rw [hb]
    simp [parts]
  | Project a label ds =>
    refine spec_mono (project_ranked_spec hp a _ label node) fun b hb _ => ?_
    rw [hb, deref_val]
    simp [parts]
  | Apply a =>
    simp only
    step with scope_at_provider_spec as ⟨s, hs⟩
    refine spec_mono (apply_ranked_spec p a hs) fun b hb _ => ?_
    rw [hb]
    simp [parts]
  | Primitive op es =>
    refine spec_mono (operands_ranked_spec p _ _) fun b hb _ => ?_
    rw [hb, deref_val]
    simp [parts, level_nodeLevel]
  | Junction β es =>
    refine spec_mono (operands_ranked_spec p _ _) fun b hb _ => ?_
    rw [hb, deref_val]
    simp [parts, level_nodeLevel]
  | Choose d bs =>
    refine spec_mono (and_spec (is_below_spec p d (nodeLevel node)) fun _ =>
      branches_ranked_spec p _ _) fun b hb _ => ?_
    rw [hb, deref_val, forall_parts_choose]
    simp [level_nodeLevel]
  | Probe a =>
    refine spec_mono (is_below_spec p a (nodeLevel node)) fun b hb _ => ?_
    rw [hb]
    simp [parts, level_nodeLevel]
  | List es =>
    refine spec_mono (operands_ranked_spec p _ _) fun b hb _ => ?_
    rw [hb, deref_val]
    simp [parts, level_nodeLevel]
  | Each each =>
    refine spec_mono (each_ranked_spec (e := e) ht) fun b hb hs => ?_
    rw [hb hs]
    simp [parts]
  | End last list =>
    refine spec_mono (is_below_spec p list (nodeLevel node)) fun b hb _ => ?_
    rw [hb]
    simp [parts, level_nodeLevel]
  | _ => simp [parts]

/-! ## Types (6.3) -/

theorem operand_is_instance_spec (p : Program) (a : Usize) (ds : alloc.vec.Vec Usize) :
    checking.operand_is_instance p a (alloc.vec.Vec.deref ds) ⦃ b => b = true ↔ ∃ operand,
      p.terms.val[a.val]? = some operand ∧ operand.ty.list = none ∧
      BaseFits operand.ty.base (.Instance ds) ⦄ :=
  at_spec p.terms a fun n _ => is_instance_of_spec n.ty ds

/-- 6.3: a term that is a veto, which has no value. -/
theorem is_veto_at_spec (p : Program) (e : Usize) : checking.is_veto_at p e
    ⦃ b => b = true ↔ ∃ n k m, p.terms.val[e.val]? = some n ∧ n.term = .Veto k m ⦄ := by
  refine spec_mono (at_spec p.terms e (P := fun n => ∃ k m, n.term = .Veto k m)
    fun n _ => ?_) fun b hb => ?_
  · unfold checking.is_veto_term
    cases n.term <;> simp
  · rw [hb]
    simp

/-- 6.3: what an argument is, for the type of its parameter. -/
def ArgumentFits (p : Program) (a : Argument) (T : Ty) : Prop :=
  Rowless T ∧ ((HasType p a.term T ∧ (a.literal = true ∨ Free T)) ∨
    ∃ n k m, p.terms.val[a.term.val]? = some n ∧ n.term = .Veto k m)

theorem argument_fits_spec (p : Program) (a : Argument) (T : Ty) :
    checking.argument_fits p a T ⦃ b => b = true ↔ ArgumentFits p a T ⦄ := by
  unfold checking.argument_fits ArgumentFits
  step as ⟨b, hb⟩
  by_cases h : b = true
  · simp only [h, ite_true, spec_ok, Bool.false_eq_true, false_iff]
    exact fun hr => hb.mp h hr.1
  · have hr : Rowless T := by
      by_contra hr
      exact h (hb.mpr hr)
    simp only [h, hr, true_and, Bool.false_eq_true, ite_false]
    have hv := is_veto_at_spec p a.term
    step as ⟨c, hc⟩
    by_cases h1 : c = true
    · simp only [h1, hc.mp h1, true_and, ite_true]
      cases a.literal with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false, false_or]
        exact or_spec (is_free_spec T) fun _ => hv
    · have hf : ¬ HasType p a.term T := fun hf => h1 (hc.mpr hf)
      simp only [h1, hf, false_and, false_or, Bool.false_eq_true, ite_false]
      exact hv

theorem arguments_typed_spec (p : Program) (callee : Definition) (xs : Slice Argument) :
    checking.arguments_typed p callee xs ⦃ b => b = true ↔ ∀ a ∈ xs.val, ∃ parameter,
      callee.parameters.val[a.parameter.val]? = some parameter ∧
      ArgumentFits p a parameter.declared ⦄ := by
  unfold checking.arguments_typed checking.arguments_typed_loop
  exact each_spec xs _ (fun a _ => at_spec callee.parameters a.parameter fun parameter _ =>
      argument_fits_spec p a parameter.declared)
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
      (T.list = none ∧ ∃ ds, T.base = .Instance ds ∧ a.definition ∈ ds.val) ∧
      ProvidersTyped p a.providers.val ∧
      ∃ callee, p.definitions.val[a.definition.val]? = some callee ∧
        Provided callee a.arguments.val ∧
        ∀ x ∈ a.arguments.val, ∃ parameter,
          callee.parameters.val[x.parameter.val]? = some parameter ∧
          ArgumentFits p x parameter.declared ⦄ := by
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

/-- The operator table (8.2). -/
theorem table_typed_spec (p : Program) (op : Operator) (es : Slice Usize) (T : Ty) :
    checking.table_typed p op es T ⦃ b => b = true ↔ ∃ ks k,
      List.Forall₂ (HasKind p) es.val ks ∧ Row op ks k ∧ kindOfType T = some k ⦄ := by
  unfold checking.table_typed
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

theorem fits_in_spec (n : Usize) (T : Ty) : checking.fits_in n T.list
    ⦃ b => b = true ↔ T.list ≠ none ∧ n.val ≤ lengthOf T ⦄ := by
  unfold checking.fits_in lengthOf
  cases T.list <;> simp

theorem lengthOf_le (T : Ty) : lengthOf T ≤ Usize.max := by
  unfold lengthOf
  split <;> scalar_tac

theorem sum_fits_spec (a b : Usize) (T : Ty) : checking.sum_fits a b T.list
    ⦃ r => r = true ↔ T.list ≠ none ∧ a.val + b.val ≤ lengthOf T ⦄ := by
  unfold checking.sum_fits
  have h := Usize.checked_add_bv_spec a b
  simp only [lift, bind_ok]
  cases hc : Usize.checked_add a b with
  | none =>
    rw [hc] at h
    have := lengthOf_le T
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨-, hle⟩
    scalar_tac
  | some n =>
    rw [hc] at h
    refine spec_mono (fits_in_spec n T) fun r hr => ?_
    rw [hr, h.2.1]

/-- 6.3: `++`. -/
theorem append_typed_spec (p : Program) (es : Slice Usize) (T : Ty) :
    checking.append_typed p es T ⦃ b => b = true ↔ PrimitiveTyped p .Append es.val T ⦄ := by
  unfold checking.append_typed PrimitiveTyped
  simp only
  split_ifs with h
  · have hl : es.val.length = 2 := by scalar_tac
    obtain ⟨a, b, ha⟩ := List.length_eq_two.mp hl
    step as ⟨x, hx⟩
    obtain rfl : x = a := by simpa [ha] using hx
    rw [ha]
    split_ifs with h1
    · have hn := List.getElem?_eq_getElem (show x.val < p.terms.val.length by scalar_tac)
      step as ⟨y, hy⟩
      obtain rfl : y = b := by simpa [ha] using hy
      split_ifs with h2
      · have hm := List.getElem?_eq_getElem (show y.val < p.terms.val.length from
          (UScalar.lt_equiv y (alloc.vec.Vec.len p.terms)).mp h2)
        generalize p.terms.val[x.val] = n at hn
        generalize p.terms.val[y.val] = m at hm
        simp only [index_usize_eq hn, index_usize_eq hm, bind_ok]
        refine spec_mono (and_spec (elements_fit_spec n.ty T) fun _ =>
          and_spec (Q := T.list ≠ none ∧ lengthOf n.ty + lengthOf m.ty ≤ lengthOf T)
            (elements_fit_spec m.ty T) fun _ => ?_) fun r hr => ?_
        · step with length_spec as ⟨i, hi⟩
          step with length_spec as ⟨j, hj⟩
          rw [← hi, ← hj]
          exact sum_fits_spec i j T
        · rw [hr]
          constructor
          · rintro ⟨⟨h3, h4, h5⟩, ⟨h6, -, h7⟩, -, h8⟩
            exact ⟨x, y, n, m, rfl, hn, hm, h4, h3, h6, h5, h7, h8⟩
          · rintro ⟨a, b, n', m', he, hn', hm', h4, h3, h6, h5, h7, h8⟩
            simp only [List.cons.injEq, and_true] at he
            obtain ⟨rfl, rfl⟩ := he
            rw [hn] at hn'
            rw [hm] at hm'
            obtain rfl := Option.some.inj hn'
            obtain rfl := Option.some.inj hm'
            exact ⟨⟨h3, h4, h5⟩, ⟨h6, h4, h7⟩, h4, h8⟩
      · simp only [spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨a, b, n, m, he, -, hm, -⟩
        simp only [List.cons.injEq, and_true] at he
        obtain ⟨rfl, rfl⟩ := he
        exact h2 ((UScalar.lt_equiv y (alloc.vec.Vec.len p.terms)).mpr
          (List.getElem?_eq_some_iff.mp hm).1)
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨a', b', n, m, he, hn, -⟩
      simp only [List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      have := (List.getElem?_eq_some_iff.mp hn).1
      scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨a, b, n, m, he, -⟩
    have : es.val.length = 2 := by rw [he]; rfl
    scalar_tac

/-- 6.3: `top`. -/
theorem top_typed_spec (p : Program) (es : Slice Usize) (T : Ty) :
    checking.top_typed p es T ⦃ b => b = true ↔ PrimitiveTyped p .Top es.val T ⦄ := by
  unfold checking.top_typed PrimitiveTyped
  simp only [isSome_iff]
  split_ifs with h hn
  · have hl : es.val.length = 2 := by scalar_tac
    obtain ⟨a, b, ha⟩ := List.length_eq_two.mp hl
    step as ⟨x, hx⟩
    obtain rfl : x = a := by simpa [ha] using hx
    refine spec_mono (and_spec (Q := HasKind p b .Number) (has_type_spec p x T) fun _ => ?_)
      fun r hr => ?_
    · step as ⟨y, hy⟩
      obtain rfl : y = b := by simpa [ha] using hy
      exact has_kind_spec p y .Number
    rw [hr, ha]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x, b, rfl, hn, h1, h2⟩
    · rintro ⟨a, b, he, -, h1, h2⟩
      simp only [List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨h1, h2⟩
  · simp [hn]
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨a, b, he, -⟩
    have : es.val.length = 2 := by rw [he]; rfl
    scalar_tac

end Lemma.Proofs
