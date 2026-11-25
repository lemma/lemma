import Proofs.ValidFits

/-! Part 3c of `TreesValid`: the types of primitives and of measures (6.3). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.ValidRowsMeasures

open Specification Arranging ir.program WrittenTypes ValidFits Valid

variable {p : Program} {P : Meaning.Program} {S : Meaning.Signature} {Γ : Meaning.Scope} {c : Nat}
  {s : Usize}

/-! ## Scalars -/

/-- The kind of the types of scalars and of booleans. -/
def kindOfBase : Meaning.Base → ir.types.Kind
  | .scalar .number => .Number
  | .scalar .ratio => .Ratio
  | .scalar .text => .Text
  | .scalar .date => .Date
  | .scalar .time => .Time
  | _ => .Boolean

/-- The type is of a scalar or a boolean. -/
def IsKind (E : Meaning.Base) : Prop := kindBase (kindOfBase E) = E

theorem scalar_kind (k : Meaning.Kind) : IsKind (.scalar k) := by
  cases k <;> rfl

theorem numeric_of {k : Meaning.Kind} (h : k.Numeric) : Numeric (kindOfBase (.scalar k)) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem ordered_of {k : Meaning.Kind} (h : k.Ordered) : Ordered (kindOfBase (.scalar k)) := by
  cases k
  case text => exact absurd rfl h
  all_goals simp [kindOfBase, Ordered]

/-- A row of the table of the meaning is one of scalars, or is of the calendar. -/
theorem table_row {op : Meaning.Operator} {Es : List Meaning.Base} {E : Meaning.Base}
    (h : Meaning.Table op Es E) (hs : ¬ Meaning.Shifting op) :
    ((∀ A ∈ Es, IsKind A) ∧ IsKind E ∧
        Row (writtenOperator op) (Es.map kindOfBase) (kindOfBase E)) ∨
      (op ∈ [Meaning.Operator.calendarYear, .calendarMonth, .calendarWeek] ∧ Es = [.date] ∧
        E = .range (.scalar .date)) := by
  cases h with
  | @additive _ k hm hn =>
    refine .inl ⟨by simp [scalar_kind], scalar_kind k, ?_⟩
    exact .additive (by fin_cases hm <;> simp [writtenOperator]) (numeric_of hn)
  | product hn => exact .inl ⟨by simp [scalar_kind], scalar_kind _, .product (numeric_of hn)⟩
  | productLeft => exact .inl ⟨by simp [scalar_kind], scalar_kind _, .productRight⟩
  | productRatio => exact .inl ⟨by simp [scalar_kind], scalar_kind _, .productRatio⟩
  | quotient hn hl =>
    exact .inl ⟨by simp [scalar_kind], scalar_kind _, .quotient (numeric_of hn) (numeric_of hl)⟩
  | power hn hl =>
    exact .inl ⟨by simp [scalar_kind], scalar_kind _, .power (numeric_of hn) (numeric_of hl)⟩
  | absolute hn => exact .inl ⟨by simp [scalar_kind], scalar_kind _, .absolute (numeric_of hn)⟩
  | rounding hm hn =>
    exact .inl ⟨by simp [scalar_kind], scalar_kind _,
      .rounding (by fin_cases hm <;> simp [writtenOperator]) (numeric_of hn)⟩
  | stepping hm hn =>
    exact .inl ⟨by simp [scalar_kind], scalar_kind _,
      .stepping (by fin_cases hm <;> simp [writtenOperator]) (numeric_of hn)⟩
  | function hm =>
    exact .inl ⟨by simp [scalar_kind], scalar_kind _,
      .function (by fin_cases hm <;> simp [writtenOperator])⟩
  | ordering hm hn =>
    exact .inl ⟨by simp [scalar_kind], rfl,
      .ordering (by fin_cases hm <;> simp [writtenOperator]) (ordered_of hn)⟩
  | isBoolean => exact .inl ⟨by simp [IsKind, kindOfBase, kindBase], rfl, .is⟩
  | isScalar => exact .inl ⟨by simp [scalar_kind], rfl, .is⟩
  | not => exact .inl ⟨by simp [IsKind, kindOfBase, kindBase], rfl, .not⟩
  | toNumber => exact .inl ⟨by simp [scalar_kind], scalar_kind _, .toNumber⟩
  | toRatio => exact .inl ⟨by simp [scalar_kind], scalar_kind _, .toRatio⟩
  | toTime => exact .inl ⟨by simp [scalar_kind], scalar_kind _, .toTime⟩
  | textLength => exact .inl ⟨by simp [scalar_kind], scalar_kind _, .textLength⟩
  | shift hm => exact absurd (by fin_cases hm <;> simp [Meaning.Shifting]) hs
  | span hm => exact absurd (by fin_cases hm <;> simp [Meaning.Shifting]) hs
  | calendar hm => exact .inr ⟨hm, rfl, rfl⟩

/-- The operators that have rows of the table only have no rules of their own. -/
theorem primitive_row {op : Operator} {ks : List ir.types.Kind} {k : ir.types.Kind}
    (h : Row op ks k) {es : List Usize} {T : Ty} (hk : List.Forall₂ (HasKind p) es ks)
    (hT : kindOfType T = some k) : PrimitiveTyped p op es T := by
  cases h with
  | additive hm => fin_cases hm <;> exact .inl ⟨_, _, hk, .additive (by simp) ‹_›, hT⟩
  | rounding hm => fin_cases hm <;> exact .inl ⟨_, _, hk, .rounding (by simp) ‹_›, hT⟩
  | stepping hm => fin_cases hm <;> exact .inl ⟨_, _, hk, .stepping (by simp) ‹_›, hT⟩
  | function hm => fin_cases hm <;> exact .inl ⟨_, _, hk, .function (by simp), hT⟩
  | ordering hm => fin_cases hm <;> exact .inl ⟨_, _, hk, .ordering (by simp) ‹_›, hT⟩
  | product h => exact .inl ⟨_, _, hk, .product h, hT⟩
  | productRight => exact .inl ⟨_, _, hk, .productRight, hT⟩
  | productRatio => exact .inl ⟨_, _, hk, .productRatio, hT⟩
  | quotient h h' => exact .inl ⟨_, _, hk, .quotient h h', hT⟩
  | absolute h => exact .inl ⟨_, _, hk, .absolute h, hT⟩
  | is => exact .inl ⟨_, _, hk, .is, hT⟩
  | not => exact .inl ⟨_, _, hk, .not, hT⟩
  | toNumber => exact .inl ⟨_, _, hk, .toNumber, hT⟩
  | toRatio => exact .inl ⟨_, _, hk, .toRatio, hT⟩
  | power h h' => exact .inl ⟨_, _, hk, .power h h', hT⟩
  | textLength => exact .inl ⟨_, _, hk, .textLength, hT⟩
  | toTime => exact .inl ⟨_, _, hk, .toTime, hT⟩

/-! ## Operands -/

/-- Operands that are asked to be of types. -/
theorem shown_items {es : List Usize} {ts : List Meaning.Term} {Es : List Meaning.Base}
    (hl : ts.length = Es.length) (h : List.Forall₂ (Shown p P c s) es (items Γ ts Es)) :
    List.Forall₂ (fun a E => ∃ t, Shown p P c s a ⟨Γ, t, .item E⟩) es Es := by
  induction Es generalizing es ts with
  | nil =>
    cases ts with
    | nil =>
      cases h
      exact .nil
    | cons => simp at hl
  | cons E Es ih =>
    cases ts with
    | nil => simp at hl
    | cons t ts =>
      rw [items, List.zipWith_cons_cons] at h
      cases h with
      | cons h1 h2 => exact .cons ⟨t, h1⟩ (ih (by simpa using hl) h2)

theorem shown_kinds {es : List Usize} {Es : List Meaning.Base}
    (h : List.Forall₂ (fun a E => ∃ t, Shown p P c s a ⟨Γ, t, .item E⟩) es Es)
    (hk : ∀ E ∈ Es, IsKind E) : List.Forall₂ (HasKind p) es (Es.map kindOfBase) := by
  induction h with
  | nil => exact .nil
  | @cons a E _ _ h1 _ ih =>
    obtain ⟨t, h1⟩ := h1
    exact .cons (shown_kind h1 (congrArg _ (hk E (by simp)).symm))
      (ih fun E hE => hk E (by simp [hE]))

theorem shown_base {a : Usize} {t : Meaning.Term} {E : Meaning.Base}
    (h : Shown p P c s a ⟨Γ, t, .item E⟩) (hk : IsKind E.plain) :
    HasBase p a (kindOfBase E.plain) := by
  cases E with
  | measure m =>
    obtain ⟨n, x, h1, h2, -⟩ := shown_measure h rfl
    exact .inr ⟨rfl, n, x, h1, h2, trivial⟩
  | _ => exact .inl (shown_kind h (congrArg _ hk.symm))

/-- A row of the table for a product, a quotient or a power takes two operands. -/
theorem scales_of {op : Meaning.Operator} {es : List Usize} {Es : List Meaning.Base}
    (hs : Meaning.Scaling op) (ht : Meaning.Table op (Es.map Meaning.Base.plain) .number)
    (h : List.Forall₂ (fun a E => ∃ t, Shown p P c s a ⟨Γ, t, .item E⟩) es Es) :
    ScalesToNumber p (writtenOperator op) es := by
  have hns : ¬ Meaning.Shifting op := by
    unfold Meaning.Scaling at hs
    fin_cases hs <;> simp [Meaning.Shifting]
  have htwo : ∃ A B, Es = [A, B] := by
    unfold Meaning.Scaling at hs
    generalize hEs : Es.map Meaning.Base.plain = Fs at ht
    have hlen : Fs.length = 2 := by
      fin_cases hs <;> cases ht <;> first | rfl | (simp at *)
    rw [← hEs, List.length_map] at hlen
    exact List.length_eq_two.mp hlen
  rcases table_row ht hns with ⟨h1, -, h3⟩ | ⟨-, -, h3⟩
  · obtain ⟨A, B, rfl⟩ := htwo
    cases h with
    | cons ha h =>
      cases h with
      | cons hb h =>
        cases h
        obtain ⟨t, ha⟩ := ha
        obtain ⟨u, hb⟩ := hb
        exact ⟨_, _, _, _, rfl, shown_base ha (h1 _ (by simp)), shown_base hb (h1 _ (by simp)), h3⟩
  · cases h3

theorem shown_measure_in {a : Usize} {t : Meaning.Term} {m : Meaning.MeasureType}
    (h : Shown p P c s a ⟨Γ, t, .item (.measure m)⟩) : Meaning.MeasureIn P Γ m := h.formed

theorem shown_range_in {a : Usize} {t : Meaning.Term} {m : Meaning.MeasureType}
    (h : Shown p P c s a ⟨Γ, t, .item (.range (.measure m))⟩) : Meaning.MeasureIn P Γ m := h.formed

/-- A measure that fits. -/
theorem shown_at {a : Usize} {t : Meaning.Term} {m : Meaning.MeasureType}
    (h : Shown p P c s a ⟨Γ, t, .item (.measure m)⟩) :
    HasMeasure p a fun n => (writtenMeasure c n).Fits m := shown_measure h rfl

theorem family_is (hP : WrittenProgram p P) (hS : WrittenSignature p S) {F : Usize}
    {U : Finset Nat} {o : Meaning.Origin} {kind : FamilyKind}
    (hf : Meaning.MeasureIn P Γ ⟨F.val, U, o⟩) (hk : S.kind F.val = writtenKind kind) :
    FamilyIs p F kind := by
  have hlt : F.val < p.families.val.length := family_of hP hf
  have hg := List.getElem?_eq_getElem hlt
  refine ⟨_, hg, ?_⟩
  rw [hS.kind _ _ hg] at hk
  generalize (p.families.val[F.val]).kind = k at hk
  cases k <;> cases kind <;> first | rfl | cases hk

theorem key_kind_of {E : Base} {k : KeyKind} (h : (writtenBase c E).key = some (writtenKey k)) :
    keyKind E = some k := by
  cases E <;> simp only [writtenBase, Meaning.Base.key, reduceCtorEq, Option.some.injEq] at h <;>
    cases k <;> simp only [writtenKey, reduceCtorEq, Meaning.KeyKind.scalar.injEq,
      Meaning.KeyKind.family.injEq, writtenMeasure] at h <;>
    first
      | rfl
      | exact congrArg (some <| KeyKind.Measure ·) (UScalar.eq_of_val_eq h)

/-- What fits a type has the key of it, when it has one. -/
theorem key_fits {A E : Meaning.Base} (h : A.Fits E) {k : Meaning.KeyKind} (hk : E.key = some k) :
    A.key = some k := by
  cases h with
  | same => exact hk
  | measure h =>
    simp only [Meaning.Base.key, Option.some.injEq] at hk ⊢
    rw [h.family]
    exact hk
  | _ => simp [Meaning.Base.key] at hk

theorem value_of {a : Usize} {t : Meaning.Term} {E : Meaning.Base} {part : KeyPart}
    (h : Shown p P c s a ⟨Γ, t, .item E⟩) (hk : E.key = some (writtenKey part.kind)) :
    ∃ n, p.terms.val[a.val]? = some n ∧ KeyValueType n.ty part := by
  obtain ⟨n, hn, -, -, -, hf⟩ := h.node
  obtain ⟨hl, hb⟩ := item_of hf
  exact ⟨n, hn, hl, key_kind_of (key_fits hb hk)⟩

theorem values_of {es : List Usize} {Es : List Meaning.Base} {key : List KeyPart}
    (h : List.Forall₂ (fun a E => ∃ t, Shown p P c s a ⟨Γ, t, .item E⟩) es Es)
    (hk : List.Forall₂ Meaning.Base.MatchesPart Es (key.map writtenPart)) :
    List.Forall₂ (fun a part => ∃ n, p.terms.val[a.val]? = some n ∧ KeyValueType n.ty part) es
      key := by
  induction h generalizing key with
  | nil =>
    cases key with
    | nil => exact .nil
    | cons => cases hk
  | cons h1 _ ih =>
    cases key with
    | nil => cases hk
    | cons part key =>
      rw [List.map_cons] at hk
      cases hk with
      | cons h2 h3 =>
        obtain ⟨t, h1⟩ := h1
        exact .cons (value_of h1 h2) (ih h3)

theorem part_of {a : Usize} {t : Meaning.Term} {E : Meaning.Base} {part : KeyPart}
    (h : Shown p P c s a ⟨Γ, t, .item E⟩) (hk : E.IsPart (writtenPart part)) :
    ∃ n, p.terms.val[a.val]? = some n ∧ KeyPartType n.ty part := by
  by_cases hr : part.range = true
  · have hx : ∃ x, E = .range x ∧ x.base.key = some (writtenKey part.kind) := by
      cases E with
      | range x => exact ⟨x, rfl, hk.1⟩
      | _ => exact absurd hk.2 (by simp [writtenPart, hr])
    obtain ⟨x, rfl, hx⟩ := hx
    obtain ⟨n, y, hn, hy, hf⟩ := shown_range h rfl
    refine ⟨n, hn, ?_⟩
    unfold KeyPartType
    rw [ite_eq_left hr]
    refine ⟨y, hy, key_kind_of (c := c) ?_⟩
    rw [end_base]
    rcases to_range hf with he | ⟨m, m', he, rfl, hfm⟩
    · simp only [writtenBase, Meaning.Base.range.injEq] at he
      rw [he]
      exact hx
    · simp only [writtenBase, Meaning.Base.range.injEq] at he
      rw [he]
      exact key_fits (.measure hfm) hx
  · have hx : E.key = some (writtenKey part.kind) := by
      cases E with
      | range x => exact absurd hk.2 (by simpa [writtenPart] using hr)
      | _ => exact hk.1
    obtain ⟨n, hn, hv⟩ := value_of h hx
    refine ⟨n, hn, ?_⟩
    unfold KeyPartType
    rw [ite_eq_right hr]
    exact hv

theorem parts_of {es : List Usize} {Es : List Meaning.Base} {key : List KeyPart}
    (h : List.Forall₂ (fun a E => ∃ t, Shown p P c s a ⟨Γ, t, .item E⟩) es Es)
    (hk : List.Forall₂ Meaning.Base.IsPart Es (key.map writtenPart)) :
    List.Forall₂ (fun a part => ∃ n, p.terms.val[a.val]? = some n ∧ KeyPartType n.ty part) es
      key := by
  induction h generalizing key with
  | nil =>
    cases key with
    | nil => exact .nil
    | cons => cases hk
  | cons h1 _ ih =>
    cases key with
    | nil => cases hk
    | cons part key =>
      rw [List.map_cons] at hk
      cases hk with
      | cons h2 h3 =>
        obtain ⟨t, h1⟩ := h1
        exact .cons (part_of h1 h2) (ih h3)

/-- A node that fits a type that is not of lists and is written. -/
theorem shown_fits {a : Usize} {t : Meaning.Term} {E : Meaning.Base}
    (h : Shown p P c s a ⟨Γ, t, .item E⟩) : ∃ n, p.terms.val[a.val]? = some n ∧
      n.ty.list = none ∧ (writtenBase c n.ty.base).Fits E := by
  obtain ⟨n, hn, -, -, -, hf⟩ := h.node
  exact ⟨n, hn, item_of hf⟩

/-! ## Primitives -/

theorem compared (hP : WrittenProgram p P) {op : Meaning.Operator} (hc : Meaning.Comparison op)
    {a b : Usize} {t u : Meaning.Term} {F : Nat} {U : Finset Nat} {o₁ o₂ : Meaning.Origin}
    (h1 : Shown p P c s a ⟨Γ, t, .item (.measure ⟨F, U, o₁⟩)⟩)
    (h2 : Shown p P c s b ⟨Γ, u, .item (.measure ⟨F, U, o₂⟩)⟩) {T : Ty}
    (hT : kindOfType T = some .Boolean) : PrimitiveTyped p (writtenOperator op) [a, b] T := by
  have hm : MeasuresTyped p (writtenOperator op) [a, b] T := by
    refine .inl ⟨?_, hT, a, b, rfl, ?_⟩
    · unfold Meaning.Comparison at hc
      fin_cases hc <;> simp [writtenOperator, Specification.Comparison]
    · obtain ⟨n, x, hn, hx, hfx⟩ := shown_at h1
      obtain ⟨m, y, hm, hy, hfy⟩ := shown_at h2
      exact ⟨n, x, hn, hx, m, y, hm, hy,
        meet_of hP hfx hfy (shown_measure_in h1) (shown_measure_in h2)⟩
  unfold Meaning.Comparison at hc
  fin_cases hc <;> exact .inr hm

theorem scaled {op : Meaning.Operator} (hs : Meaning.Scaling op) {es : List Usize} {T : Ty}
    (h : ScalesToNumber p (writtenOperator op) es) (hT : kindOfType T = some .Number) :
    PrimitiveTyped p (writtenOperator op) es T := by
  have hm : MeasuresTyped p (writtenOperator op) es T := by
    refine .inr ⟨?_, hT, h⟩
    unfold Meaning.Scaling at hs
    fin_cases hs <;> simp [writtenOperator, Specification.Scaling]
  unfold Meaning.Scaling at hs
  fin_cases hs <;> exact .inr hm

theorem shifted (hP : WrittenProgram p P) (hS : WrittenSignature p S) {kind : FamilyKind}
    {a b : Usize} {t u : Meaning.Term} {F : Nat} {U : Finset Nat} {o : Meaning.Origin}
    (h1 : Shown p P c s a ⟨Γ, t, .item .date⟩)
    (h2 : Shown p P c s b ⟨Γ, u, .item (.measure ⟨F, U, o⟩)⟩)
    (hk : S.kind F = writtenKind kind) {T : Ty} (hT : kindOfType T = some .Date) :
    ShiftTyped p [a, b] kind T := by
  refine ⟨hT, a, b, rfl, shown_kind h1 (k := .Date) rfl, ?_⟩
  obtain ⟨n, x, hn, hx, hf⟩ := shown_at h2
  obtain rfl : x.family.val = F := hf.family
  exact ⟨n, x, hn, hx, family_is hP hS (shown_measure_in h2) hk⟩

theorem ended {a : Usize} {t : Meaning.Term} {x : Meaning.EndType}
    (h : Shown p P c s a ⟨Γ, t, .item (.range x)⟩) {T : Ty}
    (hT : writtenType c T = .item x.base) : EndTyped p [a] T := by
  obtain ⟨hl, hb⟩ := item_eq hT
  obtain ⟨n, y, hn, hy, hf⟩ := shown_range h rfl
  refine ⟨a, rfl, hl, n, y, hn, hy, base_fits_of (c := c) ?_⟩
  rw [end_base, hb]
  rcases to_range hf with he | ⟨m, m', he, rfl, hfm⟩
  · simp only [writtenBase, Meaning.Base.range.injEq] at he
    rw [he]
    exact .same
  · simp only [writtenBase, Meaning.Base.range.injEq] at he
    rw [he]
    exact .measure hfm

theorem end_typed {a : Usize} {t : Meaning.Term} {x : EndType}
    (h : Shown p P c s a ⟨Γ, t, .item (writtenEnd c x).base⟩) :
    Specification.HasType p a ⟨none, endBase x⟩ :=
  shown_type h (by rw [item_type rfl, end_base])

/-! ## Measures -/

theorem kept {op : Meaning.Operator} {n : Nat} {o : Operator} (ho : o = writtenOperator op)
    (h : op ∈ [Meaning.Operator.add, .subtract] ∧ n = 2 ∨
      op ∈ [Meaning.Operator.round, .floor, .ceiling] ∧ (n = 1 ∨ n = 2) ∨
      op = .absolute ∧ n = 1) : OfFamily o n := by
  subst ho
  rcases h with ⟨hm, rfl⟩ | ⟨hm, hn⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨by fin_cases hm <;> simp [writtenOperator], rfl⟩
  · exact .inr (.inl ⟨by fin_cases hm <;> simp [writtenOperator], hn⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)

theorem shown_one {a : Usize} {hs : List Hyp} {h : Hyp}
    (ho : List.Forall₂ (Shown p P c s) [a] hs) (hh : hs = [h]) : Shown p P c s a h := by
  subst hh
  cases ho with
  | cons h _ => exact h

/-- What a measure type asks of an operand that has one of its origin, or none. -/
theorem keep_of (hP : WrittenProgram p P) {a : Usize} {t : Meaning.Term} {F : Nat} {U : Finset Nat}
    {o o' : Meaning.Origin} {m : MeasureType} (h : Shown p P c s a ⟨Γ, t, .item (.measure ⟨F, U, o'⟩)⟩)
    (hm : writtenMeasure c m = ⟨F, U, o⟩) (hi : Meaning.MeasureIn P Γ ⟨F, U, o⟩)
    (ho : o' = o ∨ o' = .none) : HasMeasure p a fun x =>
      UnitsFit x m ∧ (x.owned = .None ∨ OwnedFits x.owned m.owned) ∧ Meet p x m := by
  obtain ⟨n, x, hn, hx, hf⟩ := shown_at h
  refine ⟨n, x, hn, hx, ?_, ?_, meet_of hP hf (by rw [hm]; exact measure_refl _)
    (shown_measure_in h) hi⟩
  · refine ⟨UScalar.eq_of_val_eq (hf.family.trans (congrArg (·.family) hm).symm), of_numbers ?_⟩
    rw [show numbersOf m.units.val = U from congrArg (·.units) hm]
    exact hf.units
  · rcases ho with rfl | rfl
    · rw [← hm] at hf
      exact .inr (measure_fits_of hf).2
    · refine .inl (owned_none (c := c) ?_)
      have := hf.origin
      simp only [writtenMeasure] at this
      generalize writtenOrigin c x.owned = w at this ⊢
      cases this
      rfl

theorem loose_of {a : Usize} {t : Meaning.Term} {F : Nat} {U : Finset Nat}
    {o o' : Meaning.Origin} {m : MeasureType} (h : Shown p P c s a ⟨Γ, t, .item (.measure ⟨F, U, o'⟩)⟩)
    (hm : writtenMeasure c m = ⟨F, U, o⟩) : HasMeasure p a fun x => UnitsFit x m := by
  obtain ⟨n, x, hn, hx, hf⟩ := shown_at h
  refine ⟨n, x, hn, hx, UScalar.eq_of_val_eq (hf.family.trans (congrArg (·.family) hm).symm),
    of_numbers ?_⟩
  rw [show numbersOf m.units.val = U from congrArg (·.units) hm]
  exact hf.units

theorem same_of {a : Usize} {t : Meaning.Term} {n : Meaning.MeasureType}
    {m : MeasureType} (h : Shown p P c s a ⟨Γ, t, .item (.measure n)⟩)
    (hm : writtenMeasure c m = n) : HasMeasure p a fun x => MeasureFits x m := by
  obtain ⟨n, x, hn, hx, hf⟩ := shown_at h
  rw [← hm] at hf
  exact ⟨n, x, hn, hx, measure_fits_of hf⟩

theorem numeric_term {a : Usize} {t : Meaning.Term} {k : Meaning.Kind}
    (h : Shown p P c s a ⟨Γ, t, .item (.scalar k)⟩) (hk : k.Numeric) : NumericTerm p a := by
  rcases hk with rfl | rfl
  · exact .inl (shown_kind h (k := .Number) rfl)
  · exact .inr (shown_kind h (k := .Ratio) rfl)

theorem measure_range {a : Usize} {t : Meaning.Term} {m : Meaning.MeasureType}
    (h : Shown p P c s a ⟨Γ, t, .item (.range (.measure m))⟩) :
    HasRange p a fun x => ∃ n, x = .Measure n ∧ (writtenMeasure c n).Fits m := by
  obtain ⟨n, y, hn, hy, hf⟩ := shown_range h rfl
  refine ⟨n, y, hn, hy, ?_⟩
  rcases to_range hf with he | ⟨x, x', he, he', hfm⟩
  · simp only [writtenBase, Meaning.Base.range.injEq] at he
    obtain ⟨z, hz, hz'⟩ := end_measure he
    exact ⟨z, hz, by rw [hz']; exact measure_refl _⟩
  · simp only [writtenBase, Meaning.Base.range.injEq] at he
    obtain ⟨z, hz, hz'⟩ := end_measure he
    cases he'
    exact ⟨z, hz, by rw [hz']; exact hfm⟩

theorem date_range {a : Usize} {t : Meaning.Term}
    (h : Shown p P c s a ⟨Γ, t, .item (.range (.scalar .date))⟩) :
    HasRange p a fun x => x = .Date := by
  obtain ⟨n, y, hn, hy, hf⟩ := shown_range h rfl
  refine ⟨n, y, hn, hy, ?_⟩
  rcases to_range hf with he | ⟨m, m', -, he, -⟩
  · simp only [writtenBase, Meaning.Base.range.injEq] at he
    cases y <;> simp only [writtenEnd, reduceCtorEq, Meaning.EndType.scalar.injEq] at he
    rfl
  · cases he

end Lemma.Proofs.ValidRowsMeasures

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program WrittenTypes ValidFits ValidRowsMeasures

variable {p : Program} {P : Meaning.Program} {S : Meaning.Signature} {R : Meaning.Ranking} {e : Usize}
  {node : Node} {Γ : Meaning.Scope} {T : Meaning.Term} {parts : List Hyp} {body : Option Hyp}
  {literals : List LiteralUse}

/-- An owner of an origin, from what a rule asks of it (`spells_of`). -/
theorem origin_of {count : Nat} {s : Usize} {owner : Option Usize} {ω : Option Meaning.Term}
    {o : Meaning.Origin} {hs : List Hyp} (ho : Owner Γ ω o hs)
    (hn : List.Forall₂ (Shown p P count s) owner.toList hs) {owned : Owned}
    (hw : writtenOrigin count owned = o ∨ (o = .none ∧ owned = .Several))
    (hp : OwnApart p) :
    OriginOf p owner owned := by
  cases ho with
  | nobody =>
    cases owner with
    | some e => cases hn
    | none =>
      rcases hw with hw | ⟨-, hw⟩
      · exact .inl (owned_none hw)
      · exact .inr hw
  | path hπ =>
    cases owner with
    | none => cases hn
    | some e =>
      have hs := shown_one hn rfl
      rcases hw with hw | ⟨hw, -⟩
      · obtain ⟨path, rfl, hp', hds⟩ := owned_one hw
        refine ⟨path, rfl, ?_, ?_⟩
        · obtain ⟨n, hn', hl, hb⟩ := shown_fits hs
          refine ⟨n, hn', hl, base_fits_of (c := count) ?_⟩
          rw [← hds] at hb
          exact hb
        · rw [← hp'] at hπ
          obtain ⟨n', hn', -, -, hno, -⟩ := hs.node
          obtain ⟨ls, hl, hspell⟩ := spells_of hs.written hp (fun n x hx => by
            rw [hn'] at hx
            obtain rfl := Option.some.inj hx
            exact hno x) hπ
          rw [← labels_one hl]
          exact hspell
      · cases hw

/-- A primitive: a row of the table, or one of those on measures, ranges, lists and indices. The converse
of `WrittenTypes.primitive_typed`. -/
theorem typed_primitive (h : NodeAt p P S R e node Γ T parts body literals) {op : Operator}
    {es : alloc.vec.Vec Usize} (ht : node.term = .Primitive op es) : Typed p node := by
  have hP := h.written
  have hS := h.signature
  have hf := form_at h.term h.found
  have hr := h.rule
  have hop := h.operands
  generalize hτ : writtenType (WrittenTypes.countOf p Γ) node.ty = τ at hr
  rw [ht] at hf hop
  unfold Typed
  rw [ht]
  show PrimitiveTyped p op es.val node.ty
  rw [operandsOf] at hop
  generalize es.val = xs at hop ⊢
  cases hf with
  | primitive ho hts =>
    subst ho
    clear hts
    cases hr with
    | plain h1 h2 h3 =>
      have hit := shown_items h2 hop
      rcases table_row h3 h1 with ⟨h4, h5, h6⟩ | ⟨h4, rfl, rfl⟩
      · exact primitive_row h6 (shown_kinds hit h4)
          (kind_of (c := WrittenTypes.countOf p Γ) (by rw [hτ, h5]))
      · cases hit with
        | cons h7 hit =>
          cases hit
          obtain ⟨t, h7⟩ := h7
          obtain ⟨y, hy, hy'⟩ := range_of hτ
          have hd : y = .Date := by
            cases y <;> simp only [writtenEnd, reduceCtorEq, Meaning.EndType.scalar.injEq] at hy'
            rfl
          have hc : CalendarTyped p [_] node.ty :=
            ⟨_, rfl, shown_kind h7 (k := .Date) rfl, hd ▸ hy⟩
          fin_cases h4 <;> exact hc
    | comparison h1 =>
      cases hop with
      | cons h2 hop =>
        cases hop with
        | cons h3 hop =>
          cases hop
          exact compared hP h1 h2 h3 (kind_of (k := .Boolean) hτ)
    | scaling h1 h2 h3 h4 =>
      exact scaled h1 (scales_of h1 h4 (shown_items h2 hop)) (kind_of (k := .Number) hτ)
    | shiftDuration h1 =>
      cases hop with
      | cons h2 hop =>
        cases hop with
        | cons h3 hop =>
          cases hop
          exact shifted hP hS (kind := .Duration) h2 h3 h1 (kind_of (k := .Date) hτ)
    | shiftCalendar h1 =>
      cases hop with
      | cons h2 hop =>
        cases hop with
        | cons h3 hop =>
          cases hop
          exact shifted hP hS (kind := .Calendar) h2 h3 h1 (kind_of (k := .Date) hτ)
    | range =>
      cases hop with
      | cons h2 hop =>
        cases hop with
        | cons h3 hop =>
          cases hop
          obtain ⟨y, hy, rfl⟩ := range_of hτ
          exact ⟨_, _, y, rfl, hy, end_typed h2, end_typed h3⟩
    | lower =>
      cases hop with
      | cons h2 hop =>
        cases hop
        exact ended h2 hτ
    | upper =>
      cases hop with
      | cons h2 hop =>
        cases hop
        exact ended h2 hτ
    | @member a b k =>
      cases hop with
      | cons h2 hop =>
        cases hop with
        | cons h3 hop =>
          cases hop
          obtain ⟨n, y, hn, hy, hfy⟩ := shown_range h3 rfl
          have hk : baseKind (endBase y) = some (kindOfBase (.scalar k)) := by
            refine base_kind_of (c := WrittenTypes.countOf p Γ) ?_
            rw [end_base]
            rcases to_range hfy with he | ⟨m, m', -, he, -⟩
            · simp only [writtenBase, Meaning.Base.range.injEq] at he
              rw [he]
              exact (scalar_kind k).symm
            · cases he
          exact ⟨kind_of (k := .Boolean) hτ, _, _, rfl, .inl ⟨_, y,
            shown_kind h2 (congrArg _ (scalar_kind k).symm), ordered_of h3.formed,
            ⟨n, y, hn, hy, rfl, hk⟩⟩⟩
    | memberMeasure =>
      cases hop with
      | cons h2 hop =>
        cases hop with
        | cons h3 hop =>
          cases hop
          obtain ⟨n, x, hn, hx, hfx⟩ := shown_at h2
          obtain ⟨n', y, hn', hy, z, rfl, hz⟩ := measure_range h3
          exact ⟨kind_of (k := .Boolean) hτ, _, _, rfl, .inr ⟨n, x, hn, hx, n', _, hn', hy, z, rfl,
            meet_of hP hfx hz (shown_measure_in h2) (shown_range_in h3)⟩⟩
    | append =>
      cases hop with
      | cons h2 hop =>
        cases hop with
        | cons h3 hop =>
          cases hop
          obtain ⟨n, hn, hl, hle, hb⟩ := shown_list h2 rfl
          obtain ⟨m, hm, hl', hle', hb'⟩ := shown_list h3 rfl
          obtain ⟨hl'', hlen, hbase⟩ := list_eq hτ
          exact ⟨_, _, n, m, rfl, hn, hm, hl'', hl, hl', base_fits_of (by rw [hbase]; exact hb),
            base_fits_of (by rw [hbase]; exact hb'), by omega⟩
    | top =>
      cases hop with
      | cons h2 hop =>
        cases hop with
        | cons h3 hop =>
          cases hop
          exact ⟨_, _, rfl, (list_eq hτ).1, shown_type h2 hτ.symm, shown_kind h3 (k := .Number) rfl⟩
    | entry h1 h2 =>
      cases hop with
      | cons h3 hop =>
        obtain ⟨hl, hb⟩ := item_eq hτ
        obtain ⟨x, hx, hds, hkey, hlen⟩ := base_index hb
        obtain ⟨n, hn, hl', hb'⟩ := shown_fits h3
        refine ⟨x, _, _, n, ⟨hl, hx⟩, by omega, rfl, hn, hl', base_fits_of (c := WrittenTypes.countOf p Γ) ?_, ?_⟩
        · rw [← hds] at hb'
          exact hb'
        · exact parts_of (shown_items h1 hop) (by rw [hkey]; exact h2)
    | lookup h1 h2 =>
      cases hop with
      | cons h3 hop =>
        obtain ⟨hl, hb⟩ := item_eq hτ
        obtain ⟨n, hn, hl', hb'⟩ := shown_fits h3
        obtain ⟨es', k, he, hsub, -⟩ := to_index hb'
        obtain ⟨x, hx, hds, hkey, hlen⟩ := base_index he
        refine ⟨x, _, _, n, rfl, hn, ⟨hl', hx⟩, hl, base_fits_of (c := WrittenTypes.countOf p Γ) ?_, ?_⟩
        · rw [hb]
          refine .inst ?_
          rw [hds]
          exact hsub
        · exact values_of (shown_items h1 hop) (by rw [hkey]; exact h2)

/-- A primitive whose result is a measure, by `keep` or `fresh`. The converse of `keep_typed` and
`fresh_typed`. A loose product or quotient is one whose result has several origins. -/
theorem typed_sized (h : NodeAt p P S R e node Γ T parts body literals) {op : Operator}
    {es : alloc.vec.Vec Usize} {sizing : Sizing} (ht : node.term = .Sized op es sizing) :
    Typed p node := by
  have hP := h.written
  have hS := h.signature
  have hf := form_at h.term h.found
  have hr := h.rule
  have hop := h.operands
  have hformed := h.formed
  generalize hτ : writtenType (WrittenTypes.countOf p Γ) node.ty = τ at hr hformed
  rw [ht] at hf hop
  unfold Typed
  rw [ht]
  show SizedTyped p op es.val sizing node.ty
  cases hf with
  | @keep _ _ _ _ j ho hts =>
    rw [operandsOf] at hop
    generalize es.val = xs at hop hts ⊢
    suffices hk : ∀ {m : MeasureType}, IsMeasure node.ty m →
        writtenType (WrittenTypes.countOf p Γ) node.ty = .item (.measure (writtenMeasure
          (WrittenTypes.countOf p Γ) m)) → KeepTyped p op xs j m by
      obtain ⟨m, hm⟩ : ∃ m, τ = .item (.measure m) := by
        generalize j.val = n at hr
        cases hr <;> exact ⟨_, rfl⟩
      rw [hm] at hτ
      obtain ⟨n, hn, hnm⟩ := measure_of hτ
      exact ⟨n, hn, hk hn (by rw [hτ, hnm])⟩
    intro m hm hmτ
    rw [hmτ] at hτ
    have hs : ∀ {o}, (writtenMeasure (WrittenTypes.countOf p Γ) m).origin = o → o ≠ .several →
        m.owned ≠ .Several := by
      rintro o rfl hne hs
      exact hne (by simp only [writtenMeasure, hs, writtenOrigin])
    have hjv : ∀ {i : Nat}, j.val = i → ∀ a, xs[i]? = some a → xs[j.val]? = some a := by
      rintro i rfl a ha
      exact ha
    generalize hj : j.val = n at hr
    cases hr with
    | keepSum h1 h2 h3 h4 h5 =>
      rw [Meaning.Ty.item.injEq, Meaning.Base.measure.injEq] at hτ
      cases hop with
      | cons h6 hop =>
        cases hop with
        | cons h7 hop =>
          cases hop
          refine ⟨hs (congrArg (·.origin) hτ) h3, ?_, .inl ⟨kept ho (.inl ⟨h1, rfl⟩), .inr ?_, ?_⟩⟩
          · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨_, hjv hj _ rfl, same_of h6 hτ⟩
            · exact ⟨_, hjv hj _ rfl, same_of h7 hτ⟩
          · rw [ho]
            fin_cases h1 <;> simp [writtenOperator]
          · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨keep_of hP h6 hτ hformed h4, keep_of hP h7 hτ hformed h5⟩
    | keepLeft h1 h2 h3 =>
      rw [Meaning.Ty.item.injEq, Meaning.Base.measure.injEq] at hτ
      cases hop with
      | cons h6 hop =>
        cases hop with
        | cons h7 hop =>
          cases hop
          refine ⟨hs (congrArg (·.origin) hτ) h3, ⟨_, hjv hj _ rfl, same_of h6 hτ⟩,
            .inr ⟨_, _, rfl, .inl ⟨hj, ?_, numeric_term h7 h2⟩⟩⟩
          rw [ho]
          fin_cases h1 <;> simp [writtenOperator]
    | keepRight h2 h3 =>
      rw [Meaning.Ty.item.injEq, Meaning.Base.measure.injEq] at hτ
      cases hop with
      | cons h6 hop =>
        cases hop with
        | cons h7 hop =>
          cases hop
          exact ⟨hs (congrArg (·.origin) hτ) h3, ⟨_, hjv hj _ rfl, same_of h7 hτ⟩,
            .inr ⟨_, _, rfl, .inr ⟨hj, ho, numeric_term h6 h2⟩⟩⟩
    | keepAbsolute h3 =>
      rw [Meaning.Ty.item.injEq, Meaning.Base.measure.injEq] at hτ
      cases hop with
      | cons h6 hop =>
        cases hop
        refine ⟨hs (congrArg (·.origin) hτ) h3, ⟨_, hjv hj _ rfl, same_of h6 hτ⟩,
          .inl ⟨kept ho (.inr (.inr ⟨rfl, rfl⟩)), .inl hj, ?_⟩⟩
        simp only [List.mem_singleton, forall_eq]
        exact keep_of hP h6 hτ hformed (.inl rfl)
    | keepRound h1 h3 =>
      rw [Meaning.Ty.item.injEq, Meaning.Base.measure.injEq] at hτ
      cases hop with
      | cons h6 hop =>
        cases hop
        refine ⟨hs (congrArg (·.origin) hτ) h3, ⟨_, hjv hj _ rfl, same_of h6 hτ⟩,
          .inl ⟨kept ho (.inr (.inl ⟨h1, .inl rfl⟩)), .inl hj, ?_⟩⟩
        simp only [List.mem_singleton, forall_eq]
        exact keep_of hP h6 hτ hformed (.inl rfl)
    | keepStep h1 h3 h4 =>
      rw [Meaning.Ty.item.injEq, Meaning.Base.measure.injEq] at hτ
      cases hop with
      | cons h6 hop =>
        cases hop with
        | cons h7 hop =>
          cases hop
          refine ⟨hs (congrArg (·.origin) hτ) h3, ⟨_, hjv hj _ rfl, same_of h6 hτ⟩,
            .inl ⟨kept ho (.inr (.inl ⟨h1, .inr rfl⟩)), .inl hj, ?_⟩⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨keep_of hP h6 hτ hformed (.inl rfl), keep_of hP h7 hτ hformed h4⟩
  | @fresh _ _ _ _ F owner ω ho hts hω =>
    rw [operandsOf] at hop
    generalize es.val = xs at hop hts ⊢
    have hown : ω = none → owner = none := by
      rintro rfl
      cases owner with
      | none => rfl
      | some e => cases hω
    -- The operands of an owner come first.
    have hsplit : ∀ {o hs rest}, Owner Γ ω o hs → parts = hs ++ rest →
        List.Forall₂ (Shown p P (WrittenTypes.countOf p Γ) node.scope) owner.toList hs ∧
        List.Forall₂ (Shown p P (WrittenTypes.countOf p Γ) node.scope) xs rest := by
      intro o hs rest ho' hp
      rw [hp] at hop
      cases ho' with
      | nobody =>
        rw [hown rfl] at hop ⊢
        exact ⟨.nil, hop⟩
      | path =>
        cases owner with
        | none => cases hω
        | some e =>
          cases hop with
          | cons h1 h2 => exact ⟨.cons h1 .nil, h2⟩
    suffices hk : ∀ {m : MeasureType}, IsMeasure node.ty m →
        writtenType (WrittenTypes.countOf p Γ) node.ty = .item (.measure (writtenMeasure
          (WrittenTypes.countOf p Γ) m)) → MadeTyped p op xs owner m by
      obtain ⟨m, hm, hmF⟩ : ∃ m, τ = .item (.measure m) ∧ m.family = F.val := by
        cases hr <;> exact ⟨_, rfl, rfl⟩
      rw [hm] at hτ
      obtain ⟨n, hn, hnm⟩ := measure_of hτ
      refine ⟨n, hn, UScalar.eq_of_val_eq ?_, hk hn (by rw [hτ, hnm])⟩
      rw [← hmF, ← hnm]
      rfl
    intro m hm hmτ
    rw [hmτ] at hτ
    subst ho
    cases hr with
    | looseSum h1 =>
      rw [Meaning.Ty.item.injEq, Meaning.Base.measure.injEq] at hτ
      rw [hown rfl] at hop ⊢
      cases hop with
      | cons h6 hop =>
        cases hop with
        | cons h7 hop =>
          cases hop
          have hfr : FreshTyped p _ [_, _] none m := .inl ⟨owned_several (congrArg (·.origin) hτ), rfl,
            kept rfl (.inl ⟨h1, rfl⟩), by
              simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
              exact ⟨loose_of h6 hτ, loose_of h7 hτ⟩⟩
          fin_cases h1 <;> exact hfr
    | looseLeft h1 h2 =>
      rw [Meaning.Ty.item.injEq, Meaning.Base.measure.injEq] at hτ
      rw [hown rfl] at hop ⊢
      cases hop with
      | cons h6 hop =>
        cases hop with
        | cons h7 hop =>
          cases hop
          have ha := shown_base h6 (E := .measure _) rfl
          have hb := shown_base h7 (by rw [show Meaning.Base.plain (.scalar _) = _ from rfl]; exact scalar_kind _)
          have hor : OriginOf p none m.owned := .inr (owned_several (congrArg (·.origin) hτ))
          fin_cases h1
          · exact .inr ⟨by simp [writtenOperator, Specification.Scaling],
              ⟨_, _, _, _, rfl, ha, hb, .product (numeric_of h2)⟩, hor⟩
          · exact .inr ⟨by simp [writtenOperator, Specification.Scaling],
              ⟨_, _, _, _, rfl, ha, hb, .quotient (.inl rfl) (numeric_of h2)⟩, hor⟩
    | looseRight h2 =>
      rw [Meaning.Ty.item.injEq, Meaning.Base.measure.injEq] at hτ
      rw [hown rfl] at hop ⊢
      cases hop with
      | cons h6 hop =>
        cases hop with
        | cons h7 hop =>
          cases hop
          have hb := shown_base h7 (E := .measure _) rfl
          have ha := shown_base h6 (by rw [show Meaning.Base.plain (.scalar _) = _ from rfl]; exact scalar_kind _)
          have hor : OriginOf p none m.owned := .inr (owned_several (congrArg (·.origin) hτ))
          refine .inr ⟨by simp [writtenOperator, Specification.Scaling],
            ⟨_, _, _, _, rfl, ha, hb, ?_⟩, hor⟩
          rcases h2 with rfl | rfl
          · exact .product (.inl rfl)
          · exact .productRight
    | looseAbsolute =>
      rw [Meaning.Ty.item.injEq, Meaning.Base.measure.injEq] at hτ
      rw [hown rfl] at hop ⊢
      cases hop with
      | cons h6 hop =>
        cases hop
        exact .inl ⟨owned_several (congrArg (·.origin) hτ), rfl,
          kept rfl (.inr (.inr ⟨rfl, rfl⟩)), by
            simp only [List.mem_singleton, forall_eq]
            exact loose_of h6 hτ⟩
    | looseRound h1 =>
      rw [Meaning.Ty.item.injEq, Meaning.Base.measure.injEq] at hτ
      rw [hown rfl] at hop ⊢
      cases hop with
      | cons h6 hop =>
        cases hop
        have hfr : FreshTyped p _ [_] none m := .inl ⟨owned_several (congrArg (·.origin) hτ), rfl,
          kept rfl (.inr (.inl ⟨h1, .inl rfl⟩)), by
            simp only [List.mem_singleton, forall_eq]
            exact loose_of h6 hτ⟩
        fin_cases h1 <;> exact hfr
    | looseStep h1 =>
      rw [Meaning.Ty.item.injEq, Meaning.Base.measure.injEq] at hτ
      rw [hown rfl] at hop ⊢
      cases hop with
      | cons h6 hop =>
        cases hop with
        | cons h7 hop =>
          cases hop
          have hfr : FreshTyped p _ [_, _] none m := .inl ⟨owned_several (congrArg (·.origin) hτ), rfl,
            kept rfl (.inr (.inl ⟨h1, .inr rfl⟩)), by
              simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
              exact ⟨loose_of h6 hτ, loose_of h7 hτ⟩⟩
          fin_cases h1 <;> exact hfr
    | fresh h1 h2 h3 h4 =>
      rw [Meaning.Ty.item.injEq, Meaning.Base.measure.injEq] at hτ
      obtain ⟨h5, h6⟩ := hsplit h4 rfl
      have hfr : FreshTyped p _ xs owner m := .inr ⟨by
          unfold Meaning.Scaling at h1
          fin_cases h1 <;> simp [writtenOperator, Specification.Scaling],
        scales_of h1 h3 (shown_items h2 h6),
        origin_of h4 h5 (.inl (congrArg (·.origin) hτ)) h.ownApart⟩
      unfold Meaning.Scaling at h1
      fin_cases h1 <;> exact hfr
    | spanDuration h1 h4 =>
      rw [Meaning.Ty.item.injEq, Meaning.Base.measure.injEq] at hτ
      obtain ⟨h5, h6⟩ := hsplit h4 rfl
      cases h6 with
      | cons h6 h7 =>
        cases h7
        have hfam : m.family = F := UScalar.eq_of_val_eq (congrArg (·.family) hτ)
        exact ⟨⟨_, rfl, date_range h6⟩, by rw [hfam]; exact family_is hP hS hformed h1,
          origin_of h4 h5 (.inl (congrArg (·.origin) hτ)) h.ownApart⟩
    | spanCalendar h1 h4 =>
      rw [Meaning.Ty.item.injEq, Meaning.Base.measure.injEq] at hτ
      obtain ⟨h5, h6⟩ := hsplit h4 rfl
      cases h6 with
      | cons h6 h7 =>
        cases h7
        have hfam : m.family = F := UScalar.eq_of_val_eq (congrArg (·.family) hτ)
        exact ⟨⟨_, rfl, date_range h6⟩, by rw [hfam]; exact family_is hP hS hformed h1,
          origin_of h4 h5 (.inl (congrArg (·.origin) hτ)) h.ownApart⟩

theorem typed_quantity (h : NodeAt p P S R e node Γ T parts body literals) {q : Quantity}
    (ht : node.term = .Quantity q) : Typed p node := by
  have hP := h.written
  have hf := form_at h.term h.found
  have hr := h.rule
  have hop := h.operands
  have hformed := h.formed
  have harr := h.termArranged
  generalize hτ : writtenType (WrittenTypes.countOf p Γ) node.ty = τ at hr hformed
  rw [ht] at hf hop harr
  unfold Typed
  rw [ht]
  cases hf with
  | quantity hω =>
    cases hr with
    | quantity h1 h2 h3 h4 =>
      obtain ⟨m, hm, hmτ⟩ := measure_of hτ
      have hfam : m.family = q.family := UScalar.eq_of_val_eq (congrArg (·.family) hmτ)
      refine ⟨m, hm, exact_of harr h1, hfam, ⟨?_, ?_, ?_⟩,
        origin_of h3 hop (.inl (congrArg (·.origin) hmτ)) h.ownApart⟩
      · refine mem_numbers.mp ?_
        rw [show numbersOf m.units.val = _ from congrArg (·.units) hmτ]
        exact h2
      · rw [hfam]
        exact family_of hP (show Meaning.MeasureIn P Γ _ from hformed)
      · rw [hfam]
        cases h3 with
        | nobody => exact .inr (literal_unit_of hP (h4 rfl))
        | path =>
          obtain ⟨path, hp, -⟩ := owned_one (congrArg (·.origin) hmτ)
          exact .inl ⟨path, hp⟩

theorem typed_magnitude (h : NodeAt p P S R e node Γ T parts body literals) {m : Magnitude}
    (ht : node.term = .Magnitude m) : Typed p node := by
  have hP := h.written
  have hf := form_at h.term h.found
  have hr := h.rule
  have hop := h.operands
  generalize hτ : writtenType (WrittenTypes.countOf p Γ) node.ty = τ at hr
  rw [ht] at hf hop
  unfold Typed
  rw [ht]
  cases hf with
  | magnitude ha =>
    cases hr with
    | magnitude h1 h2 =>
      have hs := shown_one hop rfl
      obtain ⟨n, x, hn, hx, hfx⟩ := shown_at hs
      have hfam : x.family = m.family := UScalar.eq_of_val_eq hfx.family
      refine ⟨kind_of (k := .Number) hτ, n, x, hn, hx, hfam, mem_numbers.mp (hfx.units h1), ?_, ?_⟩
      · rw [hfam]
        exact family_of hP (shown_measure_in hs)
      · rw [hfam]
        rcases h2 with h2 | ⟨π, ds, rfl⟩
        · exact .inr (literal_unit_of hP h2)
        · have := hfx.origin
          simp only [writtenMeasure] at this
          generalize hw : writtenOrigin _ x.owned = w at this
          cases this with
          | one =>
            obtain ⟨path, hp, -⟩ := owned_one hw
            exact .inl ⟨path, hp⟩

end Lemma.Proofs.Valid
