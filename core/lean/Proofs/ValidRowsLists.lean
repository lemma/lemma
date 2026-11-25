import Proofs.ValidRowsMeasures

/-! Part 3d of `TreesValid`: the types of list operators and projections (6.3). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.ValidRowsLists

open Specification Arranging ir.program
open Valid (Shown NodeAt ScopeAs Hyp)

variable {p : Program} {P : Meaning.Program} {c : Nat}

/-! ## Types from what is written -/

theorem list_of {ty : Ty} {E : Meaning.Base} {n : Nat} (h : writtenType c ty = .list E n) :
    ty.list ≠ none ∧ lengthOf ty = n ∧ writtenBase c ty.base = E := by
  unfold writtenType at h
  unfold lengthOf
  cases hl : ty.list with
  | none => rw [hl] at h; cases h
  | some m =>
    rw [hl] at h
    simp only [Meaning.Ty.list.injEq] at h
    exact ⟨by simp, h.2, h.1⟩

theorem item_of {ty : Ty} {E : Meaning.Base} (h : writtenType c ty = .item E) :
    ty.list = none ∧ writtenBase c ty.base = E := by
  unfold writtenType at h
  cases hl : ty.list with
  | none => rw [hl] at h; exact ⟨rfl, by simpa using h⟩
  | some m => rw [hl] at h; cases h

theorem kind_of {ty : Ty} {k : ir.types.Kind} (h : writtenType c ty = .item (WrittenTypes.kindBase k)) :
    kindOfType ty = some k := by
  obtain ⟨h1, h2⟩ := item_of h
  unfold kindOfType
  rw [ite_eq_left h1]
  generalize ty.base = E at h2
  cases E <;> cases k <;> simp only [writtenBase, WrittenTypes.kindBase, Meaning.Base.scalar.injEq,
    reduceCtorEq] at h2 <;> rfl

theorem measure_of {E : Base} {m : Meaning.MeasureType} (h : writtenBase c E = .measure m) :
    ∃ m', E = .Measure m' ∧ writtenMeasure c m' = m := by
  cases E <;> simp only [writtenBase, Meaning.Base.measure.injEq, reduceCtorEq] at h
  exact ⟨_, rfl, h⟩

theorem inst_of {E : Base} {ds : Finset Nat} (h : writtenBase c E = .inst ds) :
    ∃ ds', E = .Instance ds' ∧ numbersOf ds'.val = ds := by
  cases E <;> simp only [writtenBase, Meaning.Base.inst.injEq, reduceCtorEq] at h
  exact ⟨_, rfl, h⟩

theorem index_of {E : Base} {ds : Finset Nat} {parts : List Meaning.KeyPart} {n : Nat}
    (h : writtenBase c E = .index ds parts n) : ∃ x, E = .Index x ∧ numbersOf x.definitions.val = ds ∧
      x.key.val.map writtenPart = parts ∧ x.length.val = n := by
  cases E <;> simp only [writtenBase, Meaning.Base.index.injEq, reduceCtorEq] at h
  exact ⟨_, rfl, h⟩

theorem part_injective : Function.Injective writtenPart := by
  rintro ⟨a, r⟩ ⟨b, s⟩ h
  simp only [writtenPart, Meaning.KeyPart.mk.injEq] at h
  obtain ⟨h, rfl⟩ := h
  have : a = b := by
    cases a <;> cases b <;> simp only [writtenKey, Meaning.KeyKind.scalar.injEq,
      Meaning.KeyKind.family.injEq, reduceCtorEq] at h <;> first | rfl | rw [UScalar.eq_of_val_eq h]
  rw [this]

theorem none_of {o : Owned} (h : writtenOrigin c o = .none) : o = .None := by
  cases o <;> first | rfl | cases h

theorem several_of {o : Owned} (h : writtenOrigin c o = .several) : o = .Several := by
  cases o <;> first | rfl | cases h

theorem subset_of {a b : List Usize} (h : numbersOf a ⊆ numbersOf b) : ∀ d ∈ a, d ∈ b :=
  fun _ hd => WrittenTypes.mem_numbers.mp (h (WrittenTypes.mem_numbers.mpr hd))

theorem measure_fits_of {a b : MeasureType} (h : (writtenMeasure c a).Fits (writtenMeasure c b)) :
    MeasureFits a b := by
  have := Valid.base_fits_of (c := c) (a := .Measure a) (b := .Measure b) (.measure h)
  cases this with
  | measure h => exact h

theorem subtype_same {ty ty' : Ty} (h : writtenType c ty = writtenType c ty') : Subtype ty ty' :=
  Valid.subtype_of (c := c) (h ▸ WrittenTypes.type_refl _)

/-- The bases of types that fit. -/
theorem fits_base {a b : Meaning.Ty} (h : a.Fits b) : a.base.Fits b.base := by
  cases h with
  | item h => exact h
  | list h => exact h

theorem fits_item {ty : Ty} {E : Meaning.Base} (h : (writtenType c ty).Fits (.item E)) :
    ty.list = none ∧ (writtenBase c ty.base).Fits E := by
  generalize hT : writtenType c ty = T at h
  cases h with
  | item h =>
    obtain ⟨h1, rfl⟩ := item_of hT
    exact ⟨h1, h⟩

/-- What fits an index is one. -/
theorem fits_index {E : Base} {ds : Finset Nat} {parts : List Meaning.KeyPart} {n : Nat}
    (h : (writtenBase c E).Fits (.index ds parts n)) : ∃ x, E = .Index x ∧
      numbersOf x.definitions.val ⊆ ds ∧ x.key.val.map writtenPart = parts ∧ x.length.val ≤ n := by
  generalize hT : writtenBase c E = T at h
  cases h with
  | same =>
    obtain ⟨x, h1, rfl, h3, h4⟩ := index_of hT
    exact ⟨x, h1, Finset.Subset.refl _, h3, h4.le⟩
  | index hs hn =>
    obtain ⟨x, h1, rfl, h3, rfl⟩ := index_of hT
    exact ⟨x, h1, hs, h3, hn⟩

/-- A type fits it with the origins that mention a variable made several. -/
theorem escape_fits (k : Nat) (E : Meaning.Base) :
    E.Fits (E.mapOrigin (Meaning.Origin.escape k)) := by
  have ho : ∀ o : Meaning.Origin, o.Fits (Meaning.Origin.escape k o) := by
    intro o
    cases o with
    | one π ds =>
      simp only [Meaning.Origin.escape]
      split
      · exact .several
      · exact WrittenTypes.origin_refl _
    | _ => exact WrittenTypes.origin_refl _
  have hm : ∀ m : Meaning.MeasureType,
      m.Fits { m with origin := Meaning.Origin.escape k m.origin } :=
    fun m => ⟨rfl, fun _ h => h, ho _⟩
  cases E with
  | measure m => exact .measure (hm m)
  | range R =>
    cases R with
    | measure m => exact .range (hm m)
    | scalar => exact .same
  | _ => exact .same

/-! ## Operands -/

theorem shown_entry {s a : Usize} {h : Hyp} (hs : Shown p P c s a h) {ds : Finset Nat}
    {parts : List Meaning.KeyPart} (hk : h.ty = .item (.index ds parts 1)) :
    HasEntry p a fun x => numbersOf x.definitions.val ⊆ ds ∧ x.key.val.map writtenPart = parts := by
  obtain ⟨n, hn, -, -, -, hf⟩ := hs.node
  rw [hk] at hf
  obtain ⟨h1, h2⟩ := fits_item hf
  obtain ⟨x, h3, h4, h5, h6⟩ := fits_index h2
  exact ⟨n, x, hn, ⟨h1, h3⟩, h6, h4, h5⟩

theorem has_measure {a : Usize} {Q Q' : MeasureType → Prop} (h : HasMeasure p a Q)
    (hq : ∀ m, Q m → Q' m) : HasMeasure p a Q' := by
  obtain ⟨n, m, h1, h2, h3⟩ := h
  exact ⟨n, m, h1, h2, hq m h3⟩

/-- The kind of a scalar that has an order. -/
theorem ordered_of {k : Meaning.Kind} (h : k.Ordered) : ∃ j : ir.types.Kind, Ordered j ∧
    Meaning.Base.scalar k = WrittenTypes.kindBase j := by
  cases k with
  | number => exact ⟨.Number, by simp [Ordered], rfl⟩
  | ratio => exact ⟨.Ratio, by simp [Ordered], rfl⟩
  | text => exact absurd rfl h
  | date => exact ⟨.Date, by simp [Ordered], rfl⟩
  | time => exact ⟨.Time, by simp [Ordered], rfl⟩

theorem amount_of (k : Meaning.Amount) : Meaning.Base.scalar k.kind =
    WrittenTypes.kindBase (amountKind (writtenAmount k)) := by
  cases k <;> rfl

/-- What a rule of list operators says of the types, as it is written. -/
theorem each_operator {S : Meaning.Signature} {R : Meaning.Ranking} {e : Usize}
    {node : Node} {Γ : Meaning.Scope} {T : Meaning.Term} {parts : List Hyp} {body : Option Hyp}
    {literals : List Valid.LiteralUse} (h : NodeAt p P S R e node Γ T parts body literals) {a : Each}
    (ht : node.term = .Each a) {list : Node}
    {hl : Hyp} (hp : parts.head? = some hl) {E : Meaning.Base} {n : Nat} (hE : hl.ty = .list E n)
    (hlf : (writtenType (WrittenTypes.countOf p Γ) list.ty).Fits (.list E n)) {b : Hyp}
    (hb : body = some b) (hbs : Shown p P (WrittenTypes.countOf p Γ) a.scope a.body b) :
    OperatorTyped p a.operator list.ty a.body node.ty := by
  have hf := WrittenTypes.form_at h.term h.found
  rw [ht] at hf
  have hr := h.rule
  have hops := h.operands
  rw [ht] at hops
  have hlen : ∀ {E' : Meaning.Base} {m : Nat}, (writtenType (WrittenTypes.countOf p Γ) list.ty).Fits
      (.list E' m) → lengthOf list.ty ≤ m := by
    intro E' m hf
    generalize hT : writtenType (WrittenTypes.countOf p Γ) list.ty = T' at hf
    cases hf with
    | list _ hn => rw [(list_of hT).2.1]; exact hn
  generalize hτ : writtenType (WrittenTypes.countOf p Γ) node.ty = τ at hr
  subst hb
  cases hf with
  | @each _ op _ _ hop =>
    generalize ho : a.operator = o at hop
    cases hop with
    | map =>
      cases hr with
      | @map _ _ _ E₁ E' n₁ =>
        simp only [List.head?_cons, Option.some.injEq] at hp
        subst hp
        simp only [Meaning.Ty.list.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨h1, h2, h3⟩ := list_of hτ
        obtain ⟨nb, hnb, -, -, -, hfb⟩ := hbs.node
        obtain ⟨h4, h5⟩ := fits_item hfb
        refine ⟨nb, hnb, ⟨h4, h1, Valid.base_fits_of (c := WrittenTypes.countOf p Γ) ?_⟩, ?_⟩
        · rw [h3]
          exact WrittenTypes.base_trans h5 (escape_fits _ _)
        · rw [h2]
          exact hlen hlf
    | filter =>
      cases hr with
      | filter =>
        simp only [List.head?_cons, Option.some.injEq] at hp
        subst hp
        rw [← hE] at hlf
        exact ⟨Valid.subtype_of (c := WrittenTypes.countOf p Γ) (by rw [hτ]; exact hlf),
          Valid.shown_kind hbs (k := .Boolean) rfl⟩
    | sort =>
      cases hr with
      | sort _ hk =>
        simp only [List.head?_cons, Option.some.injEq] at hp
        subst hp
        rw [← hE] at hlf
        obtain ⟨j, hj, hj'⟩ := ordered_of hk
        exact ⟨Valid.subtype_of (c := WrittenTypes.countOf p Γ) (by rw [hτ]; exact hlf),
          .inl ⟨j, hj, Valid.shown_kind hbs (congrArg _ hj')⟩⟩
      | sortMeasure =>
        simp only [List.head?_cons, Option.some.injEq] at hp
        subst hp
        rw [← hE] at hlf
        exact ⟨Valid.subtype_of (c := WrittenTypes.countOf p Γ) (by rw [hτ]; exact hlf),
          .inr (has_measure (Valid.shown_measure hbs rfl) fun _ _ => trivial)⟩
    | @find y =>
      cases hr with
      | find =>
        obtain ⟨ny, hny, -, hty, -⟩ := h.element a y ht ho
        exact ⟨⟨ny, hny, subtype_same (c := WrittenTypes.countOf p Γ) (by rw [hty])⟩,
          Valid.shown_kind hbs (k := .Boolean) rfl⟩
    | junction =>
      cases hr with
      | quantifier => exact ⟨kind_of (k := .Boolean) hτ, Valid.shown_kind hbs (k := .Boolean) rfl⟩
    | @sum k =>
      cases hr with
      | sum => exact ⟨kind_of (hτ.trans (congrArg _ (amount_of k))),
          Valid.shown_kind hbs (congrArg _ (amount_of k))⟩
    | @product k =>
      cases hr with
      | product => exact ⟨kind_of (hτ.trans (congrArg _ (amount_of k))),
          Valid.shown_kind hbs (congrArg _ (amount_of k))⟩
    | unique =>
      cases hr with
      | unique =>
        obtain ⟨n, x, h1, h2, h3, -⟩ := shown_entry hbs rfl
        exact ⟨kind_of (k := .Boolean) hτ, n, x, h1, h2, h3, trivial⟩
    | index =>
      cases hr with
      | index =>
        simp only [List.head?_cons, Option.some.injEq] at hp
        subst hp
        simp only [Meaning.Ty.list.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨h1, h2⟩ := item_of hτ
        obtain ⟨x, hx, hds, hkey, hn⟩ := index_of h2
        obtain ⟨n, y, h3, h4, h5, h6, h7⟩ := shown_entry hbs rfl
        refine ⟨x, ⟨h1, hx⟩, by rw [hn]; exact hlen hlf, n, y, h3, h4, h5, subset_of (by rw [hds]; exact h6), ?_⟩
        exact List.map_injective_iff.mpr part_injective (h7.trans hkey.symm)
  | @loose _ F _ _ ho =>
    rw [ho]
    cases hr with
    | total _ howner =>
      cases howner
      obtain ⟨h1, h2⟩ := item_of hτ
      obtain ⟨m, hm, hmw⟩ := measure_of h2
      have hF : m.family = F := UScalar.eq_of_val_eq (congrArg (·.family) hmw)
      refine ⟨m, ⟨h1, hm⟩, hF, .inr ⟨?_, has_measure (Valid.shown_measure hbs rfl) fun n hn =>
        measure_fits_of (by rw [hmw]; exact hn)⟩⟩
      exact none_of (congrArg (·.origin) hmw)
    | looseTotal =>
      obtain ⟨h1, h2⟩ := item_of hτ
      obtain ⟨m, hm, hmw⟩ := measure_of h2
      have hF : m.family = F := UScalar.eq_of_val_eq (congrArg (·.family) hmw)
      refine ⟨m, ⟨h1, hm⟩, hF, .inl ⟨?_, has_measure (Valid.shown_measure hbs rfl) fun n hn =>
        (measure_fits_of (c := WrittenTypes.countOf p Γ) (a := n) (b := m) ?_).1⟩⟩
      · exact several_of (congrArg (·.origin) hmw)
      · rw [hmw]
        exact ⟨hn.family, hn.units, .several⟩
  | @total _ F o ω _ _ ho hω =>
    rw [ho]
    cases hr with
    | total _ howner =>
      obtain ⟨h1, h2⟩ := item_of hτ
      obtain ⟨m, hm, hmw⟩ := measure_of h2
      have hF : m.family = F := UScalar.eq_of_val_eq (congrArg (·.family) hmw)
      simp only [Valid.operandsOf, ho] at hops
      cases hops with
      | cons _ hops =>
        refine ⟨m, ⟨h1, hm⟩, hF, Valid.origin_of howner hops
          (.inl (congrArg (·.origin) hmw)) h.ownApart, has_measure (Valid.shown_measure hbs rfl)
          fun n hn => measure_fits_of (by rw [hmw]; exact hn)⟩

/-! ## Fields -/

theorem nth_of {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B} (h : List.Forall₂ R xs ys)
    {i : Nat} {y : B} (hy : ys[i]? = some y) : ∃ x, xs[i]? = some x ∧ R x y := by
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp h
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hy
  exact ⟨_, List.getElem?_eq_getElem (by omega), hget i (by omega) hl⟩

theorem field_none {definition : Definition} {D : Meaning.Definition}
    (hD : WrittenDefinition p definition D) {label : Usize} (h : fieldOf definition label = none) :
    D.field label.val = none := by
  unfold fieldOf fields at h
  rw [List.find?_eq_none] at h
  have h1 : D.parameters.findIdx? (·.label = label.val) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro q hq
    obtain ⟨x, hx, hw⟩ := WrittenTypes.forall_mem hD.parameters hq
    have := h (x.label, x.declared, x.term) (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
    simp only [decide_eq_true_eq] at this
    simp only [decide_eq_false_iff_not, ← hw.label]
    exact fun hl => this (UScalar.eq_of_val_eq hl)
  have h2 : D.results.findIdx? (·.label = label.val) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro q hq
    obtain ⟨o, ho, hw, -⟩ := WrittenTypes.forall_mem hD.results hq
    have := h (o.label, o.declared, o.body) (List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩))
    simp only [decide_eq_true_eq] at this
    simp only [decide_eq_false_iff_not, ← hw]
    exact fun hl => this (UScalar.eq_of_val_eq hl)
  unfold Meaning.Definition.field
  rw [h1, h2]
  rfl

/-- The field of the meaning with a label is that which is written. -/
theorem field_found {S : Meaning.Signature} (hS : WrittenSignature p S) {d : Usize}
    {definition : Definition} (hd : p.definitions.val[d.val]? = some definition)
    {D : Meaning.Definition} (hD : P.definitions[d.val]? = some D)
    (hw : WrittenDefinition p definition D) {label : Usize} {T : Meaning.Ty}
    (hT : Meaning.FieldType P S d.val label.val T) : ∃ f, fieldOf definition label = some f ∧
      T = writtenType definition.parameters.val.length f.2.1 := by
  cases hf : fieldOf definition label with
  | none =>
    have := field_none hw hf
    cases hT with
    | parameter h1 h2 => rw [hD] at h1; obtain rfl := Option.some.inj h1; rw [this] at h2; cases h2
    | result h1 h2 => rw [hD] at h1; obtain rfl := Option.some.inj h1; rw [this] at h2; cases h2
  | some f =>
    refine ⟨f, rfl, ?_⟩
    rcases WrittenTypes.written_label hw hf with ⟨x, q, hx, rfl, hfield⟩ | ⟨r, o, hx, rfl, hfield⟩
    · cases hT with
      | parameter h1 h2 =>
        rw [hD] at h1
        obtain rfl := Option.some.inj h1
        rw [hfield] at h2
        simp only [Option.some.injEq, Meaning.Term.parameter.injEq] at h2
        rw [← h2]
        exact hS.parameter _ _ _ _ hd hx
      | result h1 h2 =>
        rw [hD] at h1
        obtain rfl := Option.some.inj h1
        rw [hfield] at h2
        cases h2
    · cases hT with
      | parameter h1 h2 =>
        rw [hD] at h1
        obtain rfl := Option.some.inj h1
        rw [hfield] at h2
        cases h2
      | result h1 h2 =>
        rw [hD] at h1
        obtain rfl := Option.some.inj h1
        rw [hfield] at h2
        simp only [Option.some.injEq, Meaning.Term.result.injEq] at h2
        rw [← h2]
        exact hS.result _ _ _ _ hd hx

/-- The converse of `WrittenTypes.joined_labels`. -/
theorem joined_of {definition : Definition} {D : Meaning.Definition}
    (hD : WrittenDefinition p definition D) {π : Path} {labels : List Nat}
    (h : D.labelsTo (writtenRoot definition.parameters.val.length π.root) = some labels) :
    ∃ after, joined definition π = some after ∧
      after.map (·.val) = labels ++ π.labels.val.map (·.val) := by
  unfold joined
  cases hr : π.root with
  | Own =>
    rw [hr] at h
    obtain rfl := Option.some.inj h
    exact ⟨_, rfl, rfl⟩
  | Variable k =>
    rw [hr] at h
    cases h
  | Field l =>
    rw [hr] at h
    simp only [writtenRoot] at h
    unfold fields
    by_cases hl : l.val < definition.parameters.val.length
    · rw [ite_eq_left hl] at h
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x, hx, hw⟩ := nth_of hD.parameters hq
      refine ⟨x.label :: π.labels.val, ?_, by simp [hw.label]⟩
      simp only
      rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map, hx]
      rfl
    · rw [ite_eq_right hl] at h
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x, hx, hw, -⟩ := nth_of hD.results hq
      refine ⟨x.label :: π.labels.val, ?_, by simp [hw]⟩
      simp only
      rw [List.getElem?_append_right (by simpa using hl), List.getElem?_map, List.length_map, hx]
      rfl

theorem vals_injective : Function.Injective (List.map (fun u : Usize => u.val)) :=
  List.map_injective_iff.mpr fun _ _ h => UScalar.eq_of_val_eq h

/-- The converse of `WrittenTypes.lift_origin`. -/
theorem lift_origin_of {definition : Definition} {D : Meaning.Definition}
    (hD : WrittenDefinition p definition D) {a : Usize} {t : Meaning.Term}
    (hw : WrittenTerm p c a t) (hn : Valid.OwnApart p)
    (ha : ∀ n x, p.terms.val[a.val]? = some n → n.term ≠ .Parameter x) {inner owned : Owned}
    (h : ((writtenOrigin definition.parameters.val.length inner).lift D t.path).Fits
      (writtenOrigin c owned)) : LiftOwned p a definition inner owned := by
  cases inner with
  | None =>
    generalize ho : writtenOrigin c owned = o at h
    cases h with
    | none => rw [none_of ho]; exact .none
    | several => rw [several_of ho]; exact .several
  | Several =>
    generalize ho : writtenOrigin c owned = o at h
    cases h with
    | several => rw [several_of ho]; exact .several
  | By π =>
    simp only [LiftOwned]
    cases owned with
    | Several => exact .inl rfl
    | None =>
      simp only [writtenOrigin, Meaning.Origin.lift] at h
      split at h <;> cases h
    | By π' =>
      right
      simp only [writtenOrigin, Meaning.Origin.lift] at h
      split at h
      · next ρ labels hρ hlabels =>
        generalize hπ : writtenPath c π' = π'' at h
        cases h with
        | one hds =>
          simp only [writtenPath, Meaning.Path.mk.injEq] at hπ
          obtain ⟨hroot, hl⟩ := hπ
          obtain ⟨after, h1, h2⟩ := joined_of hD hlabels
          obtain ⟨before, h3, h4⟩ := Valid.spells_of (root := π'.root) (labels := ρ.labels) hw hn ha
            (by rw [hρ, hroot])
          refine ⟨π', before, after, rfl, subset_of hds, h1, ?_, h4⟩
          refine vals_injective ?_
          rw [hl, List.map_append, h2, h3]
          simp
      · cases h

theorem list_fits_of {E : Meaning.Base} {l : Option Usize} {T' : Ty}
    (h : (match l with
      | none => Meaning.Ty.item E
      | some n => Meaning.Ty.list E n.val).Fits (writtenType c T')) :
    ListFits l T'.list ∧ E.Fits (writtenBase c T'.base) := by
  generalize hT : writtenType c T' = T at h
  cases l with
  | none =>
    simp only at h
    cases h with
    | item h =>
      obtain ⟨h1, rfl⟩ := item_of hT
      rw [h1]
      exact ⟨trivial, h⟩
  | some n =>
    simp only at h
    cases h with
    | list h hle =>
      obtain ⟨h1, h2, rfl⟩ := list_of hT
      refine ⟨?_, h⟩
      cases hl : T'.list with
      | none => exact absurd hl h1
      | some m =>
        unfold lengthOf at h2
        rw [hl] at h2
        subst h2
        exact hle

/-- The converse of `WrittenTypes.rest_lift`. -/
theorem rest_lift_of {c' : Nat} {D : Meaning.Definition} {π : Option Meaning.Path} {E E' : Base}
    (h : ((writtenBase c' E).lift D π).Fits (writtenBase c E')) (hm : ∀ m, E ≠ .Measure m)
    (hr : ∀ m, E ≠ .Range (.Measure m)) : BaseFits E E' ∧ ∀ d, E' ≠ .Row d := by
  have free : (writtenBase c' E).lift D π = writtenBase c E → (∀ d, E ≠ .Row d) →
      BaseFits E E' ∧ ∀ d, E' ≠ .Row d := by
    intro he hne
    rw [he] at h
    have hb := Valid.base_fits_of h
    refine ⟨hb, ?_⟩
    rintro d rfl
    cases hb with
    | row => exact hne _ rfl
  cases E with
  | Measure m => exact absurd rfl (hm m)
  | Row d =>
    generalize hT : writtenBase c E' = T at h
    simp only [writtenBase, Meaning.Base.lift] at h
    have : ∃ ds, T = .inst ds ∧ d.val ∈ ds := by
      cases h with
      | same => exact ⟨_, rfl, by simp⟩
      | inst hs => exact ⟨_, rfl, hs (by simp)⟩
    obtain ⟨ds, rfl, hd⟩ := this
    obtain ⟨ds', rfl, rfl⟩ := inst_of hT
    exact ⟨.rowInstance (WrittenTypes.mem_numbers.mp hd), fun _ => nofun⟩
  | Range x =>
    cases x with
    | Measure m => exact absurd rfl (hr m)
    | _ => exact free rfl fun _ => nofun
  | _ => exact free rfl fun _ => nofun

/-- The converse of `WrittenTypes.lift_fits`. -/
theorem lift_fits_of {definition : Definition} {D : Meaning.Definition}
    (hD : WrittenDefinition p definition D) {a : Usize} {t : Meaning.Term}
    (hw : WrittenTerm p c a t) (hn : Valid.OwnApart p)
    (ha : ∀ n x, p.terms.val[a.val]? = some n → n.term ≠ .Parameter x) {T T' : Ty}
    (h : ((writtenType definition.parameters.val.length T).lift D t.path).Fits (writtenType c T')) :
    LiftFits p a definition T T' := by
  rw [WrittenTypes.lift_type] at h
  obtain ⟨hl, hb⟩ := list_fits_of h
  unfold LiftFits
  split
  · next m hm =>
    refine ⟨hl, ?_⟩
    rw [hm] at hb
    generalize hE : writtenBase c T'.base = E at hb
    simp only [writtenBase, Meaning.Base.lift, Meaning.Base.mapOrigin] at hb
    have : ∃ m', E = .measure m' ∧ Meaning.MeasureType.Fits
        { writtenMeasure definition.parameters.val.length m with
          origin := (writtenMeasure definition.parameters.val.length m).origin.lift D t.path } m' := by
      cases hb with
      | same => exact ⟨_, rfl, WrittenTypes.measure_refl _⟩
      | measure h => exact ⟨_, rfl, h⟩
    obtain ⟨_, rfl, hf⟩ := this
    obtain ⟨m', hm', rfl⟩ := measure_of hE
    exact ⟨m', hm', ⟨UScalar.eq_of_val_eq hf.family, subset_of hf.units⟩,
      lift_origin_of hD hw hn ha hf.origin⟩
  · next m hm =>
    refine ⟨hl, ?_⟩
    rw [hm] at hb
    generalize hE : writtenBase c T'.base = E at hb
    simp only [writtenBase, writtenEnd, Meaning.Base.lift, Meaning.Base.mapOrigin] at hb
    have : ∃ m', E = .range (.measure m') ∧ Meaning.MeasureType.Fits
        { writtenMeasure definition.parameters.val.length m with
          origin := (writtenMeasure definition.parameters.val.length m).origin.lift D t.path } m' := by
      cases hb with
      | same => exact ⟨_, rfl, WrittenTypes.measure_refl _⟩
      | range h => exact ⟨_, rfl, h⟩
    obtain ⟨mw, rfl, hf⟩ := this
    have : ∃ m', T'.base = .Range (.Measure m') ∧ writtenMeasure c m' = mw := by
      generalize T'.base = B at hE
      cases B <;> simp only [writtenBase, Meaning.Base.range.injEq, reduceCtorEq] at hE
      next x => cases x <;> simp only [writtenEnd, Meaning.EndType.measure.injEq, reduceCtorEq] at hE
                exact ⟨_, rfl, hE⟩
    obtain ⟨m', hm', rfl⟩ := this
    exact ⟨m', hm', ⟨UScalar.eq_of_val_eq hf.family, subset_of hf.units⟩,
      lift_origin_of hD hw hn ha hf.origin⟩
  · next h1 h2 =>
    obtain ⟨h3, h4⟩ := rest_lift_of hb h1 h2
    exact ⟨⟨hl, h3⟩, h4⟩

/-- A definition of the meaning is written. -/
theorem definition_of (hP : WrittenProgram p P) {d : Nat} {D : Meaning.Definition}
    (hD : P.definitions[d]? = some D) : ∃ definition, p.definitions.val[d]? = some definition ∧
      WrittenDefinition p definition D := nth_of hP.definitions hD

/-- What a projection reads has a type that fits. -/
theorem field_fits {S : Meaning.Signature} (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    (hn : Valid.OwnApart p) {a label d : Usize} {t : Meaning.Term} (hw : WrittenTerm p c a t)
    (ha : ∀ n x, p.terms.val[a.val]? = some n → n.term ≠ .Parameter x) {ty : Ty}
    (h : Meaning.FieldFits P S d.val label.val t (writtenType c ty)) :
    ∃ definition f, p.definitions.val[d.val]? = some definition ∧ fieldOf definition label = some f ∧
      LiftFits p a definition f.2.1 ty := by
  obtain ⟨D, T', hD, hT', hf⟩ := h
  obtain ⟨definition, hd, hwd⟩ := definition_of hP hD
  obtain ⟨f, h1, rfl⟩ := field_found hS hd hD hwd hT'
  exact ⟨definition, f, hd, h1, lift_fits_of hwd hw hn ha hf⟩

end Lemma.Proofs.ValidRowsLists

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program

variable {p : Program} {P : Meaning.Program} {S : Meaning.Signature} {R : Meaning.Ranking} {e : Usize}
  {node : Node} {Γ : Meaning.Scope} {T : Meaning.Term} {parts : List Hyp} {body : Option Hyp}
  {literals : List LiteralUse}

/-- A list operator. The converse of `WrittenTypes.each_typed` and `total_typed`. The variables of the
body are those of the scope, written the same, and one of the type that the rule binds. -/
theorem typed_each (h : NodeAt p P S R e node Γ T parts body literals) {a : Each}
    (ht : node.term = .Each a) : Typed p node := by
  obtain ⟨b, hb, hbs, hbscope, -, -⟩ := h.body a ht
  have hr := h.rule
  subst hb
  obtain ⟨t, E, E', n, hhead, hscope, -⟩ := rule_body hr
  have hops := h.operands
  rw [ht] at hops
  simp only [operandsOf] at hops
  cases hops with
  | @cons _ hl _ rest hshown _ =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨list, hlist, hll, hle, hlb⟩ := shown_list hshown rfl
    obtain ⟨list', hlist', -, -, -, hfits⟩ := hshown.node
    rw [hlist] at hlist'
    obtain rfl := Option.some.inj hlist'
    have hcount : WrittenTypes.countOf p b.scope = WrittenTypes.countOf p Γ := by
      rw [hscope]
      rfl
    have hvars := hbscope.binders
    rw [hcount, hscope] at hvars
    have houter := h.scope.binders
    have hvars' : Γ.binders ++ [.item E] = (variablesOf p a.scope).map fun v =>
        writtenType (WrittenTypes.countOf p Γ) v.declared := hvars
    unfold Typed
    rw [ht]
    refine ⟨list, hlist, hll, ?_, ?_, ValidRowsLists.each_operator h ht rfl rfl hfits rfl hbs⟩
    · intro k v w hv hw
      refine ValidRowsLists.subtype_same (c := WrittenTypes.countOf p Γ) ?_
      have h1 : Γ.binders[k]? = some (writtenType (WrittenTypes.countOf p Γ) v.declared) := by
        rw [houter, List.getElem?_map, hv]
        rfl
      have h2 : (Γ.binders ++ [.item E])[k]? =
          some (writtenType (WrittenTypes.countOf p Γ) w.declared) := by
        rw [hvars', List.getElem?_map, hw]
        rfl
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1, h1] at h2
      exact Option.some.inj h2
    · have hlen : (variablesOf p node.scope).length = Γ.binders.length := by
        rw [houter, List.length_map]
      have h1 : (Γ.binders ++ [.item E])[Γ.binders.length]? = some (.item E) := by simp
      rw [hvars', List.getElem?_map] at h1
      obtain ⟨w, hw, hwE⟩ := Option.map_eq_some_iff.mp h1
      obtain ⟨hw1, hw2⟩ := ValidRowsLists.item_of hwE
      exact ⟨w, by rw [hlen]; exact hw, hll, hw1,
        base_fits_of (c := WrittenTypes.countOf p Γ) (by rw [hw2]; exact hlb)⟩

/-- A projection. The converse of `WrittenTypes.project_typed`: the field with a label in a definition
is that of the meaning (`written_label`), and `lift` joins the labels that lead to the root of its path
to those that the operand spells. -/
theorem typed_project (h : NodeAt p P S R e node Γ T parts body literals) {a label : Usize}
    {ds : alloc.vec.Vec Usize} (ht : node.term = .Project a label ds) : Typed p node := by
  have hf := WrittenTypes.form_at h.term h.found
  rw [ht] at hf
  have hops := h.operands
  rw [ht] at hops
  have hr := h.rule
  have hproject := h.project a label ds ht
  unfold Typed
  rw [ht]
  simp only [operandsOf] at hops
  generalize hτ : writtenType (WrittenTypes.countOf p Γ) node.ty = τ at hr
  cases hf with
  | project hw =>
    cases hr with
    | @project _ _ dsN _ hfields =>
      subst hτ
      cases hops with
      | cons hs _ =>
        have hds : dsN = numbersOf ds.val := by
          rcases hproject _ (List.mem_singleton.mpr rfl) with h1 | ⟨d, -, h1⟩
          · simpa using h1
          · cases h1
        subst hds
        obtain ⟨n, hn, -, -, hown, hfit⟩ := hs.node
        obtain ⟨h1, h2⟩ := ValidRowsLists.fits_item hfit
        have ha : ∀ n' x, p.terms.val[a.val]? = some n' → n'.term ≠ .Parameter x := by
          intro n' x hn'
          rw [hn] at hn'
          obtain rfl := Option.some.inj hn'
          exact hown x
        refine ⟨⟨n, hn, h1, base_fits_of (c := WrittenTypes.countOf p Γ) (b := .Instance ds) h2⟩, ?_⟩
        intro d hd
        exact ValidRowsLists.field_fits h.written h.signature h.ownApart hw ha
          (hfields d.val (WrittenTypes.mem_numbers.mpr hd))
    | @projectRow _ _ dN _ hfield =>
      subst hτ
      cases hops with
      | cons hs _ =>
        obtain ⟨d, hds, hd⟩ : ∃ d : Usize, ds.val = [d] ∧ dN = d.val := by
          rcases hproject _ (List.mem_singleton.mpr rfl) with h1 | ⟨d, h1, h2⟩
          · cases h1
          · exact ⟨d, h1, by simpa using h2⟩
        subst hd
        obtain ⟨n, hn, -, -, hown, hfit⟩ := hs.node
        obtain ⟨h1, h2⟩ := ValidRowsLists.fits_item hfit
        have ha : ∀ n' x, p.terms.val[a.val]? = some n' → n'.term ≠ .Parameter x := by
          intro n' x hn'
          rw [hn] at hn'
          obtain rfl := Option.some.inj hn'
          exact hown x
        have hrow : BaseFits n.ty.base (.Row d) :=
          base_fits_of (c := WrittenTypes.countOf p Γ) (b := .Row d) h2
        refine ⟨⟨n, hn, h1, ?_⟩, ?_⟩
        · generalize n.ty.base = E at hrow
          cases hrow with
          | row => exact .rowInstance (by rw [hds]; simp)
        · intro d' hd'
          rw [hds, List.mem_singleton] at hd'
          subst hd'
          exact ValidRowsLists.field_fits h.written h.signature h.ownApart hw ha hfield

end Lemma.Proofs.Valid
