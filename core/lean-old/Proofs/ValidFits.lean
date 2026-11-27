import Proofs.ValidNodes

/-! Part 3a of `TreesValid`: the types of the generated program for those of the meaning: the converse of
`WrittenTypes.type_fits` and of `WrittenTypes.well_formed`. And the scopes of a node. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.ValidFits

open Specification Arranging ir.program WrittenTypes Valid

variable {p : Program} {P : Meaning.Program} {S : Meaning.Signature} {Γ : Meaning.Scope} {c : Nat}

/-! ## What fits a type of the meaning -/

theorem to_measure {A : Meaning.Base} {b : Meaning.MeasureType} (h : A.Fits (.measure b)) :
    ∃ a, A = .measure a ∧ a.Fits b := by
  cases h with
  | same => exact ⟨_, rfl, measure_refl b⟩
  | measure h => exact ⟨_, rfl, h⟩

theorem to_range {A : Meaning.Base} {x : Meaning.EndType} (h : A.Fits (.range x)) :
    A = .range x ∨ ∃ a b, A = .range (.measure a) ∧ x = .measure b ∧ a.Fits b := by
  cases h with
  | same => exact .inl rfl
  | range h => exact .inr ⟨_, _, rfl, rfl, h⟩

theorem to_boolean {A : Meaning.Base} (h : A.Fits .boolean) : A = .boolean := by
  cases h
  rfl

theorem to_scalar {A : Meaning.Base} {k : Meaning.Kind} (h : A.Fits (.scalar k)) :
    A = .scalar k := by
  cases h
  rfl

theorem to_kind {A : Meaning.Base} {k : ir.types.Kind} (h : A.Fits (kindBase k)) :
    A = kindBase k := by
  cases k
  · exact to_boolean h
  all_goals exact to_scalar h

theorem to_inst {A : Meaning.Base} {ds : Finset Nat} (h : A.Fits (.inst ds)) :
    (∃ es, A = .inst es ∧ es ⊆ ds) ∨ ∃ d, A = .row d ∧ d ∈ ds := by
  cases h with
  | same => exact .inl ⟨_, rfl, fun _ h => h⟩
  | inst h => exact .inl ⟨_, rfl, h⟩
  | row h => exact .inr ⟨_, rfl, h⟩

theorem to_row {A : Meaning.Base} {d : Nat} (h : A.Fits (.row d)) : A = .row d := by
  cases h
  rfl

theorem to_index {A : Meaning.Base} {ds : Finset Nat} {key : List Meaning.KeyPart} {n : Nat}
    (h : A.Fits (.index ds key n)) : ∃ es m, A = .index es key m ∧ es ⊆ ds ∧ m ≤ n := by
  cases h with
  | same => exact ⟨_, _, rfl, fun _ h => h, le_rfl⟩
  | index h h' => exact ⟨_, _, rfl, h, h'⟩

/-! ## What is written -/

theorem of_numbers {ms ns : List Usize} (h : numbersOf ms ⊆ numbersOf ns) : ∀ d ∈ ms, d ∈ ns :=
  fun _ hd => mem_numbers.mp (h (mem_numbers.mpr hd))

theorem root_one {a b : Root} (h : writtenRoot c a = writtenRoot c b) : a = b := by
  have hl : ∀ l : Usize, writtenRoot c (.Field l) ≠ .self ∧ ∀ k, writtenRoot c (.Field l) ≠ .binder k := by
    intro l
    simp only [writtenRoot]
    split <;> simp
  cases a with
  | Own =>
    cases b with
    | Own => rfl
    | Field l => exact absurd h.symm (hl l).1
    | Variable k => cases h
  | Field l =>
    cases b with
    | Own => exact absurd h (hl l).1
    | Field m =>
      simp only [writtenRoot] at h
      split at h <;> split at h <;> simp only [reduceCtorEq, Meaning.Root.parameter.injEq,
        Meaning.Root.result.injEq] at h <;> exact congrArg _ (UScalar.eq_of_val_eq (by omega))
    | Variable k => exact absurd h ((hl l).2 _)
  | Variable k =>
    cases b with
    | Own => cases h
    | Field l => exact absurd h.symm ((hl l).2 _)
    | Variable m =>
      simp only [writtenRoot, Meaning.Root.binder.injEq] at h
      rw [UScalar.eq_of_val_eq h]

theorem labels_one {ms ns : List Usize} (h : ms.map (·.val) = ns.map (·.val)) : ms = ns :=
  List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) h

theorem owned_one {o : Owned} {π : Meaning.Path} {ds : Finset Nat}
    (h : writtenOrigin c o = .one π ds) :
    ∃ path, o = .By path ∧ writtenPath c path = π ∧ numbersOf path.definitions.val = ds := by
  cases o with
  | By path =>
    simp only [writtenOrigin, Meaning.Origin.one.injEq] at h
    exact ⟨path, rfl, h.1, h.2⟩
  | _ => simp only [writtenOrigin, reduceCtorEq] at h

theorem owned_none {o : Owned} (h : writtenOrigin c o = .none) : o = .None := by
  cases o <;> simp only [writtenOrigin, reduceCtorEq] at h
  rfl

theorem owned_several {o : Owned} (h : writtenOrigin c o = .several) : o = .Several := by
  cases o <;> simp only [writtenOrigin, reduceCtorEq] at h
  rfl

theorem owned_fits_of {a b : Owned} (h : (writtenOrigin c a).Fits (writtenOrigin c b)) :
    OwnedFits a b := by
  generalize ha : writtenOrigin c a = A at h
  generalize hb : writtenOrigin c b = B at h
  cases h with
  | none =>
    rw [owned_none ha, owned_none hb]
    exact .none
  | several =>
    rw [owned_several hb]
    exact .several
  | one hs =>
    obtain ⟨π, rfl, hp, hd⟩ := owned_one ha
    obtain ⟨ρ, rfl, hp', hd'⟩ := owned_one hb
    rw [← hp'] at hp
    simp only [writtenPath, Meaning.Path.mk.injEq] at hp
    rw [← hd, ← hd'] at hs
    exact .by' ⟨root_one hp.1, labels_one hp.2, of_numbers hs⟩

theorem measure_fits_of {a b : MeasureType} (h : (writtenMeasure c a).Fits (writtenMeasure c b)) :
    MeasureFits a b :=
  ⟨⟨UScalar.eq_of_val_eq h.family, of_numbers h.units⟩, owned_fits_of h.origin⟩

theorem base_measure {E : Base} {m : Meaning.MeasureType} (h : writtenBase c E = .measure m) :
    ∃ n, E = .Measure n ∧ writtenMeasure c n = m := by
  cases E <;> simp only [writtenBase, reduceCtorEq, Meaning.Base.measure.injEq] at h
  exact ⟨_, rfl, h⟩

theorem base_range {E : Base} {x : Meaning.EndType} (h : writtenBase c E = .range x) :
    ∃ y, E = .Range y ∧ writtenEnd c y = x := by
  cases E <;> simp only [writtenBase, reduceCtorEq, Meaning.Base.range.injEq] at h
  exact ⟨_, rfl, h⟩

theorem end_measure {x : EndType} {m : Meaning.MeasureType} (h : writtenEnd c x = .measure m) :
    ∃ n, x = .Measure n ∧ writtenMeasure c n = m := by
  cases x <;> simp only [writtenEnd, reduceCtorEq, Meaning.EndType.measure.injEq] at h
  exact ⟨_, rfl, h⟩

theorem base_inst {E : Base} {ds : Finset Nat} (h : writtenBase c E = .inst ds) :
    ∃ es, E = .Instance es ∧ numbersOf es.val = ds := by
  cases E <;> simp only [writtenBase, reduceCtorEq, Meaning.Base.inst.injEq] at h
  exact ⟨_, rfl, h⟩

theorem base_row {E : Base} {d : Nat} (h : writtenBase c E = .row d) :
    ∃ e, E = .Row e ∧ e.val = d := by
  cases E <;> simp only [writtenBase, reduceCtorEq, Meaning.Base.row.injEq] at h
  exact ⟨_, rfl, h⟩

theorem base_index {E : Base} {ds : Finset Nat} {key : List Meaning.KeyPart} {n : Nat}
    (h : writtenBase c E = .index ds key n) : ∃ x, E = .Index x ∧
      numbersOf x.definitions.val = ds ∧ x.key.val.map writtenPart = key ∧ x.length.val = n := by
  cases E <;> simp only [writtenBase, reduceCtorEq, Meaning.Base.index.injEq] at h
  exact ⟨_, rfl, h⟩

theorem base_kind_of {E : Base} {k : ir.types.Kind} (h : writtenBase c E = kindBase k) :
    baseKind E = some k := by
  cases E <;> cases k <;> simp only [writtenBase, kindBase, reduceCtorEq,
    Meaning.Base.scalar.injEq] at h <;> rfl

theorem key_kind_one {a b : KeyKind} (h : writtenKey a = writtenKey b) : a = b := by
  cases a <;> cases b <;> simp only [writtenKey, reduceCtorEq, Meaning.KeyKind.scalar.injEq,
    Meaning.KeyKind.family.injEq] at h <;>
    first
      | rfl
      | exact congrArg _ (UScalar.eq_of_val_eq h)

theorem part_one {a b : KeyPart} (h : writtenPart a = writtenPart b) : a = b := by
  obtain ⟨k, r⟩ := a
  obtain ⟨l, s⟩ := b
  simp only [writtenPart, Meaning.KeyPart.mk.injEq] at h
  rw [key_kind_one h.1, h.2]

theorem key_one {ms ns : List KeyPart} (h : ms.map writtenPart = ns.map writtenPart) : ms = ns :=
  List.map_injective_iff.mpr (fun _ _ => part_one) h

theorem base_one {a b : Base} (h : baseKind a = baseKind b) (hk : baseKind a ≠ none) : a = b := by
  cases a <;> cases b <;> simp [baseKind] at h hk <;> rfl

/-- A type that fits one that is not of lists, or of lists. -/
theorem item_of {T : Ty} {E : Meaning.Base} (h : (writtenType c T).Fits (.item E)) :
    T.list = none ∧ (writtenBase c T.base).Fits E := by
  by_cases hl : T.list = none
  · rw [item_type hl] at h
    cases h with
    | item h => exact ⟨hl, h⟩
  · rw [list_type hl] at h
    cases h

theorem lists_of {T : Ty} {E : Meaning.Base} {n : Nat} (h : (writtenType c T).Fits (.list E n)) :
    T.list ≠ none ∧ lengthOf T ≤ n ∧ (writtenBase c T.base).Fits E := by
  by_cases hl : T.list = none
  · rw [item_type hl] at h
    cases h
  · rw [list_type hl] at h
    cases h with
    | list h hn => exact ⟨hl, hn, h⟩

theorem item_eq {T : Ty} {E : Meaning.Base} (h : writtenType c T = .item E) :
    T.list = none ∧ writtenBase c T.base = E := by
  by_cases hl : T.list = none
  · rw [item_type hl, Meaning.Ty.item.injEq] at h
    exact ⟨hl, h⟩
  · rw [list_type hl] at h
    cases h

theorem list_eq {T : Ty} {E : Meaning.Base} {n : Nat} (h : writtenType c T = .list E n) :
    T.list ≠ none ∧ lengthOf T = n ∧ writtenBase c T.base = E := by
  by_cases hl : T.list = none
  · rw [item_type hl] at h
    cases h
  · rw [list_type hl, Meaning.Ty.list.injEq] at h
    exact ⟨hl, h.2, h.1⟩

theorem kind_of {T : Ty} {k : ir.types.Kind} (h : writtenType c T = .item (kindBase k)) :
    kindOfType T = some k := by
  obtain ⟨hl, hb⟩ := item_eq h
  rw [kindOfType, ite_eq_left hl]
  exact base_kind_of hb

theorem kind_fits {T : Ty} {k : ir.types.Kind} (h : (writtenType c T).Fits (.item (kindBase k))) :
    kindOfType T = some k := by
  obtain ⟨hl, hb⟩ := item_of h
  rw [kindOfType, ite_eq_left hl]
  exact base_kind_of (to_kind hb)

theorem measure_of {T : Ty} {m : Meaning.MeasureType} (h : writtenType c T = .item (.measure m)) :
    ∃ n, IsMeasure T n ∧ writtenMeasure c n = m := by
  obtain ⟨hl, hb⟩ := item_eq h
  obtain ⟨n, hn, hm⟩ := base_measure hb
  exact ⟨n, ⟨hl, hn⟩, hm⟩

theorem range_of {T : Ty} {x : Meaning.EndType} (h : writtenType c T = .item (.range x)) :
    ∃ y, IsRange T y ∧ writtenEnd c y = x := by
  obtain ⟨hl, hb⟩ := item_eq h
  obtain ⟨n, hn, hm⟩ := base_range hb
  exact ⟨n, ⟨hl, hn⟩, hm⟩

/-! ## Scopes -/

theorem scope_definition {s : Usize} (h : ScopeAs p s Γ) :
    (definitionIn p s).map (·.val) = Γ.definition := by
  obtain ⟨scope, hs, hd, -⟩ := h.scope
  unfold Specification.definitionIn
  simp only [hs, Option.bind_eq_bind, Option.bind_some]
  cases hd' : definitionOf scope with
  | none => simp [hd, hd']
  | some d =>
    have h1 : Γ.definition = some d.val := by rw [hd, hd']; rfl
    simp [h.inside _ h1, h1]

theorem scope_in {s : Usize} (h : ScopeAs p s Γ) {f : Nat} (hf : Γ.definition = some f) :
    ∃ d definition, d.val = f ∧ definitionIn p s = some d ∧
      p.definitions.val[f]? = some definition ∧ scopeDefinition p s = some definition ∧
      WrittenTypes.countOf p Γ = definition.parameters.val.length := by
  obtain ⟨scope, hs, hd, -⟩ := h.scope
  have hd' := scope_definition h
  rw [hf] at hd'
  obtain ⟨d, hd1, hd2⟩ := Option.map_eq_some_iff.mp hd'
  have hg := List.getElem?_eq_getElem (h.inside f hf)
  refine ⟨d, _, hd2, hd1, hg, ?_, ?_⟩
  · rw [hf] at hd
    obtain ⟨d', hd3, hd4⟩ := Option.map_eq_some_iff.mp hd.symm
    unfold scopeDefinition
    simp only [hs, Option.bind_eq_bind, Option.bind_some, hd3, hd4, hg]
  · simp only [WrittenTypes.countOf, hf, Option.bind_some, hg]

theorem scope_variables {s : Usize} (h : ScopeAs p s Γ) :
    Γ.binders.length = (variablesOf p s).length := by
  rw [h.binders, List.length_map]

/-- The definition of the meaning that a definition is written for. -/
theorem definition_for (hP : WrittenProgram p P) {f : Nat} {D : Meaning.Definition}
    (h : P.definitions[f]? = some D) : ∃ definition, p.definitions.val[f]? = some definition ∧
      WrittenDefinition p definition D := by
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hP.definitions
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨_, List.getElem?_eq_getElem (by omega), hget f (by omega) hl⟩

theorem root_of (hP : WrittenProgram p P) {s : Usize} (h : ScopeAs p s Γ) {root : Root}
    (hr : Meaning.RootIn P Γ (writtenRoot (WrittenTypes.countOf p Γ) root)) : RootIn p s root := by
  cases root with
  | Own =>
    simp only [writtenRoot, Meaning.RootIn] at hr
    simp only [RootIn]
    rw [← scope_definition h] at hr
    simpa using hr
  | Field l =>
    simp only [RootIn, fieldsIn]
    have hf : ∃ f D, Γ.definition = some f ∧ P.definitions[f]? = some D ∧
        (l.val < WrittenTypes.countOf p Γ ∧ l.val < D.parameters.length ∨
          WrittenTypes.countOf p Γ ≤ l.val ∧ l.val - WrittenTypes.countOf p Γ < D.results.length) := by
      simp only [writtenRoot] at hr
      split at hr
      · next hl =>
        obtain ⟨f, D, h1, h2, h3⟩ := hr
        exact ⟨f, D, h1, h2, .inl ⟨hl, h3⟩⟩
      · next hl =>
        obtain ⟨f, D, h1, h2, h3⟩ := hr
        exact ⟨f, D, h1, h2, .inr ⟨by omega, h3⟩⟩
    obtain ⟨f, D, h1, h2, h3⟩ := hf
    obtain ⟨d, definition, rfl, hd, hdef, -, hc⟩ := scope_in h h1
    obtain ⟨definition', hdef', hw⟩ := definition_for hP h2
    rw [hdef] at hdef'
    obtain rfl := Option.some.inj hdef'
    have h4 := hw.parameters.length_eq
    have h5 := hw.results.length_eq
    simp only [hd, hdef, fields, List.length_append, List.length_map]
    omega
  | Variable k =>
    simp only [writtenRoot, Meaning.RootIn] at hr
    simp only [RootIn]
    rwa [← scope_variables h]

/-! ## Units -/

theorem literal_unit_of (hP : WrittenProgram p P) {F u : Usize}
    (h : Meaning.IsLiteralUnit P F.val u.val) : IsLiteralUnit p F u := by
  obtain ⟨q, hq⟩ := h
  rcases unit_means hP F u with ⟨-, h1⟩ | ⟨unit, s, h1, h2, h3⟩
  · rw [hq] at h1
    cases h1
  · rw [hq] at h2
    obtain rfl := Option.some.inj h2
    generalize hs : unit.scale = scale at h3
    cases h3
    exact ⟨unit, _, h1, hs⟩

theorem unit_some_of (hP : WrittenProgram p P) {F u : Usize} (h : P.unit F.val u.val ≠ none) :
    unitOf p F u ≠ none := by
  rcases unit_means hP F u with ⟨-, h1⟩ | ⟨unit, s, h1, h2, h3⟩
  · exact absurd h1 h
  · rw [h1]
    simp

theorem declared_of (hP : WrittenProgram p P) {F u d : Usize}
    (h : Meaning.IsDeclarer P F.val u.val d.val) : ∃ unit ds, unitOf p F u = some unit ∧
      unit.scale = .Dynamic ds ∧ declarerOf ds.val d ≠ none ∧
      d.val < p.definitions.val.length := by
  obtain ⟨xs, hxs, x, hx, hd⟩ := h
  rcases unit_means hP F u with ⟨-, h1⟩ | ⟨unit, s, h1, h2, h3⟩
  · rw [hxs] at h1
    cases h1
  · rw [hxs] at h2
    obtain rfl := Option.some.inj h2
    generalize hs : unit.scale = scale at h3
    cases h3 with
    | dynamic hall =>
      obtain ⟨y, hy, hyx, definition, hdef, -⟩ := forall_mem hall hx
      have hyd : y.definition = d := UScalar.eq_of_val_eq (hyx.trans hd)
      refine ⟨unit, _, h1, hs, ?_, ?_⟩
      · unfold declarerOf
        rw [ne_eq, Option.map_eq_none_iff, List.find?_eq_none]
        intro hall
        exact absurd (hall y hy) (by simp [hyd])
      · rw [← hyd]
        exact (List.getElem?_eq_some_iff.mp hdef).1

/-- The number of a unit can be written, and that of its family. -/
theorem unit_in (hP : WrittenProgram p P) {F u : Nat} (h : P.unit F u ≠ none) :
    F < p.families.val.length ∧ ∃ v : Usize, v.val = u := by
  unfold Meaning.Program.unit at h
  cases hF : P.families[F]? with
  | none => simp [hF] at h
  | some units =>
    simp only [hF, Option.bind_eq_bind, Option.bind_some] at h
    have hlt := (List.getElem?_eq_some_iff.mp hF).1
    rw [families_length hP] at hlt
    obtain ⟨f, hf⟩ : ∃ f, p.families.val[F]? = some f := ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hP.families
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hF
    have hl := (hget F hlt h1).length_eq
    simp only [List.get_eq_getElem] at hl
    have hu : u < (P.families[F]).length := by
      rw [← not_le]
      exact fun hle => h (List.getElem?_eq_none hle)
    have hm := (p.families.val[F]).units.property
    have hle : u ≤ Usize.max := by omega
    exact ⟨hlt, Usize.ofNatCore u (by scalar_tac), by simp⟩

theorem family_of (hP : WrittenProgram p P) {m : Meaning.MeasureType} (h : Meaning.MeasureIn P Γ m) :
    m.family < p.families.val.length := by
  obtain ⟨u, hu⟩ := h.some
  exact (unit_in hP (h.units u hu)).1

theorem measure_in_of (hP : WrittenProgram p P) {s : Usize} (hs : ScopeAs p s Γ) {m : MeasureType}
    (h : Meaning.MeasureIn P Γ (writtenMeasure (WrittenTypes.countOf p Γ) m)) : MeasureIn p s m := by
  refine ⟨?_, fun u hu => unit_some_of hP (h.units _ (mem_numbers.mpr hu)), ?_⟩
  · intro hn
    have := h.some
    simp [writtenMeasure, hn, numbersOf] at this
  · have ho := h.origin
    unfold OwnedIn
    simp only [writtenMeasure] at ho
    have hl : (∃ u ∈ numbersOf m.units.val, Meaning.IsLiteralUnit P m.family.val u) →
        ∃ u ∈ m.units.val, IsLiteralUnit p m.family u := by
      rintro ⟨u, hu, hlit⟩
      obtain ⟨v, hv, rfl⟩ := mem_numbers'.mp hu
      exact ⟨v, hv, literal_unit_of hP hlit⟩
    cases hw : m.owned with
    | By path =>
      rw [hw] at ho
      obtain ⟨hr, hn, hd⟩ := ho
      refine ⟨root_of hP hs hr, ?_, fun d hd' => ?_⟩
      · intro h0
        simp [h0, numbersOf] at hn
      · obtain ⟨⟨u, hu⟩, hu'⟩ := hd d.val (mem_numbers.mpr hd')
        have hu0 : P.unit m.family.val u ≠ none := by
          obtain ⟨xs, hxs, -⟩ := hu
          rw [hxs]
          simp
        obtain ⟨-, v, rfl⟩ := unit_in hP hu0
        obtain ⟨unit, ds, h1, h2, h3, h4⟩ := declared_of hP hu
        refine ⟨h4, ⟨v, unit, ds, h1, h2, h3⟩, fun w hw => ?_⟩
        rcases hu' w.val (mem_numbers.mpr hw) with hlit | hdec
        · obtain ⟨unit', q, h5, h6⟩ := literal_unit_of hP hlit
          refine ⟨unit', h5, fun ds' hds => ?_⟩
          rw [h6] at hds
          cases hds
        · obtain ⟨unit', ds', h5, h6, h7, -⟩ := declared_of hP hdec
          refine ⟨unit', h5, fun ds'' hds => ?_⟩
          rw [h6] at hds
          cases hds
          exact h7
    | None =>
      rw [hw] at ho
      exact hl ho
    | Several =>
      rw [hw] at ho
      exact hl ho

theorem definitions_of (hP : WrittenProgram p P) {ds : List Usize} (ha : Arranging.Ascending ds)
    (h : Meaning.DefinitionsIn P (numbersOf ds)) : DefinitionsIn p ds := by
  refine ⟨?_, fun d hd => ?_, ha⟩
  · intro h0
    have := h.1
    simp [h0, numbersOf] at this
  · rw [← definitions_length hP]
    exact h.2 _ (mem_numbers.mpr hd)

theorem key_in_of (hP : WrittenProgram p P) {key : List KeyPart}
    (h : Meaning.KeyIn P (key.map writtenPart)) : KeyIn p key := by
  intro i part hi
  refine ⟨fun F hF => ?_, fun hr => ?_⟩
  · have := h.1 (writtenPart part) (List.mem_map_of_mem (List.mem_of_getElem? hi)) F.val
      (by simp only [writtenPart, hF, writtenKey])
    rwa [families_length hP] at this
  · have := h.2 i (writtenPart part) (by rw [List.getElem?_map, hi]; rfl) hr
    rwa [List.length_map] at this

/-! ## Nodes -/

theorem shown_scope {count : Nat} {s a : Usize} {h : Hyp} (hs : Shown p P count s a h) :
    HasScope p a s := by
  obtain ⟨n, hn, h1, h2, -⟩ := hs.node
  exact ⟨n, hn, h1, h2⟩

/-- The parts of a term are among its operands. -/
theorem parts_operands {t : Term} {a : Usize} (h : a ∈ Specification.parts t) :
    a ∈ operandsOf t := by
  cases t with
  | Sized op es sizing =>
    cases sizing with
    | Keep j => simpa [Specification.parts, operandsOf] using h
    | Fresh F owner =>
      simp only [Specification.parts, operandsOf, List.mem_append] at h ⊢
      exact h.symm
  | Each each =>
    simp only [Specification.parts, List.mem_singleton] at h
    simp [operandsOf, h]
  | _ =>
    first
      | exact h
      | simp [Specification.parts] at h

theorem field_some {definition : Definition} {D : Meaning.Definition}
    (hD : WrittenDefinition p definition D) {label : Usize} (h : D.field label.val ≠ none) :
    fieldOf definition label ≠ none := by
  unfold fieldOf fields
  intro hf
  rw [List.find?_eq_none] at hf
  refine h ?_
  unfold Meaning.Definition.field
  have h1 : D.parameters.findIdx? (fun q => q.label = label.val) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro q hq
    obtain ⟨x, hx, hw⟩ := forall_mem hD.parameters hq
    have := hf (x.label, x.declared, x.term)
      (List.mem_append_left _ (List.mem_map_of_mem (f := fun x : Parameter => (x.label, x.declared, x.term)) hx))
    simp only [decide_eq_true_eq] at this
    simp only [decide_eq_false_iff_not, ← hw.label]
    exact fun he => this (UScalar.eq_of_val_eq he)
  have h2 : D.results.findIdx? (fun q => q.label = label.val) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro q hq
    obtain ⟨x, hx, hw⟩ := forall_mem hD.results hq
    have := hf (x.label, x.declared, x.body)
      (List.mem_append_right _ (List.mem_map_of_mem (f := fun r : Outlet => (r.label, r.declared, r.body)) hx))
    simp only [decide_eq_true_eq] at this
    simp only [decide_eq_false_iff_not, ← hw.1]
    exact fun he => this (UScalar.eq_of_val_eq he)
  rw [h1, h2]
  rfl

theorem field_fits_some {d label : Nat} {t : Meaning.Term} {U : Meaning.Ty}
    (h : Meaning.FieldFits P S d label t U) :
    ∃ D, P.definitions[d]? = some D ∧ D.field label ≠ none := by
  obtain ⟨D, T', hD, hT, -⟩ := h
  refine ⟨D, hD, ?_⟩
  cases hT with
  | parameter h1 h2 =>
    rw [hD] at h1
    obtain rfl := Option.some.inj h1
    rw [h2]
    simp
  | result h1 h2 =>
    rw [hD] at h1
    obtain rfl := Option.some.inj h1
    rw [h2]
    simp

/-- A literal argument is written by a term that is one. -/
theorem quantity_of {count : Nat} {a : Usize} {t : Meaning.Term} (h : Meaning.IsQuantity t)
    (hw : WrittenTerm p count a t) : Specification.IsQuantity p a := by
  obtain ⟨n, F, u, ω, rfl⟩ := h
  obtain ⟨node, hn, hf⟩ := form_of hw
  generalize ht : node.term = x at hf
  cases hf
  exact ⟨node, _, hn, ht⟩

theorem literal_term_of {count : Nat} {a : Usize} {t : Meaning.Term}
    (h : Meaning.IsLiteralArgument t) (hw : WrittenTerm p count a t) : LiteralTerm p a := by
  rcases h with h | ⟨x, y, rfl, hx, hy⟩
  · exact .inl (quantity_of h hw)
  · obtain ⟨node, hn, hf⟩ := form_of hw
    generalize ht : node.term = z at hf
    cases hf with
    | @primitive _ _ es _ ho hts =>
      subst ho
      cases hes : es.val with
      | nil => rw [hes] at hts; cases hts
      | cons b bs =>
        rw [hes] at hts
        cases hts with
        | cons h1 hts =>
          cases hts with
          | cons h2 hts =>
            cases hts
            exact .inr ⟨node, es, _, _, hn, ht, hes, quantity_of hx h1, quantity_of hy h2⟩

theorem ascending_map {A : Type} {g : A → Usize} {l : List A}
    (h : Arranging.Ascending (l.map g)) : l.Pairwise fun a b => (g a).val < (g b).val :=
  (List.pairwise_map (f := g) (R := fun a b => a.val < b.val)).mp h

/-! ## Numbers -/

theorem exact_of {r : math.rationals.Rational} (h : Lowest r) (hf : Meaning.Fits (rational r)) :
    Exact r := by
  have hw : Rational.Wf r := by
    refine ⟨(trimmed_iff _).mp h.numerator, (trimmed_iff _).mp h.denominator, ?_, ?_, ?_⟩
    · rw [← natural_eq]
      exact Nat.pos_of_ne_zero h.nonzero
    · rw [← natural_eq, ← natural_eq]
      exact h.coprime
    · intro hn h0
      rw [← natural_eq] at h0
      rw [h.sign h0] at hn
      simp at hn
  refine (exact_iff r).mpr ⟨hw, ?_⟩
  rw [← rational_eq, ← fits_iff]
  exact fits_iff_meaning.mpr hf

end Lemma.Proofs.ValidFits

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program WrittenTypes ValidFits

variable {p : Program} {P : Meaning.Program} {S : Meaning.Signature} {R : Meaning.Ranking} {e : Usize}
  {node : Node} {Γ : Meaning.Scope} {T : Meaning.Term} {parts : List Hyp} {body : Option Hyp}
  {literals : List LiteralUse}

/-- What is written for different types is different, as far as `≼` says: the root of a path is one
field by its number, sets have the same members, and the parts of a key are the same. -/
theorem base_fits_of {c : Nat} {a b : Base} (h : (writtenBase c a).Fits (writtenBase c b)) :
    BaseFits a b := by
  generalize hb : writtenBase c b = B at h
  cases b with
  | Boolean =>
    subst hb
    have := base_kind_of (k := .Boolean) (to_boolean h)
    rw [base_one (b := .Boolean) this (by simp [this])]
    exact .boolean
  | Number =>
    subst hb
    have := base_kind_of (k := .Number) (to_scalar h)
    rw [base_one (b := .Number) this (by simp [this])]
    exact .number
  | Ratio =>
    subst hb
    have := base_kind_of (k := .Ratio) (to_scalar h)
    rw [base_one (b := .Ratio) this (by simp [this])]
    exact .ratio
  | Text =>
    subst hb
    have := base_kind_of (k := .Text) (to_scalar h)
    rw [base_one (b := .Text) this (by simp [this])]
    exact .text
  | Date =>
    subst hb
    have := base_kind_of (k := .Date) (to_scalar h)
    rw [base_one (b := .Date) this (by simp [this])]
    exact .date
  | Time =>
    subst hb
    have := base_kind_of (k := .Time) (to_scalar h)
    rw [base_one (b := .Time) this (by simp [this])]
    exact .time
  | Instance ds =>
    subst hb
    rcases to_inst h with ⟨es, he, hs⟩ | ⟨d, hd, hm⟩
    · obtain ⟨es', rfl, rfl⟩ := base_inst he
      exact .instance' (of_numbers hs)
    · obtain ⟨d', rfl, rfl⟩ := base_row hd
      exact .rowInstance (mem_numbers.mp hm)
  | Row d =>
    subst hb
    obtain ⟨d', rfl, hd⟩ := base_row (to_row h)
    rw [UScalar.eq_of_val_eq hd]
    exact .row
  | Measure m =>
    subst hb
    obtain ⟨n, hn, hf⟩ := to_measure h
    obtain ⟨n', rfl, rfl⟩ := base_measure hn
    exact .measure (measure_fits_of hf)
  | Range x =>
    subst hb
    rcases to_range h with he | ⟨m, n, hm, hn, hf⟩
    · obtain ⟨y, rfl, hy⟩ := base_range he
      refine .range ?_
      cases x with
      | Measure m =>
        obtain ⟨n, rfl, hn⟩ := end_measure (show writtenEnd c y = .measure (writtenMeasure c m) from hy)
        exact .measure (measure_fits_of (by rw [hn]; exact measure_refl _))
      | _ =>
        cases y <;> simp only [writtenEnd, reduceCtorEq, Meaning.EndType.scalar.injEq] at hy
        constructor
    · obtain ⟨y, rfl, hy⟩ := base_range hm
      obtain ⟨m', rfl, rfl⟩ := end_measure hy
      obtain ⟨n', rfl, rfl⟩ := end_measure hn
      exact .range (.measure (measure_fits_of hf))
  | Index x =>
    subst hb
    obtain ⟨es, n, he, hs, hn⟩ := to_index h
    obtain ⟨y, rfl, rfl, hk, rfl⟩ := base_index he
    exact .index ⟨hn, of_numbers hs, key_one hk⟩

theorem subtype_of {c : Nat} {a b : Ty} (h : (writtenType c a).Fits (writtenType c b)) :
    Subtype a b := by
  by_cases hl : b.list = none
  · rw [item_type hl] at h
    obtain ⟨ha, hb⟩ := item_of h
    refine ⟨?_, base_fits_of hb⟩
    rw [ha, hl]
    trivial
  · rw [list_type hl] at h
    obtain ⟨ha, hn, hb⟩ := lists_of h
    refine ⟨?_, base_fits_of hb⟩
    unfold lengthOf at hn
    cases hla : a.list <;> cases hlb : b.list <;> simp_all [ListFits]

/-- A type without a path is written the same in every definition. -/
theorem free_written {c c' : Nat} {ty : Ty} (h : Meaning.Pathless (writtenType c ty)) :
    writtenType c' ty = writtenType c ty := by
  refine pathless_count fun m hm hb => ?_
  obtain ⟨π, ds, ho⟩ := by_one (c := c) hb
  exact h (writtenMeasure c m) π ds (by rw [measured_type, hm]; rfl) ho

theorem rowless_of {c : Nat} {ty : Ty} (h : Meaning.Rowless (writtenType c ty)) :
    Specification.Rowless ty := by
  intro d hd
  refine h d.val ?_
  rw [type_base, hd]
  rfl

/-- `Free` of a type that is written as one that is. -/
theorem free_of {c : Nat} {ty : Ty} (h : Meaning.Free (writtenType c ty)) : Specification.Free ty := by
  refine ⟨rowless_of h.1, fun m hm hb => ?_⟩
  obtain ⟨π, ds, ho⟩ := by_one (c := c) hb
  exact h.2 (writtenMeasure c m) π ds (by rw [measured_type, hm]; rfl) ho

/-- A literal unit is written as one, and a declared unit. -/
theorem literal_of (hP : WrittenProgram p P) {F u : Usize} :
    Specification.IsLiteralUnit p F u ↔ Meaning.IsLiteralUnit P F.val u.val := by
  exact ⟨literal_unit hP, literal_unit_of hP⟩

theorem unit_of (hP : WrittenProgram p P) {F u : Usize} :
    unitOf p F u ≠ none ↔ P.unit F.val u.val ≠ none := by
  exact ⟨unit_some hP, unit_some_of hP⟩

/-- A well-formed type is so in the scope that it is written in. A definition with a scale is of the
program: `WrittenScale` says so. The definitions of an instance ascend, as the type is arranged. -/
theorem formed_of (hP : WrittenProgram p P) {s : Usize} (hs : ScopeAs p s Γ) {ty : Ty}
    (h : Meaning.WellFormed P Γ (writtenType (WrittenTypes.countOf p Γ) ty)) (ha : TypeArranged ty) :
    WellFormedType p s ty := by
  unfold Meaning.WellFormed at h
  rw [type_base] at h
  unfold WellFormedType
  unfold TypeArranged at ha
  generalize ty.base = E at *
  cases E with
  | Instance ds => exact definitions_of hP ha h
  | Row d =>
    have := scope_definition hs
    rw [show Γ.definition = some d.val from h] at this
    obtain ⟨d', h1, h2⟩ := Option.map_eq_some_iff.mp this
    rw [h1, UScalar.eq_of_val_eq h2]
  | Measure m => exact measure_in_of hP hs h
  | Range x =>
    cases x with
    | Measure m => exact measure_in_of hP hs h
    | _ => trivial
  | Index x => exact ⟨definitions_of hP ha h.1, key_in_of hP h.2⟩
  | _ => trivial

/-- Two terms of measures whose types fit types with the same units have a unit to meet at: the units of
those are of both, one at least, and a literal one when one of them has no path. -/
theorem meet_of (hP : WrittenProgram p P) {c : Nat} {m n : MeasureType} {F : Nat} {U : Finset Nat}
    {o₁ o₂ : Meaning.Origin} {Γ' : Meaning.Scope}
    (h1 : (writtenMeasure c m).Fits ⟨F, U, o₁⟩) (h2 : (writtenMeasure c n).Fits ⟨F, U, o₂⟩)
    (hf1 : Meaning.MeasureIn P Γ ⟨F, U, o₁⟩) (hf2 : Meaning.MeasureIn P Γ' ⟨F, U, o₂⟩) :
    Meet p m n := by
  have hlit : (∀ π ds, o₁ ≠ .one π ds) ∨ (∀ π ds, o₂ ≠ .one π ds) →
      ∃ u ∈ U, Meaning.IsLiteralUnit P F u := by
    rintro (hn | hn)
    · have := hf1.origin
      cases o₁ with
      | one π ds => exact absurd rfl (hn π ds)
      | _ => exact this
    · have := hf2.origin
      cases o₂ with
      | one π ds => exact absurd rfl (hn π ds)
      | _ => exact this
  have hm : m.family.val = F := h1.family
  have hn : n.family.val = F := h2.family
  have hF : F < p.families.val.length := family_of hP hf1
  have hby : ∀ {x : MeasureType} {π ds}, (writtenMeasure c x).Fits ⟨F, U, .one π ds⟩ →
      IsBy x.owned := by
    intro x π ds hx
    have := hx.origin
    simp only [writtenMeasure] at this
    generalize hw : writtenOrigin c x.owned = w at this
    cases this with
    | one => 
      obtain ⟨path, hp, -⟩ := owned_one hw
      exact ⟨path, hp⟩
  refine ⟨UScalar.eq_of_val_eq (hm.trans hn.symm), by rw [hm]; exact hF, ?_⟩
  have hat : ∀ u ∈ U, ∃ v : Usize, v.val = u ∧ v ∈ m.units.val ∧ v ∈ n.units.val := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := mem_numbers'.mp (h1.units hu)
    exact ⟨v, rfl, hv, mem_numbers.mp (h2.units hu)⟩
  by_cases hb : (∃ π ds, o₁ = .one π ds) ∧ ∃ π ds, o₂ = .one π ds
  · obtain ⟨⟨π, ds, rfl⟩, ρ, es, rfl⟩ := hb
    obtain ⟨u, hu⟩ := hf1.some
    obtain ⟨v, -, h3, h4⟩ := hat u hu
    exact ⟨v, h3, h4, .inl ⟨hby h1, hby h2⟩⟩
  · obtain ⟨u, hu, hl⟩ := hlit (by
      by_contra hc
      push Not at hc
      exact hb hc)
    obtain ⟨v, rfl, h3, h4⟩ := hat u hu
    exact ⟨v, h3, h4, .inr (literal_unit_of hP (by rw [hm]; exact hl))⟩

/-- A node that is shown to be of a scalar, of a measure, of a range or of lists is so. -/
theorem shown_kind {count : Nat} {s a : Usize} {h : Hyp} (hs : Shown p P count s a h)
    {k : ir.types.Kind} (hk : h.ty = .item (WrittenTypes.kindBase k)) : HasKind p a k := by
  obtain ⟨n, hn, -, -, -, hf⟩ := hs.node
  rw [hk] at hf
  exact ⟨n, hn, kind_fits hf⟩

theorem shown_type {count : Nat} {s a : Usize} {h : Hyp} (hs : Shown p P count s a h) {ty : Ty}
    (hk : h.ty = writtenType count ty) : Specification.HasType p a ty := by
  obtain ⟨n, hn, -, -, -, hf⟩ := hs.node
  rw [hk] at hf
  exact ⟨n, hn, subtype_of hf⟩

theorem shown_measure {count : Nat} {s a : Usize} {h : Hyp} (hs : Shown p P count s a h)
    {m : Meaning.MeasureType} (hk : h.ty = .item (.measure m)) :
    HasMeasure p a fun n => (writtenMeasure count n).Fits m := by
  obtain ⟨n, hn, -, -, -, hf⟩ := hs.node
  rw [hk] at hf
  obtain ⟨hl, hb⟩ := item_of hf
  obtain ⟨a, ha, hm⟩ := to_measure hb
  obtain ⟨x, hx, rfl⟩ := base_measure ha
  exact ⟨n, x, hn, ⟨hl, hx⟩, hm⟩

theorem shown_range {count : Nat} {s a : Usize} {h : Hyp} (hs : Shown p P count s a h)
    {x : Meaning.EndType} (hk : h.ty = .item (.range x)) :
    HasRange p a fun y => (writtenBase count (.Range y)).Fits (.range x) := by
  obtain ⟨n, hn, -, -, -, hf⟩ := hs.node
  rw [hk] at hf
  obtain ⟨hl, hb⟩ := item_of hf
  have hy : ∃ y, n.ty.base = .Range y := by
    rcases to_range hb with h | ⟨a, b, h, -⟩
    · exact (base_range h).imp fun _ h => h.1
    · exact (base_range h).imp fun _ h => h.1
  obtain ⟨y, hy⟩ := hy
  rw [hy] at hb
  exact ⟨n, y, hn, ⟨hl, hy⟩, hb⟩

theorem shown_list {count : Nat} {s a : Usize} {h : Hyp} (hs : Shown p P count s a h)
    {E : Meaning.Base} {n : Nat} (hk : h.ty = .list E n) : ∃ x, p.terms.val[a.val]? = some x ∧
      x.ty.list ≠ none ∧ lengthOf x.ty ≤ n ∧ (writtenBase count x.ty.base).Fits E := by
  obtain ⟨x, hx, -, -, -, hf⟩ := hs.node
  rw [hk] at hf
  exact ⟨x, hx, lists_of hf⟩

/-- The converse of `WrittenTypes.spelled`: a node that is written for a term with a path spells it. A
path reads a parameter by `Read` only, since no operand of a projection is the place of one. -/
theorem spells_of {count : Nat} {a : Usize} {ω : Meaning.Term} (hw : WrittenTerm p count a ω)
    (hn : OwnApart p)
    (ha : ∀ n x, p.terms.val[a.val]? = some n → n.term ≠ .Parameter x)
    {root : Root} {labels : List Nat}
    (hπ : ω.path = some ⟨writtenRoot count root, labels⟩) :
    ∃ ls : List Usize, ls.map (·.val) = labels ∧ Spells p a root ls := by
  have hn' := hn
  clear hn
  generalize hρ : writtenRoot count root = ρ at hπ
  induction hw generalizing labels with
  | own hn ht => exact absurd ht (ha _ _ hn)
  | @parameter count e node l hn ht hl =>
    simp only [Meaning.Term.path, Option.some.injEq, Meaning.Path.mk.injEq] at hπ
    obtain ⟨rfl, rfl⟩ := hπ
    have : root = .Field l := root_one (c := count) (by rw [hρ, writtenRoot, ite_eq_left hl])
    exact ⟨[], rfl, this ▸ .field hn ht⟩
  | @result count e node l r hn ht hl =>
    simp only [Meaning.Term.path, Option.some.injEq, Meaning.Path.mk.injEq] at hπ
    obtain ⟨rfl, rfl⟩ := hπ
    have : root = .Field l := root_one (c := count) (by
      rw [hρ, writtenRoot, ite_eq_right (by omega), hl, Nat.add_sub_cancel_left])
    exact ⟨[], rfl, this ▸ .field hn ht⟩
  | @binder count e node k hn ht =>
    simp only [Meaning.Term.path, Option.some.injEq, Meaning.Path.mk.injEq] at hπ
    obtain ⟨rfl, rfl⟩ := hπ
    have : root = .Variable k := root_one (c := count) (by rw [hρ, writtenRoot])
    exact ⟨[], rfl, this ▸ .variable hn ht⟩
  | @self count e node hn ht =>
    simp only [Meaning.Term.path, Option.some.injEq, Meaning.Path.mk.injEq] at hπ
    obtain ⟨rfl, rfl⟩ := hπ
    have : root = .Own := root_one (c := count) (by rw [hρ, writtenRoot])
    exact ⟨[], rfl, this ▸ .own hn ht⟩
  | project hn ht hw ih =>
    simp only [Meaning.Term.path] at hπ
    obtain ⟨π, h1, h2⟩ := Option.map_eq_some_iff.mp hπ
    simp only [Meaning.Path.mk.injEq] at h2
    obtain ⟨ls, h3, h4⟩ := ih (fun n x h => hn' _ _ _ _ _ n x hn ht h) (labels := π.labels) hρ
      (by rw [h1, ← h2.1])
    exact ⟨ls ++ [_], by rw [List.map_append, h3, ← h2.2]; rfl, .project hn ht h4⟩
  | _ => simp [Meaning.Term.path] at hπ

/-- The scopes of a node (6.1): those of its parts, and of its bodies, literal arguments and providers.
Every case by what `NodeAt` says of them, and by the rule: fields, definitions, families, implicit
parameters and units that a rule names are of the program. -/
theorem node_scoped (h : NodeAt p P S R e node Γ T parts body literals) : Scoped p e node := by
  obtain ⟨scope, hs, hd, hb⟩ := h.scope.scope
  have hop : ∀ a ∈ operandsOf node.term, ∃ y ∈ parts,
      Shown p P (WrittenTypes.countOf p Γ) node.scope a y := fun a ha => forall_mem' h.operands ha
  have hsc : ∀ a ∈ operandsOf node.term, HasScope p a node.scope := fun a ha => by
    obtain ⟨y, -, hy⟩ := hop a ha
    exact shown_scope hy
  refine ⟨scope, hs, fun a ha => hsc a (parts_operands ha), ?_⟩
  have hP := h.written
  have hf := form_at h.term h.found
  have hr := h.rule
  have hformed := h.formed
  generalize writtenType (WrittenTypes.countOf p Γ) node.ty = τ at hr hformed
  cases ht : node.term with
  | Parameter x => exact absurd ht (h.notOwn x)
  | Given x => exact absurd ht (h.notGiven x)
  | Read l =>
    rw [ht] at hf
    cases hf with
    | parameter hl =>
      cases hr with
      | parameter h1 h2 h3 =>
        obtain ⟨d, definition, rfl, -, hdef, hsd, hc⟩ := scope_in h.scope h1
        refine ⟨definition, hsd, ?_⟩
        rw [hc] at hl
        simp only [fields, List.length_append, List.length_map]
        omega
    | result hl =>
      cases hr with
      | result h1 h2 h3 =>
        obtain ⟨d, definition, rfl, -, hdef, hsd, hc⟩ := scope_in h.scope h1
        refine ⟨definition, hsd, ?_⟩
        obtain ⟨definition', hdef', hw⟩ := definition_for hP h2
        rw [hdef] at hdef'
        obtain rfl := Option.some.inj hdef'
        have := hw.results.length_eq
        rw [hc] at hl
        simp only [fields, List.length_append, List.length_map]
        omega
  | Binder k =>
    rw [ht] at hf
    cases hf
    cases hr with
    | binder h1 =>
      have := (List.getElem?_eq_some_iff.mp h1).1
      rwa [scope_variables h.scope] at this
  | Implicit g =>
    rw [ht] at hf
    cases hf
    cases hr with
    | implicit h1 => rwa [implicits_length hP] at h1
  | Project a label ds =>
    rw [ht] at hf
    have hds : ∀ d ∈ ds.val, ∃ t U, Meaning.FieldFits P S d.val label.val t U := by
      have hpr := h.project a label ds ht
      cases hf with
      | project ha =>
        cases hr with
        | project h1 =>
          intro d hd'
          rcases hpr _ (List.mem_singleton.mpr rfl) with he | ⟨d', -, he⟩
          · simp only [Meaning.Ty.item.injEq, Meaning.Base.inst.injEq] at he
            exact ⟨_, _, h1 d.val (by rw [he]; exact mem_numbers.mpr hd')⟩
          · simp at he
        | projectRow h1 =>
          intro d hd'
          rcases hpr _ (List.mem_singleton.mpr rfl) with he | ⟨d', hd'', he⟩
          · simp at he
          · simp only [Meaning.Ty.item.injEq, Meaning.Base.row.injEq] at he
            rw [hd'', List.mem_singleton] at hd'
            subst hd'
            exact ⟨_, _, he ▸ h1⟩
    intro d hd'
    obtain ⟨t, U, hfit⟩ := hds d hd'
    obtain ⟨D, hD, hfield⟩ := field_fits_some hfit
    obtain ⟨definition, hdef, hw⟩ := definition_for hP hD
    exact ⟨definition, hdef, field_some hw hfield⟩
  | Apply a =>
    rw [ht] at hf hsc
    have hlist := h.listed a ht
    have harr := h.termArranged
    rw [ht] at harr
    have hlit := h.literal a ht
    cases hf with
    | apply hargs hprov =>
      cases hr with
      | apply ls ms h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
        obtain ⟨callee, hcallee, hw⟩ := definition_for hP h1
        refine ⟨⟨fun t d hscope => ?_, ?_⟩, ⟨fun b hb' => ⟨?_, ?_⟩, ascending_map harr.2⟩, callee,
          hcallee, fun b hb' => ⟨?_, fun hl => ?_, ?_⟩, ascending_map harr.1⟩
        · rw [hb.mpr ⟨t, d, hscope⟩] at h2
          cases h2
        · cases hds : definitionOf scope with
          | none =>
            rw [hds] at hd
            rw [hd] at hlist
            exact ⟨(List.getElem?_eq_some_iff.mp hcallee).1, hlist⟩
          | some d =>
            rw [hds] at hd
            rw [hd] at hlist
            exact ⟨h3 d.val hd, hlist⟩
        · exact hsc _ (List.mem_append_right _ (List.mem_map_of_mem hb'))
        · obtain ⟨x, hx, hx1, -⟩ := forall_mem' hprov hb'
          obtain ⟨hg, hfixed⟩ := h10 x.1 x.2 hx
          rw [← hx1] at hg hfixed
          rw [implicits_length hP] at hg
          have hi := List.getElem?_eq_getElem hg
          refine ⟨_, hi, ?_⟩
          rw [h.signature.fixed _ _ hi] at hfixed
          simpa using hfixed
        · by_cases hl : b.literal = true
          · rw [ite_eq_left hl]
            obtain ⟨u, -, -, callee', hc', hshown⟩ := hlit b hb' hl
            rw [hcallee] at hc'
            obtain rfl := Option.some.inj hc'
            exact shown_scope hshown
          · rw [ite_eq_right hl]
            refine hsc _ (List.mem_append_left _ (List.mem_map_of_mem ?_))
            rw [List.mem_filter]
            exact ⟨hb', by simpa using hl⟩
        · obtain ⟨u, hu, -, callee', hc', hshown⟩ := hlit b hb' hl
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
          obtain ⟨hy, hyl⟩ := List.mem_filter.mp hy
          obtain ⟨x, l, t⟩ := y
          simp only at hyl
          subst hyl
          exact literal_term_of (h8 x t hy) hshown.written
        · obtain ⟨⟨x, l, t⟩, hx, -, hx1, -⟩ := forall_mem' hargs hb'
          have hlt := (h6 x l t hx).1
          rw [← hw.parameters.length_eq] at hlt
          simp only at hx1
          omega
  | Each a =>
    rw [ht] at hf hsc
    obtain ⟨y, rfl, hshown, hscope, ⟨d, hd1, hd2⟩, hlt⟩ := h.body a ht
    have helem := h.element a
    obtain ⟨t, E, E', n, -, hbind, -⟩ := rule_body hr
    refine ⟨⟨d, ?_, hd2⟩, hlt, shown_scope hshown, ?_, ?_⟩
    · rw [hd1] at hd
      obtain ⟨d', h1, h2⟩ := Option.map_eq_some_iff.mp hd.symm
      rw [h1, UScalar.eq_of_val_eq h2]
    · rw [← scope_variables hscope, ← scope_variables h.scope, hbind]
      simp [Meaning.Scope.bind]
    · have hfam : ∀ {F : Usize} {U : Finset Nat} {o : Meaning.Origin},
          Meaning.WellFormed P Γ (.item (.measure ⟨F.val, U, o⟩)) →
          F.val < p.families.val.length := fun hw =>
        family_of hP (show Meaning.MeasureIn P Γ _ from hw)
      cases hop' : a.operator with
      | Find y' =>
        obtain ⟨n, hn, hn1, -, k, hn2, hk⟩ := helem y' ht hop'
        exact ⟨⟨n, hn, hn1, fun x hx => by rw [hn2] at hx; cases hx⟩, n, k, hn, hn2, hk⟩
      | Sum kind =>
        cases hf with
        | each ho =>
          rw [hop'] at ho
          cases ho
          trivial
        | loose ho =>
          rw [hop'] at ho
          obtain rfl := ListOperator.Sum.inj ho
          cases hr <;> exact hfam hformed
        | total ho =>
          rw [hop'] at ho
          obtain rfl := ListOperator.Sum.inj ho
          refine ⟨?_, hsc _ (by simp [operandsOf, hop'])⟩
          cases hr
          exact hfam hformed
      | _ => trivial
  | Own =>
    rw [ht] at hf
    cases hf
    cases hr with
    | self h1 =>
      intro h0
      rw [h0, h1] at hd
      cases hd
  | Quantity q =>
    rw [ht] at hf
    cases hf
    cases hr with
    | quantity h1 h2 =>
      exact unit_some_of hP ((show Meaning.MeasureIn P Γ _ from hformed).units _ h2)
  | Magnitude m =>
    rw [ht] at hf
    have hopm := hop
    rw [ht] at hopm
    cases hf
    cases hr with
    | magnitude h1 =>
      obtain ⟨y, hy, hshown⟩ := hopm m.measure (by simp [operandsOf])
      rw [List.mem_singleton] at hy
      subst hy
      exact unit_some_of hP ((show Meaning.MeasureIn P Γ _ from hshown.formed).units _ h1)
  | Sized op es sizing =>
    rw [ht] at hf
    cases hf with
    | @keep _ _ _ _ j ho hts =>
      have hl := hts.length_eq
      show j.val < es.val.length
      generalize j.val = n at hr ⊢
      rw [hl]
      cases hr with
      | keepSum _ hj => rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
      | _ => simp
    | @fresh _ _ _ _ F ho hts =>
      show F.val < p.families.val.length
      cases hr <;> exact family_of hP (show Meaning.MeasureIn P Γ _ from hformed)
  | Instant =>
    rw [ht] at hf
    cases hf
    cases hr with
    | instant h1 =>
      rw [h1] at hd
      show scope = .Root
      cases scope <;> simp [definitionOf] at hd ⊢
  | _ => trivial

/-- The node has a well-formed type. -/
theorem node_formed (h : NodeAt p P S R e node Γ T parts body literals) :
    WellFormedType p node.scope node.ty :=
  formed_of h.written h.scope h.formed h.arranged

end Lemma.Proofs.Valid
