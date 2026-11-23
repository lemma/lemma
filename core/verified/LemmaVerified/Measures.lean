import LemmaVerified.Folds

/-! Measures (`core/src/measures.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs Rules

/-! ## Units -/

theorem unitOf_eq {p : Program} {family : Usize} {f : Family}
    (hf : p.families.val[family.val]? = some f) (u : Usize) :
    unitOf p family u = f.units.val[u.val]? := by
  simp [unitOf, hf]

/-- 3.3: the unit has a dynamic scale. -/
def IsDynamicUnit (p : Program) (family u : Usize) : Prop :=
  ∃ unit ds, unitOf p family u = some unit ∧ unit.scale = .Dynamic ds

/-- The dynamic units so far, with a unit. -/
def addUnit (p : Program) (family : Usize) (all : List Usize) (u : Usize) : List Usize :=
  match unitOf p family u with
  | some unit => match unit.scale with
    | Scale.Dynamic _ => if u ∈ all then all else all ++ [u]
    | Scale.Literal _ => all
  | none => all

theorem dynamicUnits_eq (p : Program) (family : Usize) (us : List Usize) :
    dynamicUnits p family us = us.foldl (addUnit p family) [] := rfl

theorem dynamicUnits_concat (p : Program) (family : Usize) (us : List Usize) (u : Usize) :
    dynamicUnits p family (us ++ [u]) = addUnit p family (dynamicUnits p family us) u := by
  rw [dynamicUnits_eq, List.foldl_append]
  rfl

theorem addUnit_mem (p : Program) (family : Usize) (all : List Usize) (u v : Usize) :
    v ∈ addUnit p family all u ↔ v ∈ all ∨ (v = u ∧ IsDynamicUnit p family u) := by
  unfold addUnit IsDynamicUnit
  cases unitOf p family u with
  | none => simp
  | some unit =>
    cases hs : unit.scale with
    | Literal q => simp [hs]
    | Dynamic ds =>
      simp only [hs, Option.some.injEq]
      split_ifs with h
      · constructor
        · exact .inl
        · rintro (hv | ⟨rfl, -⟩)
          · exact hv
          · exact h
      · simp [hs]

theorem dynamicUnits_mem (p : Program) (family : Usize) (us : List Usize) (v : Usize) :
    v ∈ dynamicUnits p family us ↔ v ∈ us ∧ IsDynamicUnit p family v := by
  induction us using List.reverseRecOn with
  | nil => simp [dynamicUnits]
  | append_singleton us u ih =>
    rw [dynamicUnits_concat, addUnit_mem, ih, List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
      · exact ⟨.inl h1, h2⟩
      · exact ⟨.inr rfl, h2⟩
    · rintro ⟨h1 | rfl, h2⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨rfl, h2⟩

theorem addUnit_length (p : Program) (family : Usize) (all : List Usize) (u : Usize) :
    (addUnit p family all u).length ≤ all.length + 1 := by
  unfold addUnit
  split
  · split
    · split_ifs <;> simp
    · simp
  · simp

theorem dynamicUnits_length (p : Program) (family : Usize) (us : List Usize) :
    (dynamicUnits p family us).length ≤ us.length := by
  induction us using List.reverseRecOn with
  | nil => simp [dynamicUnits]
  | append_singleton us u ih =>
    rw [dynamicUnits_concat, List.length_append, List.length_singleton]
    exact (addUnit_length p family _ u).trans (by omega)

/-- The unit of a family at an index. -/
theorem unit_at_spec {p : Program} {family : Usize} {f : Family}
    (hf : p.families.val[family.val]? = some f) {u : Usize} (hu : unitOf p family u ≠ none) :
    alloc.vec.Vec.index_usize f.units u ⦃ r => unitOf p family u = some r ⦄ := by
  rw [unitOf_eq hf] at hu ⊢
  have hlt : u.val < f.units.val.length := by
    by_contra h
    exact hu (List.getElem?_eq_none (by omega))
  step as ⟨r, hr⟩
  rw [List.getElem?_eq_getElem hlt, hr]

theorem is_dynamic_spec {p : Program} {family : Usize} {f : Family}
    (hf : p.families.val[family.val]? = some f) {u : Usize} (hu : unitOf p family u ≠ none) :
    measures.is_dynamic f u ⦃ b => b = true ↔ IsDynamicUnit p family u ⦄ := by
  unfold measures.is_dynamic
  step with unit_at_spec hf hu as ⟨unit, hunit⟩
  unfold IsDynamicUnit
  cases hs : unit.scale with
  | Literal q => simp [hunit, hs]
  | Dynamic ds => simp [hunit, hs]

theorem has_unit_spec (units : Slice Usize) (u : Usize) :
    measures.has_unit units u ⦃ b => b = true ↔ u ∈ units.val ⦄ := by
  unfold measures.has_unit measures.has_unit_loop
  refine spec_mono (any_loop_spec (Slice.len units) (measures.is_at units u)
    (P := fun i => ∃ h : i < units.val.length, units.val[i] = u) ?_
    (measures.has_unit_loop.body units u) fun _ _ => rfl) fun b hb => ?_
  · intro i hi
    have hi' : i.val < units.val.length := by scalar_tac
    unfold measures.is_at
    step as ⟨j, hj⟩
    simp [hj, hi']
  · rw [hb]
    constructor
    · rintro ⟨i, -, h, rfl⟩; exact List.getElem_mem h
    · intro hm
      obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hm
      exact ⟨i, by simpa using h, h, rfl⟩

theorem add_unit_spec {p : Program} {family : Usize} {f : Family}
    (hf : p.families.val[family.val]? = some f) (units : alloc.vec.Vec Usize) {u : Usize}
    (hu : unitOf p family u ≠ none) (hl : units.val.length < Usize.max) :
    measures.add_unit f units u ⦃ r => r.val = addUnit p family units.val u ⦄ := by
  unfold measures.add_unit
  step with is_dynamic_spec hf hu as ⟨b, hb⟩
  obtain ⟨unit, hunit⟩ := Option.ne_none_iff_exists'.mp hu
  unfold addUnit
  unfold IsDynamicUnit at hb
  rw [hunit] at hb ⊢
  cases hs : unit.scale with
  | Literal q =>
    have : ¬ b = true := by rw [hb]; simp [hs]
    rw [ite_eq_right this, spec_ok]
    simp only [hs]
  | Dynamic ds =>
    have : b = true := by rw [hb]; exact ⟨unit, ds, rfl, hs⟩
    rw [ite_eq_left this]
    simp only [hs]
    step with has_unit_spec (alloc.vec.Vec.deref units) u as ⟨b1, hb1⟩
    rw [deref_val] at hb1
    split_ifs with h1 h2 h2
    · rw [spec_ok]
    · exact absurd (hb1.mp h1) h2
    · exact absurd (hb1.mpr h2) h1
    · unfold measures.with_unit
      step as ⟨r, hr⟩
      exact hr

/-- The unit, when it is dynamic. -/
theorem unit_alone_spec {p : Program} {family : Usize} {f : Family}
    (hf : p.families.val[family.val]? = some f) {u : Usize} (hu : unitOf p family u ≠ none) :
    measures.unit_alone f u ⦃ r => r.val = dynamicUnits p family [u] ⦄ := by
  unfold measures.unit_alone
  refine spec_mono (add_unit_spec hf _ hu (by simp; scalar_tac)) fun r hr => ?_
  rw [hr]
  rfl

/-- The unit that an item of a request value is in. -/
def itemUnit : GivenItem → Option Usize
  | .Magnitude _ u => some u
  | _ => none

theorem givenUnits_list (is : alloc.vec.Vec GivenItem) :
    givenUnits (.List is) = is.val.filterMap itemUnit := by
  simp only [givenUnits]
  congr 1

theorem add_item_unit_spec {p : Program} {family : Usize} {f : Family}
    (hf : p.families.val[family.val]? = some f) (units : alloc.vec.Vec Usize) (i : GivenItem)
    (hu : ∀ u, itemUnit i = some u → unitOf p family u ≠ none)
    (hl : units.val.length < Usize.max) :
    measures.add_item_unit f units i
      ⦃ r => r.val = (itemUnit i).toList.foldl (addUnit p family) units.val ⦄ := by
  unfold measures.add_item_unit
  cases i with
  | Magnitude n u => exact add_unit_spec hf units (hu u rfl) hl
  | _ => simp [itemUnit]

/-- The dynamic units that a request value is in. -/
theorem given_units_spec {p : Program} {family : Usize} {f : Family}
    (hf : p.families.val[family.val]? = some f) (g : Given)
    (hu : ∀ u ∈ givenUnits g, unitOf p family u ≠ none) :
    measures.given_units f g ⦃ r => r.val = dynamicUnits p family (givenUnits g) ⦄ := by
  unfold measures.given_units
  cases g with
  | Rows ns => simp [givenUnits, dynamicUnits]
  | Item i =>
    refine spec_mono (add_item_unit_spec hf _ i (fun u hi => hu u ?_) (by simp; scalar_tac)) fun r hr => ?_
    · cases i <;> simp_all [itemUnit, givenUnits]
    · rw [hr]
      cases i <;> rfl
  | List is =>
    rw [givenUnits_list] at hu ⊢
    have hmax : is.val.length ≤ Usize.max := is.property
    have hloop := build_loop_spec (Slice.len (alloc.vec.Vec.deref is))
      (fun a i => measures.add_unit_at f a (alloc.vec.Vec.deref is) i)
      (fun i a => a.val = dynamicUnits p family ((is.val.take i).filterMap itemUnit))
      (alloc.vec.Vec.new Usize) (by simp [dynamicUnits]) (by
        intro a i hi ha
        have hi' : i.val < is.val.length := by simpa using hi
        have hl : a.val.length < Usize.max := by
          rw [ha]
          have h1 := dynamicUnits_length p family ((is.val.take i.val).filterMap itemUnit)
          have h2 := List.length_filterMap_le itemUnit (is.val.take i.val)
          rw [List.length_take] at h2
          omega
        unfold measures.add_unit_at
        step as ⟨g, hg⟩
        have hge : is.val[i.val]? = some g := by
          rw [List.getElem?_eq_getElem hi', hg]
          simp
        refine spec_mono (add_item_unit_spec hf a g (fun u hiu => hu u ?_) hl) fun r hr => ?_
        · exact List.mem_filterMap.mpr ⟨g, List.mem_of_getElem? hge, hiu⟩
        · rw [hr, ha, take_next hge, List.filterMap_append, dynamicUnits_eq, dynamicUnits_eq,
            List.foldl_append]
          cases g <;> rfl)
      (fun a i => measures.list_units_loop.body f (alloc.vec.Vec.deref is) a i) (fun _ _ => rfl)
    simp only [measures.list_units, measures.list_units_loop]
    refine spec_mono hloop fun r hr => ?_
    rw [hr]
    simp

/-! ## The terms of scales -/

theorem declarerOf_mem {ds : List Declarer} {d t : Usize} (h : declarerOf ds d = some t) :
    ∃ x ∈ ds, x.definition = d ∧ x.term = t := by
  unfold declarerOf at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨x, List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx, rfl⟩

/-- The term by which a definition gives a unit its scale. -/
def scaleTerm (p : Program) (d family u : Usize) : Option Usize := do
  let unit ← unitOf p family u
  match unit.scale with
  | Scale.Dynamic ds => declarerOf ds.val d
  | Scale.Literal _ => none

theorem scalePlaces_eq (p : Program) (d family : Usize) (units : List Usize) (w : Usize) :
    scalePlaces p d family units w =
      units.filterMap fun u => (scaleTerm p d family u).map fun t => (⟨w, t⟩ : Place) := by
  unfold scalePlaces scaleTerm
  congr 1
  funext u
  cases unitOf p family u with
  | none => rfl
  | some unit => cases hs : unit.scale <;> simp [hs]

theorem scaleTerm_declared {p : Program} {d family u : Usize} (hu : IsDynamicUnit p family u)
    (hd : IsDeclared p family u d) : ∃ t, scaleTerm p d family u = some t := by
  obtain ⟨unit, ds, hunit, hs⟩ := hu
  obtain ⟨unit', hunit', h⟩ := hd
  rw [hunit] at hunit'
  cases hunit'
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (h ds hs)
  exact ⟨t, by simp [scaleTerm, hunit, hs, ht]⟩

theorem scaleTerm_some {p : Program} {d family u t : Usize} (h : scaleTerm p d family u = some t) :
    ∃ unit ds x, unitOf p family u = some unit ∧ unit.scale = .Dynamic ds ∧ x ∈ ds.val ∧
      x.definition = d ∧ x.term = t := by
  unfold scaleTerm at h
  cases hunit : unitOf p family u with
  | none => simp [hunit] at h
  | some unit =>
    cases hs : unit.scale with
    | Literal q => simp [hunit, hs] at h
    | Dynamic ds =>
      simp only [hunit, hs, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨x, hx, hd, ht⟩ := declarerOf_mem h
      exact ⟨unit, ds, x, rfl, hs, hx, hd, ht⟩

theorem scale_term_spec {p : Program} {family : Usize} {f : Family}
    (hf : p.families.val[family.val]? = some f) {d u : Usize} (hu : IsDynamicUnit p family u)
    (hd : IsDeclared p family u d) :
    measures.scale_term f d u ⦃ t => scaleTerm p d family u = some t ⦄ := by
  obtain ⟨t, ht⟩ := scaleTerm_declared hu hd
  obtain ⟨unit, ds, hunit, hs⟩ := hu
  unfold measures.scale_term
  step with unit_at_spec hf (u := u) (by rw [hunit]; simp) as ⟨r, hr⟩
  rw [hunit] at hr
  cases hr
  rw [hs]
  simp only
  step with find_declarer_spec (alloc.vec.Vec.deref ds) d as ⟨o, ho⟩
  rw [deref_val] at ho
  have hto : o = some t := by
    rw [ho]
    simpa [scaleTerm, hunit, hs] using ht
  rw [hto, spec_ok]
  exact ht

/-- The terms of the scales of dynamic units that a definition gives. -/
theorem scale_terms_spec {p : Program} {family : Usize} {f : Family}
    (hf : p.families.val[family.val]? = some f) (d : Usize) (units : Slice Usize)
    (hu : ∀ u ∈ units.val, IsDynamicUnit p family u ∧ IsDeclared p family u d) :
    measures.scale_terms f d units ⦃ r =>
      r.val.map some = units.val.map (scaleTerm p d family) ∧
      (∀ w, r.val.map (fun t => (⟨w, t⟩ : Place)) = scalePlaces p d family units.val w) ∧
      ∀ t ∈ r.val, ∃ u ∈ units.val, ∃ unit ds x, unitOf p family u = some unit ∧
        unit.scale = .Dynamic ds ∧ x ∈ ds.val ∧ x.definition = d ∧ x.term = t ⦄ := by
  have hmax : units.val.length ≤ Usize.max := units.property
  have hloop := build_loop_spec (Slice.len units)
    (fun a i => measures.add_term f d units a i)
    (fun i a => a.val.map some = (units.val.take i).map (scaleTerm p d family))
    (alloc.vec.Vec.new Usize) (by simp) (by
      intro a i hi ha
      have hi' : i.val < units.val.length := by simpa using hi
      have hl : a.val.length < Usize.max := by
        have := congrArg List.length ha
        simp only [List.length_map, List.length_take] at this
        omega
      unfold measures.add_term measures.with_unit
      step as ⟨u, hue⟩
      have hg : units.val[i.val]? = some u := by rw [List.getElem?_eq_getElem hi', hue]
      obtain ⟨h1, h2⟩ := hu u (List.mem_of_getElem? hg)
      step with scale_term_spec hf h1 h2 as ⟨t, ht⟩
      step as ⟨r, hr⟩
      rw [hr, take_next hg, List.map_append, List.map_append, ha]
      simp [ht])
    (fun a i => measures.scale_terms_loop.body f d units a i) (fun _ _ => rfl)
  unfold measures.scale_terms measures.scale_terms_loop
  refine spec_mono hloop fun r hr => ?_
  have hr' : r.val.map some = units.val.map (scaleTerm p d family) := by
    rw [hr]
    simp
  refine ⟨hr', fun w => ?_, fun t ht => ?_⟩
  · rw [scalePlaces_eq]
    have h1 : ∀ l : List Usize, l.filterMap (fun u =>
        (scaleTerm p d family u).map fun t => (⟨w, t⟩ : Place)) =
        (l.map (scaleTerm p d family)).filterMap (fun o => o.map fun t => ⟨w, t⟩) := by
      intro l
      rw [List.filterMap_map]
      rfl
    rw [h1, ← hr', List.filterMap_map]
    simp
  · have hm : some t ∈ r.val.map some := List.mem_map_of_mem ht
    rw [hr'] at hm
    obtain ⟨u, hmu, htu⟩ := List.mem_map.mp hm
    exact ⟨u, hmu, scaleTerm_some htu⟩

/-! ## Scales (7.11) -/

/-- The scales that are read of a family: a number within the limit for every unit. -/
structure ScalesOk (p : Program) (family : Usize) (s : measures.Scales) : Prop where
  family : p.families.val[family.val]? = some s.family
  typed : FamilyTyped p s.family
  length : s.values.val.length = s.units.val.length
  numbers : ∀ v ∈ s.values.val, ∃ q, v = .Item (.Number q) ∧ Exact q

/-- The scale of a unit is literal, or is among those read. -/
def ScaleRead (p : Program) (family : Usize) (units : List Usize) (u : Usize) : Prop :=
  ∃ unit, unitOf p family u = some unit ∧ ∀ ds, unit.scale = .Dynamic ds → u ∈ units

/-- The scale of a unit among some units is read when those of their dynamic units are. -/
theorem scaleRead_dynamic {p : Program} {family : Usize} {us : List Usize} {u : Usize}
    (hm : u ∈ us) (hu : unitOf p family u ≠ none) :
    ScaleRead p family (dynamicUnits p family us) u := by
  obtain ⟨unit, hunit⟩ := Option.ne_none_iff_exists'.mp hu
  exact ⟨unit, hunit, fun ds hs => (dynamicUnits_mem _ _ _ _).mpr ⟨hm, unit, ds, hunit, hs⟩⟩

theorem scaleRead_literal {p : Program} {family u : Usize} (h : IsLiteralUnit p family u)
    (units : List Usize) : ScaleRead p family units u := by
  obtain ⟨unit, q, hunit, hs⟩ := h
  exact ⟨unit, hunit, fun ds hd => by rw [hs] at hd; simp at hd⟩

/-- The number that a value is. -/
def numberOf : Value → Option rationals.Rational
  | .Item (.Number q) => some q
  | _ => none

theorem number_of_spec {v : Value} {q : rationals.Rational} (h : v = .Item (.Number q)) :
    measures.number_of v ⦃ r => r = q ⦄ := by
  subst h
  simp [measures.number_of, rational_clone_eq]

/-- What is found for a unit among units with their scales. -/
def valueFor (u : Usize) (x : Usize × Value) : Option rationals.Rational :=
  if x.1 = u then numberOf x.2 else none

theorem valueFor_found {units : List Usize} {values : List Value} {u : Usize}
    (hl : values.length = units.length)
    (hn : ∀ v ∈ values, ∃ q, v = .Item (.Number q) ∧ Exact q) (hu : u ∈ units) :
    ∃ q, (units.zip values).findSome? (valueFor u) = some q ∧ Exact q ∧
      (units.zip (values.map val)).find? (fun x => x.1 = u) = some (u, .number (rational q)) := by
  induction units generalizing values with
  | nil => simp at hu
  | cons x units ih =>
    cases values with
    | nil => simp at hl
    | cons v values =>
      obtain ⟨q, rfl, hq⟩ := hn v List.mem_cons_self
      by_cases hx : x = u
      · subst hx
        exact ⟨q, by simp [valueFor, numberOf], hq, by simp [val, item]⟩
      · have hu' : u ∈ units := by
          rcases List.mem_cons.mp hu with h | h
          · exact absurd h.symm hx
          · exact h
        obtain ⟨r, h1, h2, h3⟩ := ih (by simpa using hl)
          (fun w hw => hn w (List.mem_cons_of_mem _ hw)) hu'
        refine ⟨r, ?_, h2, ?_⟩
        · rw [List.zip_cons_cons, List.findSome?_cons]
          simp only [valueFor, hx, ite_false]
          exact h1
        · rw [List.map_cons, List.zip_cons_cons, List.find?_cons]
          simp only [hx, decide_false]
          exact h3

theorem find_value_spec (units : Slice Usize) (values : Slice Value) (u : Usize)
    (hl : values.val.length = units.val.length)
    (hn : ∀ v ∈ values.val, ∃ q, v = .Item (.Number q) ∧ Exact q) :
    measures.find_value units values u
      ⦃ r => r = (units.val.zip values.val).findSome? (valueFor u) ⦄ := by
  unfold measures.find_value measures.find_value_loop
  refine spec_mono (find_loop_spec (Slice.len units) (measures.value_at units values u)
    (g := fun i => ((units.val.zip values.val)[i]?).bind (valueFor u)) (fun i hi => ?_)
    (measures.find_value_loop.body units values u) fun _ _ => rfl) fun r hr => ?_
  · have hi' : i.val < units.val.length := by scalar_tac
    have hi2 : i.val < values.val.length := by omega
    unfold measures.value_at
    step as ⟨x, hx⟩
    have hz : (units.val.zip values.val)[i.val]? =
        some (units.val[i.val], values.val[i.val]) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi2⟩
    rw [hz, Option.bind_some, valueFor]
    simp only
    rw [← hx]
    split_ifs with h
    · step as ⟨v, hv⟩
      obtain ⟨q, hq, -⟩ := hn v (by rw [hv]; exact List.getElem_mem _)
      step with number_of_spec hq as ⟨r, hr⟩
      rw [← hv, hq, hr]
      rfl
    · rw [spec_ok]
  · have hlen : (Slice.len units).val = (units.val.zip values.val).length := by
      rw [List.length_zip, hl]
      simp
    rw [hr, hlen, findSome_range]

/-- 7.11: the scale of a unit. -/
theorem scale_of_spec {p : Program} {family : Usize} {s : measures.Scales}
    (hs : ScalesOk p family s) {u : Usize} (hu : ScaleRead p family s.units.val u) :
    measures.scale_of s u ⦃ q => Exact q ∧
      rational q = scaleOf p family s.units.val (s.values.val.map val) u ⦄ := by
  obtain ⟨unit, hunit, hd⟩ := hu
  unfold measures.scale_of
  step with unit_at_spec hs.family (u := u) (by rw [hunit]; simp) as ⟨r, hr⟩
  rw [hunit] at hr
  cases hr
  have hm : unit ∈ s.family.units.val := by
    rw [unitOf_eq hs.family] at hunit
    exact List.mem_of_getElem? hunit
  have ht := hs.typed unit hm
  unfold scaleOf
  rw [hunit]
  cases hsc : unit.scale with
  | Literal q =>
    rw [hsc] at ht
    simp only [rational_clone_eq, spec_ok]
    exact ⟨ht.1, trivial⟩
  | Dynamic ds =>
    simp only
    step with find_value_spec s.units s.values u hs.length hs.numbers as ⟨o, ho⟩
    obtain ⟨q, h1, h2, h3⟩ := valueFor_found hs.length hs.numbers (hd ds hsc)
    rw [ho, h1, spec_ok, h3]
    exact ⟨h2, rfl⟩

/-! ## Measures and magnitudes -/

/-- An outcome that is a measure of a family and an owner, or any veto. -/
def SizedOutcome (sized : measures.Sized) (o : Outcome) : Prop :=
  ∀ v, o = .Value v → ∃ m : Measure, v = .Item (.Measure m) ∧ m.family = sized.family ∧
    m.owner = sized.owner ∧ Exact m.magnitude

theorem SizedOutcome.outcomeIs {p : Program} {frames : List Frame} {key : Key}
    {sized : measures.Sized} {o : Outcome} {T : Ty} {m : MeasureType} (h : SizedOutcome sized o)
    (hT : IsMeasure T m) (hf : sized.family = m.family)
    (ho : OwnerIs p frames sized.owner m.owned) : OutcomeIs p frames key o T := by
  intro v hv
  obtain ⟨x, rfl, h1, h2, h3⟩ := h v hv
  exact measure_valueIs hT (h1.trans hf) h3 (by rw [h2]; exact ho)

theorem wf_computation (U : Universe) (m : Message) :
    WfOutcome U (.Veto (.Computation m)) := fun ks h => by simp at h

theorem wf_value (U : Universe) (v : Value) : WfOutcome U (.Value v) := fun ks h => by simp at h

/-- 7.11: a number in a unit, for an owner. -/
theorem in_unit_spec (U : Universe) {p : Program} {family : Usize} {s : measures.Scales}
    (hs : ScalesOk p family s) (sized : measures.Sized) {n : rationals.Rational} (hn : Exact n)
    {u : Usize} (hu : ScaleRead p family s.units.val u) :
    measures.in_unit s sized n u ⦃ o => WfOutcome U o ∧ SizedOutcome sized o ∧
      out o = inUnit sized.family sized.owner (rational n)
        (scaleOf p family s.units.val (s.values.val.map val) u) ⦄ := by
  classical
  unfold measures.in_unit
  step with scale_of_spec hs hu as ⟨q, hq, hqv⟩
  rw [← hqv]
  have hq' := (exact_iff q).mp hq
  have hn' := (exact_iff n).mp hn
  step with is_positive_spec hq' as ⟨b, hb⟩
  rw [← rational_eq] at hb
  split_ifs with h
  · step with multiply_spec hn' hq' as ⟨e, he⟩
    rw [← rational_eq, ← rational_eq] at he
    unfold measures.measured
    rw [inUnit, ite_eq_left (hb.mp h)]
    cases e with
    | Value r =>
      obtain ⟨hr, hv⟩ := he.operand
      have hfit : Fits (rational n * rational q) := fits_iff.mpr (hv ▸ hr.fits)
      rw [ite_eq_left hfit]
      simp only [measures.measure, Std.bind_ok, spec_ok]
      refine ⟨wf_value U _, fun v hv' => ?_, ?_⟩
      · cases hv'
        exact ⟨_, rfl, rfl, rfl, (exact_iff r).mpr hr⟩
      · simp only [out, val, item, rational_eq r, hv]
    | TooLarge =>
      have hfit : ¬ Fits (rational n * rational q) := fun hx => he (fits_iff.mp hx)
      rw [ite_eq_right hfit]
      simp only [primitives.veto, spec_ok]
      exact ⟨wf_computation U _, fun v hv => by simp at hv, rfl⟩
  · rw [inUnit, ite_eq_right fun hx => h (hb.mpr hx)]
    simp only [primitives.veto, spec_ok]
    exact ⟨wf_computation U _, fun v hv => by simp at hv, rfl⟩

/-- 7.11: a measure literal. -/
theorem literal_quantity_spec (U : Universe) {p : Program} {s : measures.Scales} {q : Quantity}
    (hs : ScalesOk p q.family s) (hn : Exact q.number) (owner : Option Usize)
    (hu : ScaleRead p q.family s.units.val q.unit) :
    measures.literal s q owner ⦃ o => WfOutcome U o ∧ SizedOutcome ⟨q.family, owner⟩ o ∧
      out o = inUnit q.family owner (rational q.number)
        (scaleOf p q.family s.units.val (s.values.val.map val) q.unit) ⦄ := by
  unfold measures.literal
  exact in_unit_spec U hs ⟨q.family, owner⟩ hn hu

/-- 7.11: the magnitude of a measure in a unit. -/
theorem magnitude_in_spec (U : Universe) {p : Program} {family : Usize} {s : measures.Scales}
    (hs : ScalesOk p family s) {q : rationals.Rational} (hq : Exact q) {u : Usize}
    (hu : ScaleRead p family s.units.val u) :
    measures.magnitude_in s q u ⦃ o => WfOutcome U o ∧ OfKind o .Number ∧
      out o = magnitudeIn (rational q)
        (scaleOf p family s.units.val (s.values.val.map val) u) ⦄ := by
  classical
  unfold measures.magnitude_in
  step with scale_of_spec hs hu as ⟨c, hc, hcv⟩
  rw [← hcv]
  have hc' := (exact_iff c).mp hc
  have hq' := (exact_iff q).mp hq
  step with is_positive_spec hc' as ⟨b, hb⟩
  rw [← rational_eq] at hb
  split_ifs with h
  · have hpos := hb.mp h
    have hne : Rational.value c ≠ 0 := by rw [← rational_eq]; exact hpos.ne'
    step with divide_spec hq' hc' hne as ⟨e, he⟩
    rw [← rational_eq, ← rational_eq] at he
    unfold measures.magnitude
    rw [magnitudeIn, ite_eq_left hpos]
    cases e with
    | Value r =>
      obtain ⟨hr, hv⟩ := he.operand
      have hfit : Fits (rational q / rational c) := fits_iff.mpr (hv ▸ hr.fits)
      rw [ite_eq_left hfit]
      simp only [spec_ok]
      refine ⟨wf_value U _, fun v hv' => ?_, ?_⟩
      · cases hv'
        exact ⟨_, rfl, .number ((exact_iff r).mpr hr)⟩
      · simp only [out, val, item, rational_eq r, hv]
    | TooLarge =>
      have hfit : ¬ Fits (rational q / rational c) := fun hx => he (fits_iff.mp hx)
      rw [ite_eq_right hfit]
      simp only [primitives.veto, spec_ok]
      exact ⟨wf_computation U _, fun v hv => by simp at hv, rfl⟩
  · rw [magnitudeIn, ite_eq_right fun hx => h (hb.mpr hx)]
    simp only [primitives.veto, spec_ok]
    exact ⟨wf_computation U _, fun v hv => by simp at hv, rfl⟩

/-! ## Request values (7.8) -/

/-- An item of a request value is a number within the limit in a unit whose scale is read. -/
def ItemScaled (p : Program) (family : Usize) (units : List Usize) (i : GivenItem) : Prop :=
  ∃ n u, i = .Magnitude n u ∧ Exact n ∧ ScaleRead p family units u

/-- A request value is of measures in units whose scales are read. -/
def GivenScaled (p : Program) (family : Usize) (units : List Usize) : Given → Prop
  | .Item i => ItemScaled p family units i
  | .List is => ∀ i ∈ is.val, ItemScaled p family units i
  | .Rows _ => False

/-- A value of the measures of a request value. -/
def GivenValue (sized : measures.Sized) (g : Given) (v : Value) : Prop :=
  match g with
  | .Item _ => ∃ m : Measure, v = .Item (.Measure m) ∧ m.family = sized.family ∧
      m.owner = sized.owner ∧ Exact m.magnitude
  | .List is => ∃ es : alloc.vec.Vec Element, v = .List es ∧ es.val.length = is.val.length ∧
      ∀ e ∈ es.val, ∃ m : Measure, e = .Ready (.Measure m) ∧ m.family = sized.family ∧
        m.owner = sized.owner ∧ Exact m.magnitude
  | .Rows _ => False

theorem given_outcome_spec (U : Universe) {p : Program} {family : Usize} {s : measures.Scales}
    (hs : ScalesOk p family s) (sized : measures.Sized) {i : GivenItem}
    (hi : ItemScaled p family s.units.val i) :
    measures.given_outcome s sized i ⦃ o => WfOutcome U o ∧ SizedOutcome sized o ∧
      out o = givenItem sized.family sized.owner
        (scaleOf p family s.units.val (s.values.val.map val)) i ⦄ := by
  obtain ⟨n, u, rfl, hn, hu⟩ := hi
  unfold measures.given_outcome
  exact in_unit_spec U hs sized hn hu

/-- The reason of an outcome that is a veto. -/
def vetoOf : Out → Option Why
  | .veto r => some r
  | .value _ => none

theorem listOut_veto {outs : List Out} {r : Why} (h : outs.findSome? vetoOf = some r) :
    listOut outs = .veto r := by
  unfold listOut
  change (match outs.findSome? vetoOf with
    | some r => Out.veto r
    | none => _) = _
  rw [h]

/-- The elements of a request list so far, or the first veto. -/
def ReadsTo (U : Universe) (sized : measures.Sized) (outs : List Out) : measures.Reading → Prop
  | .Veto r => WfOutcome U (.Veto r) ∧ outs.findSome? vetoOf = some (why r)
  | .Elements es => ∃ ms : List Measure, es.val = ms.map (fun m => .Ready (.Measure m)) ∧
      outs = (ms.map fun m => item (.Measure m)).map Out.value ∧
      ∀ m ∈ ms, m.family = sized.family ∧ m.owner = sized.owner ∧ Exact m.magnitude

theorem add_given_measure_spec (U : Universe) {p : Program} {family : Usize}
    {s : measures.Scales} (hs : ScalesOk p family s) (sized : measures.Sized)
    (items : Slice GivenItem) (hi : ∀ i ∈ items.val, ItemScaled p family s.units.val i)
    {reading : measures.Reading} {i : Usize} {g : GivenItem} (hg : items.val[i.val]? = some g)
    {outs : List Out} (h : ReadsTo U sized outs reading) (hl : outs.length < Usize.max) :
    measures.add_given s sized items reading i ⦃ r => ReadsTo U sized (outs ++
      [givenItem sized.family sized.owner
        (scaleOf p family s.units.val (s.values.val.map val)) g]) r ⦄ := by
  unfold measures.add_given
  cases reading with
  | Veto r =>
    rw [spec_ok]
    exact ⟨h.1, by rw [List.findSome?_append, h.2]; rfl⟩
  | Elements es =>
    obtain ⟨ms, h1, h2, h3⟩ := h
    have hlt : i.val < items.val.length := (List.getElem?_eq_some_iff.mp hg).1
    simp only
    step as ⟨g', hg'⟩
    have : g' = g := by
      rw [List.getElem?_eq_getElem hlt, ← hg'] at hg
      exact Option.some.inj hg
    subst this
    step with given_outcome_spec U hs sized (hi _ (List.mem_of_getElem? hg)) as ⟨o, ho1, ho2, ho3⟩
    rw [← ho3]
    unfold measures.add_outcome
    cases o with
    | Veto r =>
      rw [spec_ok]
      refine ⟨ho1, ?_⟩
      have hnone : outs.findSome? vetoOf = none := by
        rw [h2, List.findSome?_eq_none_iff]
        intro x hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        rfl
      rw [List.findSome?_append, hnone]
      rfl
    | Value v =>
      obtain ⟨m, rfl, hm1, hm2, hm3⟩ := ho2 v rfl
      have hlen : es.val.length < Usize.max := by
        rw [h2] at hl
        rw [h1]
        simpa using hl
      simp only [measures.with_element]
      step as ⟨es', hes'⟩
      refine ⟨ms ++ [m], ?_, ?_, ?_⟩
      · rw [hes', h1, List.map_append]
        rfl
      · rw [h2, List.map_append, List.map_append]
        rfl
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact h3 x hx
        · rw [List.mem_singleton.mp hx]
          exact ⟨hm1, hm2, hm3⟩

/-- 7.8: a request value of measures. -/
theorem given_measures_spec (U : Universe) {p : Program} {family : Usize} {s : measures.Scales}
    (hs : ScalesOk p family s) (sized : measures.Sized) {g : Given}
    (hg : GivenScaled p family s.units.val g) :
    measures.given s sized g ⦃ o => WfOutcome U o ∧
      (∀ v, o = .Value v → GivenValue sized g v) ∧
      out o = givenOut sized.family sized.owner
        (scaleOf p family s.units.val (s.values.val.map val)) g ⦄ := by
  unfold measures.given
  cases g with
  | Rows ns => exact absurd hg id
  | Item i =>
    refine spec_mono (given_outcome_spec U hs sized hg) ?_
    rintro o ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩
  | List is =>
    have hmax : is.val.length ≤ Usize.max := is.property
    have hloop := build_loop_spec (Slice.len (alloc.vec.Vec.deref is))
      (fun a i => measures.add_given s sized (alloc.vec.Vec.deref is) a i)
      (fun i a => ReadsTo U sized ((is.val.take i).map (givenItem sized.family sized.owner
        (scaleOf p family s.units.val (s.values.val.map val)))) a)
      (.Elements (alloc.vec.Vec.new Element)) ⟨[], by simp, by simp, by simp⟩ (by
        intro a i hi ha
        have hi' : i.val < is.val.length := by simpa using hi
        have hge : is.val[i.val]? = some is.val[i.val] := List.getElem?_eq_getElem hi'
        have hstep := add_given_measure_spec U hs sized (alloc.vec.Vec.deref is)
          (by rw [deref_val]; exact hg) (i := i) (g := is.val[i.val])
          (by rw [deref_val]; exact hge) ha (by
            rw [List.length_map, List.length_take]
            omega)
        refine spec_mono hstep fun r hr => ?_
        rw [take_next hge, List.map_append]
        exact hr)
      (fun a i => measures.read_list_loop.body s.family s.units s.values sized
        (alloc.vec.Vec.deref is) a i) (fun _ _ => rfl)
    simp only [measures.given_list, measures.read_list, measures.read_list_loop]
    step with hloop as ⟨r, hr⟩
    have hr' : ReadsTo U sized (is.val.map (givenItem sized.family sized.owner
        (scaleOf p family s.units.val (s.values.val.map val)))) r := by simpa using hr
    cases r with
    | Veto r =>
      rw [spec_ok]
      refine ⟨hr'.1, fun v hv => by simp at hv, ?_⟩
      rw [givenOut, listOut_veto hr'.2]
      rfl
    | Elements es =>
      obtain ⟨ms, h1, h2, h3⟩ := hr'
      rw [spec_ok]
      refine ⟨wf_value U _, fun v hv => ?_, ?_⟩
      · cases hv
        refine ⟨es, rfl, ?_, fun e he => ?_⟩
        · have := congrArg List.length h2
          rw [h1]
          simpa using this.symm
        · rw [h1] at he
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
          exact ⟨m, rfl, h3 m hm⟩
      · rw [givenOut, h2, listOut_values]
        simp only [out, val, h1, List.map_map]
        rfl

/-- 7.2: the units that a request value of a measure type is in. -/
theorem shape_units {p : Program} {g : Given} {T : Ty} {m : MeasureType} (h : Shape p g T)
    (hm : measureOf T = some m) : ∀ u ∈ givenUnits g, UnitOfType p m u := by
  have hb : T.base = .Measure m := by
    unfold measureOf at hm
    split at hm
    · next h => rw [h, Option.some.inj hm]
    · simp at hm
  intro u hu
  cases h with
  | @item i T hl hi =>
    rw [hb] at hi
    cases hi with
    | magnitude hx hu' =>
      rw [List.mem_singleton.mp hu]
      exact hu'
    | _ => simp [givenUnits] at hu
  | @list is T hl hk hlen hi =>
    rw [givenUnits_list] at hu
    obtain ⟨i, hmi, hiu⟩ := List.mem_filterMap.mp hu
    have hi' := hi i hmi
    rw [hb] at hi'
    cases hi' with
    | magnitude hx hu' =>
      cases hiu
      exact hu'
    | _ => simp [itemUnit] at hiu
  | rows => simp [givenUnits] at hu

/-- 7.2: a request value of the shape of a measure type, whose scales are read. -/
theorem givenScaled_of_shape {p : Program} {g : Given} {T : Ty} {m : MeasureType}
    {units : List Usize} (h : Shape p g T) (hm : measureOf T = some m)
    (hu : ∀ u ∈ givenUnits g, ScaleRead p m.family units u) (hr : ∀ ns, g ≠ .Rows ns) :
    GivenScaled p m.family units g := by
  have hb : T.base = .Measure m := by
    unfold measureOf at hm
    split at hm
    · next h => rw [h, Option.some.inj hm]
    · simp at hm
  cases h with
  | @item i T hl hi =>
    rw [hb] at hi
    cases hi with
    | boolean hk => simp [baseKind] at hk
    | number hk => simp [baseKind] at hk
    | ratio hk => simp [baseKind] at hk
    | magnitude hx hu' => exact ⟨_, _, rfl, hx, hu _ (by simp [givenUnits])⟩
  | @list is T hl hk hlen hi =>
    intro i hmi
    have hi' := hi i hmi
    rw [hb] at hi'
    cases hi' with
    | boolean hk => simp [baseKind] at hk
    | number hk => simp [baseKind] at hk
    | ratio hk => simp [baseKind] at hk
    | magnitude hx hu' =>
      refine ⟨_, _, rfl, hx, hu _ ?_⟩
      rw [givenUnits_list]
      exact List.mem_filterMap.mpr ⟨_, hmi, rfl⟩
  | rows => exact absurd rfl (hr _)

/-- A value of the measures of a request value is of the type of the shape. -/
theorem GivenValue.valueIs {p : Program} {frames : List Frame} {key : Key} {g : Given} {T : Ty}
    {m : MeasureType} {sized : measures.Sized} {v : Value} (h : GivenValue sized g v)
    (hs : Shape p g T) (hm : measureOf T = some m) (hf : sized.family = m.family)
    (ho : OwnerIs p frames sized.owner m.owned) : ValueIs p frames key v T := by
  have hb : T.base = .Measure m := by
    unfold measureOf at hm
    split at hm
    · next h => rw [h, Option.some.inj hm]
    · simp at hm
  cases hs with
  | item hl hi =>
    obtain ⟨x, rfl, h1, h2, h3⟩ := h
    exact measure_valueIs ⟨hl, hb⟩ (h1.trans hf) h3 (by rw [h2]; exact ho)
  | list hl hk hlen hi =>
    obtain ⟨es, rfl, h1, h2⟩ := h
    refine .list hl (by omega) fun e he => ?_
    obtain ⟨x, rfl, hx1, hx2, hx3⟩ := h2 e he
    rw [hb]
    exact .ready (.measure (hx1.trans hf) hx3 (by rw [hx2]; exact ho))
  | rows => exact absurd h id

/-! ## Primitives whose result is a measure (7.11) -/

/-- A number as a measure. -/
theorem sized_outcome_spec (sized : measures.Sized) {o : Outcome} (hk : OfKind o .Number) :
    measures.sized_outcome sized o ⦃ r => (∀ U, WfOutcome U o → WfOutcome U r) ∧
      SizedOutcome sized r ∧ out r = measured sized.family sized.owner (out o) ⦄ := by
  unfold measures.sized_outcome
  cases o with
  | Veto r =>
    rw [spec_ok]
    exact ⟨fun _ h => h, fun v hv => by simp at hv, rfl⟩
  | Value v =>
    obtain ⟨i, rfl, hi⟩ := hk v rfl
    cases hi with
    | number hq =>
      simp only [measures.measure, Std.bind_ok, spec_ok]
      refine ⟨fun U _ => wf_value U _, fun v hv => ?_, rfl⟩
      cases hv
      exact ⟨_, rfl, rfl, rfl, hq⟩

/-- 8.2: the row of an operator on numbers of one family. -/
theorem OfFamily.row {p : Program} {op : Operator} {es : List Usize} (h : OfFamily op es.length)
    (he : ∀ e ∈ es, HasMeasure p e fun _ => True) :
    ∃ ks, List.Forall₂ (HasBase p) es ks ∧ Row op ks .Number := by
  have hone : es.length = 1 → List.Forall₂ (HasBase p) es [.Number] := by
    intro hl
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    exact .cons (.inr ⟨rfl, he a (by simp)⟩) .nil
  have htwo : es.length = 2 → List.Forall₂ (HasBase p) es [.Number, .Number] := by
    intro hl
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
    exact .cons (.inr ⟨rfl, he a (by simp)⟩) (.cons (.inr ⟨rfl, he b (by simp)⟩) .nil)
  rcases h with ⟨ho, hl⟩ | ⟨ho, hl | hl⟩ | ⟨rfl, hl⟩
  · refine ⟨_, htwo hl, .additive ?_ (.inl rfl)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    tauto
  · exact ⟨_, hone hl, .rounding ho (.inl rfl)⟩
  · exact ⟨_, htwo hl, .stepping ho (.inl rfl)⟩
  · exact ⟨_, hone hl, .absolute (.inl rfl)⟩

theorem HasMeasure.imp {p : Program} {e : Usize} {P Q : MeasureType → Prop}
    (h : HasMeasure p e P) (hi : ∀ m, P m → Q m) : HasMeasure p e Q := by
  obtain ⟨n, m, h1, h2, h3⟩ := h
  exact ⟨n, m, h1, h2, hi m h3⟩

theorem ScalesToNumber.row {p : Program} {op : Operator} {es : List Usize}
    (h : ScalesToNumber p op es) : ∃ ks, List.Forall₂ (HasBase p) es ks ∧ Row op ks .Number := by
  obtain ⟨a, b, k, l, rfl, ha, hb, hr⟩ := h
  exact ⟨[k, l], .cons ha (.cons hb .nil), hr⟩

theorem NumericTerm.base {p : Program} {e : Usize} (h : NumericTerm p e) :
    ∃ k, Numeric k ∧ HasBase p e k := by
  rcases h with h | h
  · exact ⟨_, .inl rfl, .inl h⟩
  · exact ⟨_, .inr rfl, .inl h⟩

/-- 6.3, 8.2: the row of a primitive whose result is a measure. -/
theorem SizedTyped.row {p : Program} {op : Operator} {es : List Usize} {sizing : Sizing} {T : Ty}
    (h : SizedTyped p op es sizing T) :
    ∃ ks, List.Forall₂ (HasBase p) es ks ∧ Row op ks .Number := by
  obtain ⟨m, hT, h⟩ := h
  cases sizing with
  | Fresh family owner =>
    obtain ⟨hf, ⟨-, -, hof, he⟩ | ⟨-, hs, -⟩⟩ := h
    · exact OfFamily.row hof fun e hm => (he e hm).imp fun _ _ => trivial
    · exact ScalesToNumber.row hs
  | Keep j =>
    obtain ⟨-, ⟨e, hej, hem⟩, ⟨hof, he⟩ | ⟨a, b, rfl, h⟩⟩ := h
    · exact OfFamily.row hof fun e hm => (he e hm).imp fun _ _ => trivial
    · have hem' : HasBase p e .Number := .inr ⟨rfl, hem.imp fun _ _ => trivial⟩
      rcases h with ⟨hj, hsc, hb⟩ | ⟨hj, rfl, ha⟩
      · rw [hj] at hej
        cases hej
        obtain ⟨k, hk, hbk⟩ := hb.base
        refine ⟨[.Number, k], .cons hem' (.cons hbk .nil), ?_⟩
        simp only [Scaling, List.mem_cons, List.not_mem_nil, or_false] at hsc
        rcases hsc with rfl | rfl
        · exact .product hk
        · exact .quotient (.inl rfl) hk
      · rw [hj] at hej
        cases hej
        obtain ⟨k, hk, hak⟩ := ha.base
        refine ⟨[k, .Number], .cons hak (.cons hem' .nil), ?_⟩
        rcases hk with rfl | rfl
        · exact .product (.inl rfl)
        · exact .productRight

/-- 6.3, 7.11: a primitive whose result is a measure, on values of the types of its operands. -/
theorem apply_sized_spec (U : Universe) {p : Program} {frames : List Frame} {key : Key}
    {op : Operator} {es : List Usize} {sizing : Sizing} {T : Ty}
    (ht : SizedTyped p op es sizing T) (owner : Option Usize)
    (ho : ∀ family e m, sizing = .Fresh family e → IsMeasure T m → OwnerIs p frames owner m.owned)
    (vs : Slice Value)
    (hv : List.Forall₂ (fun e v => ∃ node, p.terms.val[e.val]? = some node ∧
      ValueIs p frames key v node.ty) es vs.val) :
    measures.apply_sized op sizing owner vs ⦃ o => WfOutcome U o ∧ OutcomeIs p frames key o T ∧
      out o = applySized op sizing owner (vs.val.map val) ⦄ := by
  obtain ⟨ks, hks, hrow⟩ := ht.row
  have hbases := apply_bases_spec U op vs (bases_of_kinds hks hv) hrow
  obtain ⟨m, hT, ht⟩ := ht
  unfold measures.apply_sized
  cases sizing with
  | Fresh family e =>
    simp only [measures.result_sized, Std.bind_ok]
    step with hbases as ⟨o, ho1, ho2, ho3⟩
    refine spec_mono (sized_outcome_spec ⟨family, owner⟩ ho2) ?_
    rintro r ⟨h1, h2, h3⟩
    refine ⟨h1 U ho1, h2.outcomeIs hT ht.1.symm (ho family e m rfl hT), ?_⟩
    rw [h3, ho3]
    rfl
  | Keep j =>
    obtain ⟨-, ⟨e, hej, n, a, hn, ha, hfit⟩, -⟩ := ht
    obtain ⟨v, hvj, n', hn', hvt⟩ : ∃ v, vs.val[j.val]? = some v ∧ ∃ node,
        p.terms.val[e.val]? = some node ∧ ValueIs p frames key v node.ty := by
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hej
      have hlt' : j.val < vs.val.length := by rw [← hv.length_eq]; exact hlt
      exact ⟨vs.val[j.val], List.getElem?_eq_getElem hlt', hv.get hlt hlt'⟩
    rw [hn] at hn'
    cases hn'
    obtain ⟨x, rfl, hx1, hx2, hx3⟩ := hvt.measure_of ha
    have hres : measures.result_sized (.Keep j) owner vs
        ⦃ r => r = ⟨x.family, x.owner⟩ ⦄ := by
      have hlt : j.val < vs.val.length := (List.getElem?_eq_some_iff.mp hvj).1
      simp only [measures.result_sized]
      step as ⟨v, hve⟩
      have : v = .Item (.Measure x) := by
        rw [List.getElem?_eq_getElem hlt, ← hve] at hvj
        exact Option.some.inj hvj
      subst this
      simp only [measures.family_of, measures.owner_of, Std.bind_ok, spec_ok]
    step with hres as ⟨sized, hsized⟩
    subst hsized
    step with hbases as ⟨o, ho1, ho2, ho3⟩
    refine spec_mono (sized_outcome_spec ⟨x.family, x.owner⟩ ho2) ?_
    rintro r ⟨h1, h2, h3⟩
    refine ⟨h1 U ho1, h2.outcomeIs hT (hx1.trans hfit.1.1) (hx3.lift hfit.2), ?_⟩
    rw [h3, ho3, applySized, List.getElem?_map, hvj]
    rfl

/-! ## `sum` of measures (7.10) -/

theorem sum_sized_spec (U : Universe) (sized : measures.Sized) (values : Slice Value)
    (hv : ∀ v ∈ values.val, ValueOfKind (baseValue v) .Number) :
    evaluation.sum_sized sized values ⦃ o => WfOutcome U o ∧ SizedOutcome sized o ∧
      out o = measured sized.family sized.owner
        (foldOut .Add (.number 0) ((values.val.map val).map Rules.base)) ⦄ := by
  unfold evaluation.sum_sized
  step with bases_spec values as ⟨b, hb⟩
  have hkinds : ∀ v ∈ (alloc.vec.Vec.deref b).val, ValueOfKind v (amountKind .Number) := by
    intro v hm
    rw [deref_val, hb] at hm
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    exact hv w hw
  step with sum_outcome_spec U .Number (alloc.vec.Vec.deref b) hkinds as ⟨o, ho1, ho2, ho3⟩
  refine spec_mono (sized_outcome_spec sized ho2) ?_
  rintro r ⟨h1, h2, h3⟩
  refine ⟨h1 U ho1, h2, ?_⟩
  rw [h3, ho3, deref_val, hb, baseValue_map]
  rfl

/-- What a sum takes: values of the kind, or values whose bases are numbers. -/
def SumTakes (total : Total) (v : Value) : Prop :=
  match total with
  | .Amount kind => ValueOfKind v (amountKind kind)
  | _ => ValueOfKind (baseValue v) .Number

/-- What a sum gives. -/
def SumGives (total : Total) (owner : Option Usize) (o : Outcome) : Prop :=
  match total with
  | .Amount kind => OfKind o (amountKind kind)
  | .Loose family => SizedOutcome ⟨family, owner⟩ o
  | .Owned family _ => SizedOutcome ⟨family, owner⟩ o

/-- 7.10: `sum`, with its owner. -/
theorem sum_of_spec (U : Universe) (total : Total) (owner : Option Usize) (values : Slice Value)
    (hv : ∀ v ∈ values.val, SumTakes total v) :
    evaluation.sum_of total owner values ⦃ o => WfOutcome U o ∧ SumGives total owner o ∧
      out o = sumOut total owner (values.val.map val) ⦄ := by
  unfold evaluation.sum_of
  cases total with
  | Amount kind => exact sum_outcome_spec U kind values hv
  | Loose family => exact sum_sized_spec U ⟨family, owner⟩ values hv
  | Owned family e => exact sum_sized_spec U ⟨family, owner⟩ values hv

end Lemma.Proofs
