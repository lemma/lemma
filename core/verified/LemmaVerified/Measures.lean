import LemmaVerified.Folds
import LemmaVerified.Orders

/-! Measures (`core/src/measures.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs Rules

/-! ## Units -/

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

theorem givenUnits_list (is : alloc.vec.Vec GivenItem) :
    givenUnits (.List is) = is.val.flatMap itemUnits := rfl

theorem add_end_unit_spec {p : Program} {family : Usize} {f : Family}
    (hf : p.families.val[family.val]? = some f) (units : alloc.vec.Vec Usize) (e : GivenEnd)
    (hu : ∀ u ∈ endUnits e, unitOf p family u ≠ none) (hl : units.val.length < Usize.max) :
    measures.add_end_unit f units e
      ⦃ r => r.val = (endUnits e).foldl (addUnit p family) units.val ⦄ := by
  unfold measures.add_end_unit
  cases e with
  | Magnitude n u => exact add_unit_spec hf units (hu u (by simp [endUnits])) hl
  | _ => simp [endUnits]

theorem endUnits_length (e : GivenEnd) : (endUnits e).length ≤ 1 := by
  cases e <;> simp [endUnits]

theorem foldl_addUnit_length (p : Program) (family : Usize) (us all : List Usize) :
    (us.foldl (addUnit p family) all).length ≤ all.length + us.length := by
  induction us generalizing all with
  | nil => simp
  | cons u us ih =>
    have h1 := ih (addUnit p family all u)
    have h2 := addUnit_length p family all u
    simp only [List.foldl_cons, List.length_cons]
    omega

theorem add_item_unit_spec {p : Program} {family : Usize} {f : Family}
    (hf : p.families.val[family.val]? = some f) (units : alloc.vec.Vec Usize) (i : GivenItem)
    (hu : ∀ u ∈ itemUnits i, unitOf p family u ≠ none)
    (hl : units.val.length + 1 < Usize.max) :
    measures.add_item_unit f units i
      ⦃ r => r.val = (itemUnits i).foldl (addUnit p family) units.val ⦄ := by
  unfold measures.add_item_unit
  cases i with
  | Magnitude n u => exact add_unit_spec hf units (hu u (by simp [itemUnits])) (by omega)
  | Range a b =>
    simp only [itemUnits, List.mem_append] at hu
    simp only
    step with add_end_unit_spec hf units a (fun u h => hu u (.inl h)) (by omega) as ⟨v, hv⟩
    refine spec_mono (add_end_unit_spec hf v b (fun u h => hu u (.inr h)) ?_) fun r hr => ?_
    · have h1 := foldl_addUnit_length p family (endUnits a) units.val
      have h2 := endUnits_length a
      rw [hv]
      omega
    · rw [hr, hv, itemUnits, List.foldl_append]
  | _ => simp [itemUnits]

theorem itemUnits_length (i : GivenItem) : (itemUnits i).length ≤ 2 := by
  cases i with
  | Range a b =>
    have h1 := endUnits_length a
    have h2 := endUnits_length b
    simp only [itemUnits, List.length_append]
    omega
  | _ => simp [itemUnits]

theorem flatMap_itemUnits_length (is : List GivenItem) :
    (is.flatMap itemUnits).length ≤ 2 * is.length := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have := itemUnits_length i
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- The dynamic units that a request value is in. -/
theorem given_units_spec {p : Program} {family : Usize} {f : Family}
    (hf : p.families.val[family.val]? = some f) (g : Given)
    (hlen : ∀ is, g = .List is → 2 * is.val.length < Usize.max)
    (hu : ∀ u ∈ givenUnits g, unitOf p family u ≠ none) :
    measures.given_units f g ⦃ r => r.val = dynamicUnits p family (givenUnits g) ⦄ := by
  unfold measures.given_units
  cases g with
  | Rows ns => simp [givenUnits, dynamicUnits]
  | Item i =>
    refine spec_mono (add_item_unit_spec hf _ i hu (by simp; scalar_tac)) fun r hr => ?_
    rw [hr]
    rfl
  | List is =>
    have hmax := hlen is rfl
    rw [givenUnits_list] at hu ⊢
    have hloop := build_loop_spec (Slice.len (alloc.vec.Vec.deref is))
      (fun a i => measures.add_unit_at f a (alloc.vec.Vec.deref is) i)
      (fun i a => a.val = dynamicUnits p family ((is.val.take i).flatMap itemUnits))
      (alloc.vec.Vec.new Usize) (by simp [dynamicUnits]) (by
        intro a i hi ha
        have hi' : i.val < is.val.length := by simpa using hi
        have hl : a.val.length + 1 < Usize.max := by
          rw [ha]
          have h1 := dynamicUnits_length p family ((is.val.take i.val).flatMap itemUnits)
          have h2 := flatMap_itemUnits_length (is.val.take i.val)
          rw [List.length_take] at h2
          omega
        unfold measures.add_unit_at
        step as ⟨g, hg⟩
        have hge : is.val[i.val]? = some g := by
          rw [List.getElem?_eq_getElem hi', hg]
          simp
        refine spec_mono (add_item_unit_spec hf a g (fun u hiu => hu u ?_) hl) fun r hr => ?_
        · exact List.mem_flatMap.mpr ⟨g, List.mem_of_getElem? hge, hiu⟩
        · rw [hr, ha, take_next hge, List.flatMap_append, dynamicUnits_eq, dynamicUnits_eq,
            List.foldl_append]
          simp)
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
  families : s.families.val = p.families.val
  ofFamily : s.family = family
  typed : ∀ f, p.families.val[family.val]? = some f → FamilyTyped p f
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
  obtain ⟨f, hf⟩ : ∃ f, p.families.val[family.val]? = some f := by
    cases hf : p.families.val[family.val]? with
    | none => simp [unitOf, hf] at hunit
    | some f => exact ⟨f, rfl⟩
  unfold measures.scale_of measures.unit_scale
  have hf' := hf
  rw [← hs.families, ← hs.ofFamily] at hf'
  obtain ⟨hfl, hfe⟩ := List.getElem?_eq_some_iff.mp hf'
  step as ⟨g, hg⟩
  rw [hfe] at hg
  subst hg
  step with unit_at_spec hf (u := u) (by rw [hunit]; simp) as ⟨r, hr⟩
  rw [hunit] at hr
  cases hr
  have hm : unit ∈ g.units.val := by
    rw [unitOf_eq hf] at hunit
    exact List.mem_of_getElem? hunit
  have ht := hs.typed g hf unit hm
  unfold scaleOf
  rw [hunit]
  cases hsc : unit.scale with
  | Literal q =>
    rw [hsc] at ht
    simp only [rational_clone_eq, spec_ok]
    exact ⟨ht.1, by simp only [hsc]⟩
  | Dynamic ds =>
    simp only
    step with find_value_spec s.units s.values u hs.length hs.numbers as ⟨o, ho⟩
    obtain ⟨q, h1, h2, h3⟩ := valueFor_found hs.length hs.numbers (hd ds hsc)
    rw [ho, h1, spec_ok, h3]
    exact ⟨h2, by simp only [hsc]⟩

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
      · simp only [out, val, item, measureVal, rational_eq r, hv]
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

/-- How a request value is read, with scales that are read. -/
noncomputable def readerOf (p : Program) (s : measures.Scales) (r : measures.Reader) : Reader :=
  ⟨r.sized.family, r.sized.owner, scaleOf p s.family s.units.val (s.values.val.map val), r.offset⟩

/-- What is known where a request value of a type is read: its measures are of the family and the
owner, and the scales of their units are read. -/
structure ReadsAs (p : Program) (frames : List Frame) (s : measures.Scales) (r : measures.Reader)
    (units : List Usize) (T : Base) : Prop where
  scales : ScalesOk p r.sized.family s
  offset : Calendar.ValidOffset r.offset.val
  family : ∀ m, baseMeasure T = some m → m.family = r.sized.family
  owner : ∀ m, baseMeasure T = some m → OwnerIs p frames r.sized.owner m.owned
  read : ∀ u ∈ units, ScaleRead p r.sized.family s.units.val u

/-- An outcome that is an item of a type, or any veto. -/
def ItemOutcome (p : Program) (frames : List Frame) (T : Base) (o : Outcome) : Prop :=
  ∀ v, o = .Value v → ∃ i, v = .Item i ∧ ∀ n, ItemIs p frames n i T

theorem measures_item_spec {p : Program} {frames : List Frame} {T : Base} {i : Item}
    (h : ∀ n, ItemIs p frames n i T) (U : Universe) : measures.item i
      ⦃ o => WfOutcome U o ∧ ItemOutcome p frames T o ∧ out o = .value (item i) ⦄ := by
  unfold measures.item
  rw [spec_ok]
  refine ⟨wf_value U _, fun v hv => ?_, rfl⟩
  cases hv
  exact ⟨i, rfl, h⟩

theorem SizedOutcome.item {p : Program} {frames : List Frame} {sized : measures.Sized}
    {o : Outcome} {m : MeasureType} (h : SizedOutcome sized o) (hf : m.family = sized.family)
    (ho : OwnerIs p frames sized.owner m.owned) : ItemOutcome p frames (.Measure m) o := by
  intro v hv
  obtain ⟨x, rfl, h1, h2, h3⟩ := h v hv
  exact ⟨_, rfl, fun n => .measure (h1.trans hf.symm) h3 (by rw [h2]; exact ho)⟩

/-- 3.4: a date in the offset of the request. -/
theorem placed_date_spec (w : WrittenDate) (offset : I64) (hw : Calendar.ValidDate w.date)
    (ho : Calendar.ValidOffset offset.val) : dates.placed_date w offset
      ⦃ d => d = placedDate w offset ∧ Calendar.ValidDate d ⦄ := by
  unfold dates.placed_date placedDate
  split_ifs with h
  · rw [spec_ok]
    exact ⟨rfl, hw⟩
  · unfold dates.in_offset
    obtain ⟨h1, h2, -⟩ := hw
    cases hd : w.date with
    | Day day o =>
      rw [hd] at h1 h2
      rw [spec_ok]
      exact ⟨rfl, h1, h2, ho⟩
    | Instant micros o =>
      rw [hd] at h1 h2
      rw [spec_ok]
      exact ⟨rfl, h1, h2, ho⟩

/-- 3.4: a time in the offset of the request. -/
theorem placed_time_spec (w : WrittenTime) (offset : I64) (hw : Calendar.ValidTime w.time)
    (ho : Calendar.ValidOffset offset.val) : dates.placed_time w offset
      ⦃ t => t = placedTime w offset ∧ Calendar.ValidTime t ⦄ := by
  unfold dates.placed_time placedTime
  split_ifs with h
  · rw [spec_ok]
    exact ⟨rfl, hw⟩
  · rw [spec_ok]
    exact ⟨rfl, hw.low, hw.high, ho⟩

/-- 7.8: an end of a request range. -/
theorem given_end_spec (U : Universe) {p : Program} {frames : List Frame} {s : measures.Scales}
    {r : measures.Reader} {e : GivenEnd} {x : EndType}
    (h : ReadsAs p frames s r (endUnits e) (.Range x)) (he : EndShape p e x) :
    measures.given_end s r e ⦃ o => WfOutcome U o ∧ ItemOutcome p frames (endBase x) o ∧
      out o = givenEnd (readerOf p s r) e ⦄ := by
  unfold measures.given_end
  cases he with
  | number hx =>
    simp only [rational_clone_eq, Std.bind_ok]
    exact measures_item_spec (fun n => .number rfl hx) U
  | ratio hx =>
    simp only [rational_clone_eq, Std.bind_ok]
    exact measures_item_spec (fun n => .ratio rfl hx) U
  | date hd =>
    simp only
    step with placed_date_spec _ _ hd h.offset as ⟨d, hde, hdv⟩
    refine spec_mono (measures_item_spec (T := .Date) (frames := frames) (p := p) (fun n => .date rfl hdv) U) fun o ho => ?_
    exact ⟨ho.1, ho.2.1, by rw [ho.2.2, hde]; rfl⟩
  | time ht =>
    simp only
    step with placed_time_spec _ _ ht h.offset as ⟨t, hte, htv⟩
    refine spec_mono (measures_item_spec (T := .Time) (frames := frames) (p := p) (fun n => .time rfl htv) U) fun o ho => ?_
    exact ⟨ho.1, ho.2.1, by rw [ho.2.2, hte]; rfl⟩
  | @magnitude q u m hx hu =>
    refine spec_mono (in_unit_spec U h.scales r.sized hx (h.read u (by simp [endUnits])))
      fun o ho => ⟨ho.1, ho.2.1.item (h.family m rfl) (h.owner m rfl), ?_⟩
    rw [ho.2.2, givenEnd, readerOf, h.scales.ofFamily]

/-- The ends of ranges of a type are in an order, when they have one. -/
theorem comparable_ends {p : Program} {frames : List Frame} {n : Nat} {a b : Item} {x : EndType}
    (ha : ItemIs p frames n a (endBase x)) (hb : ItemIs p frames n b (endBase x)) :
    Comparable a b := by
  cases x <;> cases ha <;> cases hb <;>
    first
      | exact .number ‹_› ‹_›
      | exact .ratio ‹_› ‹_›
      | exact .date ‹_› ‹_›
      | exact .time
      | exact .measure ‹_› ‹_›
      | simp_all [baseKind, endBase]

theorem compareVals_swap (a b : Val) :
    compareVals b a = (compareVals a b).map Ordering.swap := by
  have h1 : ∀ x y : ℚ, (compare x y).swap = compare y x :=
    fun _ _ => Std.OrientedOrd.eq_swap.symm
  have h2 : ∀ x y : Int, (compare x y).swap = compare y x :=
    fun _ _ => Std.OrientedOrd.eq_swap.symm
  cases a <;> cases b <;> simp only [compareVals, Option.map_none, Option.map_some, h1, h2]
  split_ifs <;> simp_all

theorem end_of_spec {p : Program} {frames : List Frame} {n : Nat} {i : Item} {x : EndType}
    (h : ItemIs p frames n i (endBase x)) :
    primitives.end_of i ⦃ e => endItem e = i ⦄ := by
  unfold primitives.end_of
  cases x <;> cases h <;> simp_all [baseKind, endBase, rational_clone_eq, measure_clone, endItem]

theorem range_ordered_spec {p : Program} {frames : List Frame} {a b : Item} {x : EndType}
    (ha : ∀ n, ItemIs p frames n a (endBase x)) (hb : ∀ n, ItemIs p frames n b (endBase x))
    {o : Ordering} (ho : compareVals (item a) (item b) = some o) (hne : o ≠ .gt) (U : Universe) :
    primitives.range a b ⦃ r => WfOutcome U r ∧ ItemOutcome p frames (.Range x) r ∧
      out r = .value (.range (item a) (item b)) ⦄ := by
  unfold primitives.range
  step with end_of_spec (ha 0) as ⟨l, hl⟩
  step with end_of_spec (hb 0) as ⟨u, hu⟩
  refine ⟨wf_value U _, fun v hv => ?_, ?_⟩
  · cases hv
    refine ⟨_, rfl, fun n => .range (by rw [hl]; exact ha n) (by rw [hu]; exact hb n) ⟨o, ?_, hne⟩⟩
    rw [← item_endItem, ← item_endItem, hl, hu]
    exact ho
  · rw [← hl, ← hu, item_endItem, item_endItem]
    rfl

/-- 7.12: the range of two items of the type of its ends. -/
theorem range_items_spec {p : Program} {frames : List Frame} {a b : Item} {x : EndType}
    (ha : ∀ n, ItemIs p frames n a (endBase x)) (hb : ∀ n, ItemIs p frames n b (endBase x))
    (U : Universe) :
    primitives.range_of a b ⦃ r => WfOutcome U r ∧ ItemOutcome p frames (.Range x) r ∧
      out r = rangeOut (.value (item a)) (.value (item b)) ⦄ := by
  unfold primitives.range_of
  step with compare_items_spec (comparable_ends (ha 0) (hb 0)) as ⟨o, ho⟩
  have happ : rangeOut (.value (item a)) (.value (item b)) =
      match compareVals (item a) (item b) with
      | none => .veto (.computation .NoOrdering)
      | some .gt => .value (.range (item b) (item a))
      | some _ => .value (.range (item a) (item b)) := by
    simp only [rangeOut, applyDates, Option.getD_some]
    rfl
  rw [happ, ← ho]
  cases o with
  | none =>
    simp only [Option.map_none, primitives.veto, spec_ok]
    exact ⟨wf_computation U _, fun v hv => by simp at hv, rfl⟩
  | some o =>
    rw [Option.map_some] at ho
    cases o with
    | Less => exact range_ordered_spec ha hb ho.symm (by simp [orderingOf]) U
    | Equal => exact range_ordered_spec ha hb ho.symm (by simp [orderingOf]) U
    | Greater =>
      refine range_ordered_spec hb ha (o := .lt) ?_ (by simp) U
      rw [compareVals_swap, ← ho]
      rfl

/-- The range of two ends, or the first veto. -/
theorem given_range_spec {U : Universe} {p : Program} {frames : List Frame} {a b : Outcome}
    {x : EndType} (ha : WfOutcome U a ∧ ItemOutcome p frames (endBase x) a)
    (hb : WfOutcome U b ∧ ItemOutcome p frames (endBase x) b) :
    measures.given_range a b ⦃ r => WfOutcome U r ∧ ItemOutcome p frames (.Range x) r ∧
      out r = rangeOut (out a) (out b) ⦄ := by
  unfold measures.given_range measures.range_to
  cases a with
  | Veto r =>
    simp only [spec_ok]
    exact ⟨ha.1, fun v hv => by simp at hv, by simp [out, rangeOut]⟩
  | Value v =>
    obtain ⟨i, rfl, hi⟩ := ha.2 v rfl
    cases b with
    | Veto r =>
      simp only [spec_ok]
      exact ⟨hb.1, fun v hv => by simp at hv, by simp [out, rangeOut]⟩
    | Value w =>
      obtain ⟨j, rfl, hj⟩ := hb.2 w rfl
      exact range_items_spec hi hj U

/-- 7.8: a request value that is no list. -/
theorem given_outcome_spec (U : Universe) {p : Program} {frames : List Frame} {s : measures.Scales}
    {r : measures.Reader} {i : GivenItem} {T : Base}
    (h : ReadsAs p frames s r (itemUnits i) T) (hi : ItemShape p i T) :
    measures.given_outcome s r i ⦃ o => WfOutcome U o ∧ ItemOutcome p frames T o ∧
      out o = givenItem (readerOf p s r) i ⦄ := by
  unfold measures.given_outcome
  cases hi with
  | boolean hk => exact measures_item_spec (fun n => .boolean hk) U
  | number hk hx =>
    simp only [rational_clone_eq, Std.bind_ok]
    exact measures_item_spec (fun n => .number hk hx) U
  | ratio hk hx =>
    simp only [rational_clone_eq, Std.bind_ok]
    exact measures_item_spec (fun n => .ratio hk hx) U
  | text hk =>
    simp only [text_clone, Std.bind_ok]
    exact measures_item_spec (fun n => .text hk) U
  | date hk hd =>
    simp only
    step with placed_date_spec _ _ hd h.offset as ⟨d, hde, hdv⟩
    refine spec_mono (measures_item_spec (p := p) (frames := frames) (fun n => .date hk hdv) U) fun o ho => ?_
    exact ⟨ho.1, ho.2.1, by rw [ho.2.2, hde]; rfl⟩
  | time hk ht =>
    simp only
    step with placed_time_spec _ _ ht h.offset as ⟨t, hte, htv⟩
    refine spec_mono (measures_item_spec (p := p) (frames := frames) (fun n => .time hk htv) U) fun o ho => ?_
    exact ⟨ho.1, ho.2.1, by rw [ho.2.2, hte]; rfl⟩
  | @magnitude q u m hx hu =>
    refine spec_mono (in_unit_spec U h.scales r.sized hx (h.read u (by simp [itemUnits])))
      fun o ho => ⟨ho.1, ho.2.1.item (h.family m rfl) (h.owner m rfl), ?_⟩
    rw [ho.2.2, givenItem, readerOf, h.scales.ofFamily]
  | @range a b x ha hb =>
    simp only
    have hl : ReadsAs p frames s r (endUnits a) (.Range x) :=
      ⟨h.scales, h.offset, h.family, h.owner, fun u hu => h.read u (by simp [itemUnits, hu])⟩
    have hr : ReadsAs p frames s r (endUnits b) (.Range x) :=
      ⟨h.scales, h.offset, h.family, h.owner, fun u hu => h.read u (by simp [itemUnits, hu])⟩
    step with given_end_spec U hl ha as ⟨o, ho1, ho2, ho3⟩
    step with given_end_spec U hr hb as ⟨o', ho1', ho2', ho3'⟩
    refine spec_mono (given_range_spec ⟨ho1, ho2⟩ ⟨ho1', ho2'⟩) fun q hq => ?_
    exact ⟨hq.1, hq.2.1, by rw [hq.2.2, ho3, ho3']; rfl⟩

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
def ReadsTo (U : Universe) (p : Program) (frames : List Frame) (T : Base) (outs : List Out) :
    measures.Reading → Prop
  | .Veto r => WfOutcome U (.Veto r) ∧ outs.findSome? vetoOf = some (why r)
  | .Elements es => ∃ is : List Item, es.val = is.map .Ready ∧
      outs = (is.map item).map Out.value ∧ ∀ i ∈ is, ∀ n, ItemIs p frames n i T

theorem add_given_value_spec (U : Universe) {p : Program} {frames : List Frame}
    {s : measures.Scales} {r : measures.Reader} {T : Base} (items : Slice GivenItem)
    {reading : measures.Reading} {i : Usize} {g : GivenItem} (hg : items.val[i.val]? = some g)
    (hr : ReadsAs p frames s r (itemUnits g) T) (hi : ItemShape p g T)
    {outs : List Out} (h : ReadsTo U p frames T outs reading) (hl : outs.length < Usize.max) :
    measures.add_given s r items reading i ⦃ q =>
      ReadsTo U p frames T (outs ++ [givenItem (readerOf p s r) g]) q ⦄ := by
  unfold measures.add_given
  cases reading with
  | Veto r =>
    rw [spec_ok]
    exact ⟨h.1, by rw [List.findSome?_append, h.2]; rfl⟩
  | Elements es =>
    obtain ⟨is, h1, h2, h3⟩ := h
    have hlt : i.val < items.val.length := (List.getElem?_eq_some_iff.mp hg).1
    simp only
    step as ⟨g', hg'⟩
    have : g' = g := by
      rw [List.getElem?_eq_getElem hlt, ← hg'] at hg
      exact Option.some.inj hg
    subst this
    step with given_outcome_spec U hr hi as ⟨o, ho1, ho2, ho3⟩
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
      obtain ⟨m, rfl, hm⟩ := ho2 v rfl
      have hlen : es.val.length < Usize.max := by
        rw [h2] at hl
        rw [h1]
        simpa using hl
      simp only [measures.with_element]
      step as ⟨es', hes'⟩
      refine ⟨is ++ [m], ?_, ?_, ?_⟩
      · rw [hes', h1, List.map_append]
        rfl
      · rw [h2, List.map_append, List.map_append]
        rfl
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact h3 x hx
        · rw [List.mem_singleton.mp hx]
          exact hm

/-- 7.8: a request value of a type, but for rows. -/
theorem given_value_spec (U : Universe) {p : Program} {frames : List Frame} {key : Key}
    {s : measures.Scales} {r : measures.Reader} {g : Given} {T : Ty}
    (h : ReadsAs p frames s r (givenUnits g) T.base) (hg : Shape p g T)
    (hrows : ∀ ns, g ≠ .Rows ns) :
    measures.given s r g ⦃ o => WfOutcome U o ∧ OutcomeIs p frames key o T ∧
      out o = givenOut (readerOf p s r) g ⦄ := by
  unfold measures.given
  cases hg with
  | rows => exact absurd rfl (hrows _)
  | @item i T hl hi =>
    refine spec_mono (given_outcome_spec U h hi) fun o ho => ⟨ho.1, fun v hv => ?_, ho.2.2⟩
    obtain ⟨j, rfl, hj⟩ := ho.2.1 v hv
    exact .item hl (hj _)
  | @list is T hl hrow hinst hlen hi =>
    have hmax : is.val.length ≤ Usize.max := is.property
    have hloop := build_loop_spec (Slice.len (alloc.vec.Vec.deref is))
      (fun a i => measures.add_given s r (alloc.vec.Vec.deref is) a i)
      (fun i a => ReadsTo U p frames T.base
        ((is.val.take i).map (givenItem (readerOf p s r))) a)
      (.Elements (alloc.vec.Vec.new Element)) ⟨[], by simp, by simp, by simp⟩ (by
        intro a i hlt ha
        have hi' : i.val < is.val.length := by simpa using hlt
        have hge : is.val[i.val]? = some is.val[i.val] := List.getElem?_eq_getElem hi'
        have hm := List.getElem_mem hi'
        have hstep := add_given_value_spec U (p := p) (frames := frames) (s := s) (r := r)
          (alloc.vec.Vec.deref is) (i := i) (g := is.val[i.val])
          (by rw [deref_val]; exact hge)
          ⟨h.scales, h.offset, h.family, h.owner,
            fun u hu => h.read u (List.mem_flatMap.mpr ⟨_, hm, hu⟩)⟩ (hi _ hm) ha (by
            rw [List.length_map, List.length_take]
            omega)
        refine spec_mono hstep fun q hq => ?_
        rw [take_next hge, List.map_append]
        exact hq)
      (fun a i => measures.read_list_loop.body s.families s.family s.units s.values r
        (alloc.vec.Vec.deref is) a i) (fun _ _ => rfl)
    simp only [measures.given_list, measures.read_list, measures.read_list_loop]
    step with hloop as ⟨q, hq⟩
    have hq' : ReadsTo U p frames T.base (is.val.map (givenItem (readerOf p s r))) q := by
      simpa using hq
    cases q with
    | Veto r =>
      rw [spec_ok]
      refine ⟨hq'.1, fun v hv => by simp at hv, ?_⟩
      rw [givenOut, listOut_veto hq'.2]
      rfl
    | Elements es =>
      obtain ⟨ms, h1, h2, h3⟩ := hq'
      rw [spec_ok]
      refine ⟨wf_value U _, fun v hv => ?_, ?_⟩
      · cases hv
        refine .list hl ?_ fun e he => ?_
        · have := congrArg List.length h2
          simp only [List.length_map] at this
          rw [h1, List.length_map]
          omega
        · rw [h1] at he
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
          exact .ready (h3 m hm _)
      · rw [givenOut, h2, listOut_values]
        simp only [out, val, h1, List.map_map]
        rfl

/-- 7.2: the units that an end of a request range is in. -/
theorem endShape_units {p : Program} {e : GivenEnd} {x : EndType} (h : EndShape p e x)
    {m : MeasureType} (hm : baseMeasure (.Range x) = some m) :
    ∀ u ∈ endUnits e, UnitOfType p m u := by
  intro u hu
  cases h with
  | magnitude hx hu' =>
    obtain rfl := Option.some.inj hm
    rw [List.mem_singleton.mp hu]
    exact hu'
  | _ => simp [endUnits] at hu

theorem itemShape_units {p : Program} {i : GivenItem} {T : Base} (h : ItemShape p i T)
    {m : MeasureType} (hm : baseMeasure T = some m) : ∀ u ∈ itemUnits i, UnitOfType p m u := by
  intro u hu
  cases h with
  | magnitude hx hu' =>
    obtain rfl := Option.some.inj hm
    rw [List.mem_singleton.mp hu]
    exact hu'
  | range ha hb =>
    rcases List.mem_append.mp hu with hu | hu
    · exact endShape_units ha hm u hu
    · exact endShape_units hb hm u hu
  | _ => simp [itemUnits] at hu

/-- 7.2: the units that a request value of a measure type is in. -/
theorem shape_units {p : Program} {g : Given} {T : Ty} {m : MeasureType} (h : Shape p g T)
    (hm : measureOf T = some m) : ∀ u ∈ givenUnits g, UnitOfType p m u := by
  intro u hu
  cases h with
  | item hl hi => exact itemShape_units hi hm u hu
  | list hl hrow hinst hlen hi =>
    obtain ⟨i, hmi, hiu⟩ := List.mem_flatMap.mp hu
    exact itemShape_units (hi i hmi) hm u hiu
  | rows => simp [givenUnits] at hu

/-- 7.2: a request value of the shape of a type of no measures is in no units. -/
theorem shape_unitless {p : Program} {g : Given} {T : Ty} (h : Shape p g T)
    (hm : measureOf T = none) : givenUnits g = [] := by
  have hend : ∀ e x, EndShape p e x → baseMeasure (.Range x) = none → endUnits e = [] := by
    intro e x he hx
    cases he with
    | magnitude => simp [baseMeasure] at hx
    | _ => rfl
  have hitem : ∀ i, ItemShape p i T.base → itemUnits i = [] := by
    intro i hi
    rw [← baseMeasure_base] at hm
    generalize T.base = b at hm hi
    cases hi with
    | magnitude => simp [baseMeasure] at hm
    | range ha hb => rw [itemUnits, hend _ _ ha hm, hend _ _ hb hm]; rfl
    | _ => rfl
  cases h with
  | item hl hi => exact hitem _ hi
  | list hl hrow hinst hlen hi =>
    rw [givenUnits_list, List.flatMap_eq_nil_iff]
    exact fun i hmi => hitem i (hi i hmi)
  | rows => rfl

/-- A request value of the shape of a measure type is of no rows. -/
theorem shape_measure {p : Program} {g : Given} {T : Ty} {m : MeasureType} (h : Shape p g T)
    (hm : measureOf T = some m) : ∀ ns, g ≠ .Rows ns := by
  rintro ns rfl
  cases h with
  | rows hr =>
    unfold rowDefinition at hr
    split at hr
    · next hb => simp [measureOf, hb] at hm
    · next hb => simp [measureOf, hb] at hm
    · exact hr rfl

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

/-- 6.3: a fresh measure is a span, or of a row of the operator table. -/
theorem MadeTyped.cases {p : Program} {op : Operator} {es : List Usize} {owner : Option Usize}
    {m : MeasureType} (h : MadeTyped p op es owner m) : FreshTyped p op es owner m ∨
      ((op = .SpanDuration ∨ op = .SpanCalendar) ∧
        (∃ e, es = [e] ∧ HasRange p e fun x => x = .Date) ∧ OriginOf p owner m.owned) := by
  unfold MadeTyped at h
  split at h
  · exact .inr ⟨.inl rfl, h.1, h.2.2⟩
  · exact .inr ⟨.inr rfl, h.1, h.2.2⟩
  · exact .inl h

/-- 6.3, 8.2: the row of a primitive whose result is a measure, or a span. -/
theorem SizedTyped.row {p : Program} {op : Operator} {es : List Usize} {sizing : Sizing} {T : Ty}
    (h : SizedTyped p op es sizing T) :
    (∃ ks, List.Forall₂ (HasBase p) es ks ∧ Row op ks .Number) ∨
      ((op = .SpanDuration ∨ op = .SpanCalendar) ∧
        ∃ e, es = [e] ∧ HasRange p e fun x => x = .Date) := by
  obtain ⟨m, hT, h⟩ := h
  cases sizing with
  | Fresh family owner =>
    rcases MadeTyped.cases h.2 with (⟨-, -, hof, he⟩ | ⟨-, hs, -⟩) | ⟨hop, he, -⟩
    · exact .inl (OfFamily.row hof fun e hm => HasMeasure.imp (he e hm) fun _ _ => trivial)
    · exact .inl (ScalesToNumber.row hs)
    · exact .inr ⟨hop, he⟩
  | Keep j =>
    left
    obtain ⟨-, ⟨e, hej, hem⟩, ⟨hof, he⟩ | ⟨a, b, rfl, h⟩⟩ := h
    · exact OfFamily.row hof fun e hm => HasMeasure.imp (he e hm) fun _ _ => trivial
    · have hem' : HasBase p e .Number := .inr ⟨rfl, HasMeasure.imp hem fun _ _ => trivial⟩
      rcases h with ⟨hj, hsc, hb⟩ | ⟨hj, rfl, ha⟩
      · rw [hj] at hej
        cases hej
        obtain ⟨k, hk, hbk⟩ := NumericTerm.base hb
        refine ⟨[.Number, k], .cons hem' (.cons hbk .nil), ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsc
        rcases hsc with rfl | rfl
        · exact .product hk
        · exact .quotient (.inl rfl) hk
      · rw [hj] at hej
        cases hej
        obtain ⟨k, hk, hak⟩ := NumericTerm.base ha
        refine ⟨[k, .Number], .cons hak (.cons hem' .nil), ?_⟩
        rcases hk with rfl | rfl
        · exact .product (.inl rfl)
        · exact .productRight

theorem ItemIs.end_date {p : Program} {frames : List Frame} {n : Nat} {e : End}
    (h : ItemIs p frames n (endItem e) .Date) : ∃ d, e = .Date d ∧ Calendar.ValidDate d := by
  cases e with
  | Date d =>
    cases h with
    | date _ hd => exact ⟨d, rfl, hd⟩
  | Measure m => cases h
  | Number q => cases h with | number hk => simp [baseKind] at hk
  | Ratio q => cases h with | ratio hk => simp [baseKind] at hk
  | Time t => cases h with | time hk => simp [baseKind] at hk

/-- A value of a range type of dates is a range of two valid dates, in order. -/
theorem ValueIs.dates_of {p : Program} {frames : List Frame} {key : Key} {v : Value} {T : Ty}
    (h : ValueIs p frames key v T) (ht : IsRange T .Date) :
    ∃ a b, v = .Item (.Range ⟨.Date a, .Date b⟩) ∧ Calendar.ValidDate a ∧ Calendar.ValidDate b ∧
      Calendar.instant a ≤ Calendar.instant b := by
  obtain ⟨hl, hb⟩ := ht
  cases h with
  | list hn => exact absurd hl hn
  | item _ hi =>
    rw [hb] at hi
    cases hi with
    | @range x _ h1 h2 ho =>
      obtain ⟨lower, upper⟩ := x
      obtain ⟨a, rfl, ha⟩ := ItemIs.end_date h1
      obtain ⟨b, rfl, hb⟩ := ItemIs.end_date h2
      refine ⟨a, b, rfl, ha, hb, ?_⟩
      obtain ⟨o, ho, hne⟩ := ho
      simp only [endVal, compareVals, Option.some.injEq] at ho
      by_contra hlt
      exact hne (ho.symm.trans (compare_gt_iff_gt.mpr (not_le.mp hlt)))
    | _ hk => simp [baseKind] at hk

/-- 7.11: the number that a primitive whose result is a measure gives. -/
theorem sized_base_spec (U : Universe) {p : Program} {frames : List Frame} {key : Key}
    {op : Operator} {es : List Usize} {sizing : Sizing} {T : Ty}
    (ht : SizedTyped p op es sizing T) (vs : Slice Value)
    (hv : List.Forall₂ (fun e v => ∃ node, p.terms.val[e.val]? = some node ∧
      ValueIs p frames key v node.ty) es vs.val) :
    measures.apply_bases op vs ⦃ o => WfOutcome U o ∧ OfKind o .Number ∧
      out o = Rules.applyBases op (vs.val.map val) ⦄ := by
  rcases SizedTyped.row ht with ⟨ks, hks, hrow⟩ | ⟨hop, e, rfl, n, x, hn, hx, rfl⟩
  · exact apply_bases_spec U op vs (bases_of_kinds hks hv) hrow
  · sorry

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
  have hbases := sized_base_spec U ht vs hv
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
