import LemmaVerified.Parameters
import LemmaVerified.Reads
import LemmaVerified.Scales
import LemmaVerified.Stricts

/-! The rule of the place of a request value (`CORE.md` 7.8). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables walks choices evaluation Rules

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}
  {d x : Usize} {definition : Definition} {parameter : Parameter}

theorem measureOf_base {T : Ty} {m : MeasureType} (h : measureOf T = some m) :
    T.base = .Measure m := by
  unfold measureOf at h
  split at h
  · next hb => rw [hb, Option.some.inj h]
  · simp at h

/-- A request value, that is no list, of the shape of a type of no measures. -/
theorem itemShape_plain {p : Program} {g : GivenItem} {T : Base} (h : ItemShape p g T)
    (hm : ∀ m, T ≠ .Measure m) : Plain g := by
  cases h with
  | magnitude => exact absurd rfl (hm _)
  | _ => exact fun _ _ => by simp

/-- A request value of a shape is a value of the type. -/
theorem itemShape_is {p : Program} {frames : List Frame} {inst : Nat} {g : GivenItem} {T : Base}
    (h : ItemShape p g T) (hm : ∀ m, T ≠ .Measure m) : ItemIs p frames inst (itemOf g) T := by
  cases h with
  | boolean hk => exact .boolean hk
  | number hk hr => exact .number hk hr
  | ratio hk hr => exact .ratio hk hr
  | magnitude => exact absurd rfl (hm _)

/-- What the rules say of a place of a request value that reads nothing. -/
theorem AtParameter.given
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) {v : Option Given} (hv : Rules.provided request frame x = v)
    (hm : v ≠ none → measureOf parameter.declared = none) {a : Reading} (ha : match v with
      | some (.Rows _) => False
      | some g => a = constant (givenOut 0#usize none (fun _ => 0) g)
      | none =>
        if parameter.declared.list = none then
          a = ⟨.veto (.missing {⟨place.frame, parameter.term⟩}), {⟨place.frame, parameter.term⟩},
            {⟨place.frame, parameter.term⟩}⟩
        else a = settledValue (.list [])) (α : Analyses) :
    Rule plan.program request t.frames.val α place a [] node.term := by
  rw [ht]
  refine ⟨frame, definition, parameter, h.at_.frameAt, h.definitionAt, h.declared, ?_⟩
  rw [hv]
  cases v with
  | none => exact ⟨rfl, ha⟩
  | some g =>
    rw [hm (by simp)]
    cases g with
    | Item i => exact ⟨ha, rfl⟩
    | List is => exact ⟨ha, rfl⟩
    | Rows rows => exact ha.elim

/-- What the rules say of a place of a request value of measures. -/
theorem AtParameter.givenMeasure
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) {g : Given} (hv : Rules.provided request frame x = some g)
    (hr : ∀ ns, g ≠ .Rows ns) {m : MeasureType} (hm : measureOf parameter.declared = some m)
    {α : Analyses} {a : Reading} {reads : List (Place × Bool)}
    (hg : GivenMeasure plan.program t.frames.val α place m.family parameter.owner g a reads) :
    Rule plan.program request t.frames.val α place a reads node.term := by
  rw [ht]
  refine ⟨frame, definition, parameter, h.at_.frameAt, h.definitionAt, h.declared, ?_⟩
  rw [hv, hm]
  cases g with
  | Item i => exact hg
  | List is => exact hg
  | Rows ns => exact absurd rfl (hr ns)

/-- The owner of a request value is the path of the origin of the type. -/
theorem AtParameter.origin
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    {m : MeasureType} (hm : measureOf parameter.declared = some m) :
    OriginOf plan.program parameter.owner m.owned ∧
      ∀ e, parameter.owner = some e → HasScope plan.program e definition.scope := by
  obtain ⟨-, -, ho, -⟩ := h.typed
  obtain ⟨h1, h2⟩ := ho m hm
  cases hw : m.owned with
  | By path =>
    obtain ⟨e, he, hs, hp⟩ := h1 path hw
    refine ⟨?_, fun e' he' => ?_⟩
    · rw [he]
      exact ⟨path, rfl, hp⟩
    · rw [he] at he'
      exact Option.some.inj he' ▸ hs
  | None =>
    rw [h2 (by simp [IsBy, hw])]
    exact ⟨.inl rfl, fun _ he => by simp at he⟩
  | Several =>
    rw [h2 (by simp [IsBy, hw])]
    exact ⟨.inr rfl, fun _ he => by simp at he⟩

theorem AtParameter.formed
    (h : AtParameter plan request owners pending t place frame node d x definition parameter) :
    WellFormedType plan.program definition.scope parameter.declared := h.typed.1

/-- 6.2: the owner and the units of a request value are below it. -/
theorem AtParameter.givenRanked
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) :
    (∀ o, parameter.owner = some o → IsBelow plan.program o (levelOf node)) ∧
      ∀ m, measureOf parameter.declared = some m →
        ∀ u ∈ m.units.val, UnitRanked plan.program m.family u node.rank := by
  have hrk := h.at_.ranked.2
  simp only [ht] at hrk
  obtain ⟨s, q, h1, h2, h3⟩ := hrk
  rw [h.at_.scopeIs] at h1
  obtain rfl := Option.some.inj h1
  simp only [scopeParameter, h.defined, Option.bind_eq_bind, Option.bind_some, h.declared] at h2
  obtain rfl := Option.some.inj h2
  exact h3

/-- The state of a place of a request value is of no frames. -/
theorem given_state (ht : node.term = .Given x)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    hasFrames state = false ∧ (state = .Start ∨ ∃ w, state = .Headed w) := by
  cases state with
  | Start => exact ⟨rfl, .inl rfl⟩
  | Headed w => exact ⟨rfl, .inr ⟨w, rfl⟩⟩
  | Walk w =>
    obtain ⟨mode, terms, hw, -⟩ := hst
    simp [ht, walkOf] at hw
  | Choice c =>
    obtain ⟨d, bs, hc, -⟩ := hst
    simp [ht] at hc
  | Refining r =>
    obtain ⟨x, hx, -⟩ := hst
    simp [ht] at hx
  | Elements s =>
    obtain ⟨each, ts, ks, he, -⟩ := hst
    simp [ht] at he

/-- 7.8: a parameter without a request value is missing, or is the empty list. -/
theorem absent_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) (hv : Rules.provided request frame x = none) :
    (do let a ← evaluation.absent parameter place.frame
        evaluation.alone a) ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.absent
  cases hl : parameter.declared.list with
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false]
    have hu := unprovided_spec (placesOf plan.program t.frames.val) ⟨place.frame, parameter.term⟩
      (mem_placesOf h.parameterValid)
    step with hu as ⟨a, ha, haw, w, hao⟩
    refine alone_spec haw (by rw [hao]; exact OutcomeIs.veto) (h.given ht hv (by simp) ?_)
    simp only [hl, ite_true]
    exact ha
  | some n =>
    simp only [core.option.Option.is_some, Option.isSome_some, ite_true]
    refine literal_spec _ (ValueIs.subtype (.list ?_ ?_ ?_) h.fits) (h.given ht hv (by simp) ?_)
    · simp [hl]
    · simp
    · simp
    · simp [hl, val]

/-- 7.8: the value that the request gives, of no measures. -/
theorem read_value_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) {g : Given} (hv : Rules.provided request frame x = some g)
    (hs : Shape plan.program g parameter.declared) (hm : measureOf parameter.declared = none) :
    evaluation.read_value g ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.read_value
  have hb : ∀ m, parameter.declared.base ≠ .Measure m := by
    intro m hb
    simp [measureOf, hb] at hm
  cases hs with
  | @item i _ hl hi =>
    have hg := given_item_spec i (itemShape_plain hi hb)
    simp only
    step with hg as ⟨v, hve, hvi⟩
    refine literal_spec _ (ValueIs.subtype (.item hl ?_) h.fits)
      (h.given ht hv (fun _ => hm) ?_)
    · rw [hve]
      exact itemShape_is hi hb
    · simp [val, givenOut, hvi, constant, settledValue]
  | @list is _ hl hk hn hi =>
    have hg := given_elements_spec (alloc.vec.Vec.deref is)
      (by rw [deref_val]; exact fun g hg => itemShape_plain (hi g hg) hb)
    simp only
    step with hg as ⟨v, hve, hvi⟩
    rw [deref_val] at hve hvi
    refine literal_spec _ (ValueIs.subtype (.list hl ?_ ?_) h.fits)
      (h.given ht hv (fun _ => hm) ?_)
    · rw [hve, List.length_map]
      exact hn
    · intro e he
      rw [hve] at he
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
      exact .ready (itemShape_is (hi g hg) hb)
    · simp [val, givenOut, hvi, constant, settledValue]
  | @rows ns _ hr hn =>
    simp only [spec_ok]
    obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.mp hr
    obtain ⟨m, hm⟩ : ∃ m, frame.part = some m := by
      cases hp : frame.part with
      | none => simp [Rules.provided, hp] at hv
      | some m => exact ⟨m, rfl⟩
    exact ⟨x, d, frame, definition, parameter, m, d', ns, ht, h.at_.frameAt, h.atScope, h.defined,
      h.declared, h.ownGiven ht, hd', hm, hv, hn⟩

theorem analysis_constant (o : Out) : Rules.analysis o ∅ ∅ = constant o := by
  cases o <;> rfl

/-- A request value of the shape of a measure type is of no rows. -/
theorem shape_measure {p : Program} {g : Given} {T : Ty} {m : MeasureType} (h : Shape p g T)
    (hm : measureOf T = some m) : ∀ ns, g ≠ .Rows ns := by
  rintro ns rfl
  have hb := measureOf_base hm
  cases h with
  | rows hr => cases hl : T.list <;> simp [rowDefinition, hb, hl] at hr

/-- The family of a measure type. -/
theorem measure_family {p : Program} {s : Usize} {T : Ty} (h : WellFormedType p s T)
    {m : MeasureType} (hm : T.base = .Measure m) :
    ∃ f, p.families.val[m.family.val]? = some f := by
  simp only [WellFormedType, hm] at h
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ h.1
  obtain ⟨unit, hunit⟩ := Option.ne_none_iff_exists'.mp (h.2.1 u hu)
  obtain ⟨f, hf, -⟩ := family_of_unit hunit
  exact ⟨f, hf⟩

theorem family_index {p : Program} {family : Usize} {f : Family}
    (hf : p.families.val[family.val]? = some f) :
    alloc.vec.Vec.index_usize p.families family ⦃ r => r = f ⦄ := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hf
  step as ⟨r, hr⟩
  rw [hr, he]

/-- 7.8: a request value of measures in literal units. -/
theorem read_measures_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) {g : Given} (hv : Rules.provided request frame x = some g)
    (hs : Shape plan.program g parameter.declared) {m : MeasureType}
    (hm : measureOf parameter.declared = some m) (ho : parameter.owner = none) {f : Family}
    (hf : plan.program.families.val[m.family.val]? = some f) :
    evaluation.read_measures f g ⟨m.family, none⟩ ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.read_measures evaluation.scales
  have horigin := (h.origin hm).1
  rw [ho] at horigin
  simp only [OriginOf] at horigin
  have hok : ScalesOk plan.program m.family ⟨f, (Array.to_slice (Std.Array.empty Usize)),
      (Array.to_slice (Std.Array.empty Value))⟩ :=
    ⟨hf, (premises_family h.at_.setting.premises hf).2.2, by simp [Array.to_slice, Std.Array.empty],
      by simp [Array.to_slice, Std.Array.empty]⟩
  have hliteral : ∀ u ∈ givenUnits g, IsLiteralUnit plan.program m.family u := by
    intro u hu
    rcases (shape_units hs hm u hu).2.2 with ⟨path, hp⟩ | hl
    · rw [hp] at horigin
      simp at horigin
    · exact hl
  have hg := given_measures_spec (placesOf plan.program t.frames.val) hok ⟨m.family, none⟩
    (givenScaled_of_shape hs hm (fun u hu => scaleRead_literal (hliteral u hu) _)
      (shape_measure hs hm))
  simp only [lift, Std.bind_ok]
  step with hg as ⟨o, how, hov, hoe⟩
  have hana := analysis_spec _ o (alloc.vec.Vec.new Place) (alloc.vec.Vec.new Place) how
    (by simpa using Bounded.nil _) (by simpa using Bounded.nil _)
  step with hana as ⟨a, ha, haw, hao⟩
  rw [keys_nil, analysis_constant] at ha
  refine alone_spec haw ?_ fun α => ?_
  · rw [hao]
    refine OutcomeIs.subtype (fun v hv => (hov v hv).valueIs hs hm rfl ?_) h.fits
    rcases horigin with hq | hq
    · rw [hq]; rfl
    · rw [hq]; exact fun w hw => by simp at hw
  · refine h.givenMeasure ht hv (shape_measure hs hm) hm ?_
    rw [ho]
    refine ⟨?_, rfl⟩
    rw [ha, hoe]
    simp [Array.to_slice, Std.Array.empty]

/-- What a request value reads of the scales of an owner is of few units. -/
theorem AtParameter.unitCount
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    {g : Given} (hs : Shape plan.program g parameter.declared) {family : Usize} :
    (dynamicUnits plan.program family (givenUnits g)).length ≤ 1048576 := by
  refine (dynamicUnits_length _ _ _).trans ?_
  have hw := (h.at_.setting.size.widths node (List.mem_of_getElem? h.at_.nodeAt)).2.1
  have hle := lengthOf_subtype h.fits
  cases hs with
  | @item i _ hl hi => cases i <;> simp [givenUnits]
  | @list is _ hl hk hn hi =>
    rw [givenUnits_list]
    exact (List.length_filterMap_le _ _).trans (by omega)
  | rows => simp [givenUnits]

/-- 7.8: a request value of measures that the instance of a place sizes. -/
theorem read_sized_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) {g : Given} (hv : Rules.provided request frame x = some g)
    (hs : Shape plan.program g parameter.declared) {m : MeasureType}
    (hm : measureOf parameter.declared = some m) {e : Usize} (ho : parameter.owner = some e)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state)
    {u : Usize} {y : Entry} (hy : t.entries.val[u.val]? = some y)
    (hyp : y.place = ⟨place.frame, e⟩) :
    evaluation.read_sized plan.program plan.layout t m.family u g state ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.read_sized
  have hb := measureOf_base hm
  have hmem := List.mem_of_getElem? hy
  obtain ⟨horigin, -⟩ := h.origin hm
  rw [ho] at horigin
  obtain ⟨path, hpath, hspell⟩ := horigin
  obtain ⟨en, hen, -⟩ := hspell.1
  have hix := index_entry hy
  step with hix as ⟨y', hy'⟩
  subst hy'
  obtain ⟨hnone, hsome⟩ := owner_head hen
    (h.at_.ok.typed y' hmem en (by rw [hyp]; exact hen)) hspell
  have hα : ∀ α, Agree t.entries.val α → α ⟨place.frame, e⟩ = reading y'.analysis :=
    fun α hag => by rw [← hyp]; exact hag y' hmem
  have hio := instance_of_spec y'.analysis
  step with hio as ⟨oi, hoi⟩
  cases hii : instanceOf (reading y'.analysis) with
  | none =>
    rw [hii] at hoi
    subst hoi
    simp only
    refine copied_head_spec h.at_ hy (hnone hii) fun α hag => ?_
    refine h.givenMeasure ht hv (shape_measure hs hm) hm ?_
    simp only [GivenMeasure, ho, hα α hag, hii, hyp]
    trivial
  | some w =>
    rw [hii] at hoi
    subst hoi
    simp only
    obtain ⟨inst, d', hinst, hscope, hd', howned, hown⟩ := hsome w hii
    obtain ⟨fam, hfam⟩ := measure_family h.formed hb
    have hfi := family_index hfam
    step with hfi as ⟨fam', hfam'⟩
    subst hfam'
    have hmu : ∀ u ∈ givenUnits g, u ∈ m.units.val := fun u hu => (shape_units hs hm u hu).1
    have hexists := fun u hu => type_units h.formed hb u (hmu u hu)
    have hgu := given_units_spec hfam g hexists
    step with hgu as ⟨units, hunits⟩
    have hda := definition_at_spec (plan := plan) hinst hscope
    step with hda as ⟨d'', hd''⟩
    subst hd''
    have hdeclared : ∀ u ∈ (alloc.vec.Vec.deref units).val,
        IsDynamicUnit plan.program m.family u ∧ IsDeclared plan.program m.family u d'' := by
      intro u hu
      rw [deref_val, hunits] at hu
      obtain ⟨hu1, hu2⟩ := (dynamicUnits_mem _ _ _ _).mp hu
      exact ⟨hu2, path_declares h.formed hb hpath hd' (hmu u hu1)⟩
    have hst' := scale_terms_spec hfam d'' (alloc.vec.Vec.deref units) hdeclared
    step with hst' as ⟨terms, _hmap, hterms, _hmem⟩
    have hplaces := hterms w
    rw [deref_val, hunits] at hplaces
    have hheaded : HeadedAt plan.program request t.frames.val t.entries.val place
        (scalePlaces plan.program d'' m.family
          (dynamicUnits plan.program m.family (givenUnits g)) w) node.term := by
      rw [ht]
      exact ⟨frame, definition, parameter, g, m, e, w, d'', h.at_.frameAt, h.definitionAt,
        h.declared, hv, hm, ho, fun α hag => by rw [hα α hag, hii], howned, rfl⟩
    obtain ⟨hframes, hstate⟩ := given_state ht hst
    have hwalk : evaluation.headed_walk state ⦃ k => WalkAt .Strict t.entries.val
        (scalePlaces plan.program d'' m.family
          (dynamicUnits plan.program m.family (givenUnits g)) w) k ⦄ := by
      unfold evaluation.headed_walk
      rcases hstate with rfl | ⟨k, rfl⟩
      · exact no_operands_spec _ _ _
      · simp only [spec_ok]
        obtain ⟨ps, hps, hk⟩ := hst
        rw [ht] at hps
        obtain ⟨fr, df, pm, g', m', e', w', d3, e1, e2, e3, e4, e5, e6, e7, e8, rfl⟩ := hps
        rw [h.at_.frameAt] at e1
        obtain rfl := Option.some.inj e1
        rw [h.definitionAt] at e2
        obtain rfl := Option.some.inj e2
        rw [h.declared] at e3
        obtain rfl := Option.some.inj e3
        rw [hv] at e4
        obtain rfl := Option.some.inj e4
        rw [hm] at e5
        obtain rfl := Option.some.inj e5
        rw [ho] at e6
        obtain rfl := Option.some.inj e6
        have e7' := e7 _ h.at_.ok.agree
        rw [hα _ h.at_.ok.agree, hii] at e7'
        obtain rfl := Option.some.inj e7'
        obtain rfl := ownedBy_unique howned e8
        exact hk
    step with hwalk as ⟨k, hk⟩
    have hops := AreOperands.terms w (alloc.vec.Vec.deref terms)
    rw [deref_val, hplaces] at hops
    have hcount : (scalePlaces plan.program d'' m.family
        (dynamicUnits plan.program m.family (givenUnits g)) w).length < Usize.max := by
      rw [scalePlaces_length w (by rw [deref_val, hunits] at hdeclared; exact hdeclared)]
      have := h.unitCount hs (family := m.family)
      scalar_tac
    refine walk_headed_spec h.at_ hy hops hcount (fun pl hpl => ⟨?_, ?_⟩) hheaded hk hframes _
      (f := fun vs => givenOut m.family (some w) (scaleOf plan.program m.family
        (dynamicUnits plan.program m.family (givenUnits g)) vs) g) ?_ ?_
    · exact (scale_valid h.at_.setting h.at_.ok hinst hscope hpl).1
    · refine h.at_.scaleBelow hinst (fun u hu => ?_) hpl
      exact (h.givenRanked ht).2 m hm u (hmu u ((dynamicUnits_mem _ _ _ _).mp hu).1)
    · intro vs hvs
      simp only [evaluation.strict_value, evaluation.scales, Std.bind_ok]
      have hscales := scales_read h.at_.setting h.at_.ok hinst hscope hfam hdeclared
        (values := vs) (by rw [deref_val, hunits]; exact hvs)
      have hg := given_measures_spec (placesOf plan.program t.frames.val) hscales
        ⟨m.family, some w⟩ (g := g) (givenScaled_of_shape hs hm (fun u hu => by
          simp only [deref_val, hunits]
          exact scaleRead_dynamic hu (hexists u hu)) (shape_measure hs hm))
      refine spec_mono hg fun o hoo => ?_
      obtain ⟨o1, o2, o3⟩ := hoo
      refine ⟨o1, OutcomeIs.subtype (fun v hv => (o2 v hv).valueIs hs hm rfl ?_) h.fits, ?_⟩
      · rw [hpath]
        exact hown
      · simpa only [deref_val, hunits] using o3
    · intro α hag a reads har
      refine h.givenMeasure ht hv (shape_measure hs hm) hm ?_
      simp only [GivenMeasure, ho, hα α hag, hii]
      refine ⟨d'', howned, ?_⟩
      rw [har, hyp]
      rfl

/-- 7.8: a request value of measures. -/
theorem read_measure_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) {g : Given} (hv : Rules.provided request frame x = some g)
    (hs : Shape plan.program g parameter.declared) {m : MeasureType}
    (hm : measureOf parameter.declared = some m)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.read_measure plan t parameter m place.frame g state ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.read_measure
  step as ⟨o, ho⟩
  subst ho
  cases hown : parameter.owner with
  | none =>
    simp only [Option.map_none]
    obtain ⟨fam, hfam⟩ := measure_family h.formed (measureOf_base hm)
    have hfi := family_index hfam
    step with hfi as ⟨fam', hfam'⟩
    subst hfam'
    exact read_measures_spec h ht hv hs hm hown hfam
  | some e =>
    simp only [Option.map_some]
    unfold evaluation.read_owned
    obtain ⟨hvalid, -⟩ := h.valid ((h.origin hm).2 e hown)
    have hbelow := (h.at_.below h.at_.frameAt rfl ((h.givenRanked ht).1 e hown)).1
    have hfind := find_spec h.at_.setting h.at_.ok hvalid
    step with hfind as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [spec_ok]
      exact ⟨hvalid, hbelow, ho, hst, rfl⟩
    | some u =>
      obtain ⟨y, hy, hyp⟩ := ho
      exact read_sized_spec h ht hv hs hm hown hst hy hyp

/-- 7.8, 10.3: the place of the request value of a parameter. -/
theorem given_spec (h : At plan request owners pending t place frame node scope) {x : Usize}
    (ht : node.term = .Given x)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.given plan request t place x state ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  obtain ⟨d, definition, parameter, hp⟩ := at_parameter h (.inr ht)
  unfold evaluation.given
  have hd := definition_at_spec (plan := plan) hp.at_.frameAt hp.atScope
  step with hd as ⟨d', hd'⟩
  subst hd'
  have hpo := parameter_of_spec hp
  step with hpo as ⟨q, hq⟩
  subst hq
  obtain ⟨hfl, hfe⟩ := List.getElem?_eq_some_iff.mp h.frameAt
  step as ⟨f, hf⟩
  rw [hfe] at hf
  subst hf
  cases hpart : f.part with
  | none => exact absent_spec hp ht (by simp [Rules.provided, hpart])
  | some n =>
    obtain ⟨part, hpt, hxl, hshape⟩ := hp.part hpart
    obtain ⟨hql, hqe⟩ := List.getElem?_eq_some_iff.mp hpt
    simp only
    step as ⟨q', hq'⟩
    rw [hqe] at hq'
    subst hq'
    step as ⟨o, ho⟩
    have ho' : q'.values.val[x.val]? = some o := by rw [List.getElem?_eq_getElem hxl, ho]
    have hprov : Rules.provided request f x = o := by simp [Rules.provided, hpart, hpt, ho']
    unfold evaluation.read_provided
    cases o with
    | none => exact absent_spec hp ht hprov
    | some g =>
      simp only
      unfold evaluation.read_given
      have hbm := base_measure_spec q.declared
      step with hbm as ⟨om, hom⟩
      cases om with
      | none => exact read_value_spec hp ht hprov (hshape g ho') hom.symm
      | some m => exact read_measure_spec hp ht hprov (hshape g ho') hom.symm hst

end Lemma.Proofs
