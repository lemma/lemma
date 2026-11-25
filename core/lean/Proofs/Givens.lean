import Proofs.Parameters
import Proofs.Reads
import Proofs.Scales
import Proofs.Stricts

/-! The rule of the place of a request value (`CORE.md` 7.8). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table evaluation.walks evaluation.choices evaluation evaluation.steps evaluation.rules evaluation.parameters evaluation.elements evaluation.quantities evaluation.machine Specification

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner} {pending : List Place}
  {t : evaluation.table.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}
  {d x : Usize} {definition : Definition} {parameter : Parameter}

/-- A request value in no units is read without scales. -/
theorem givenOut_unitless {g : Given} (h : givenUnits g = []) {x y : Reader}
    (ho : x.offset = y.offset) : givenOut x g = givenOut y g := by
  have hend : ∀ e, endUnits e = [] → givenEnd x e = givenEnd y e := by
    intro e he
    cases e with
    | Magnitude n u => simp [endUnits] at he
    | Date d => simp only [givenEnd, ho]
    | Time t => simp only [givenEnd, ho]
    | _ => rfl
  have hitem : ∀ i, itemUnits i = [] → givenItem x i = givenItem y i := by
    intro i hi
    cases i with
    | Magnitude n u => simp [itemUnits] at hi
    | Date d => simp only [givenItem, ho]
    | Time t => simp only [givenItem, ho]
    | Range a b =>
      obtain ⟨ha, hb⟩ := List.append_eq_nil_iff.mp hi
      simp only [givenItem, hend a ha, hend b hb]
    | _ => rfl
  cases g with
  | Item i => exact hitem i h
  | List is =>
    simp only [givenOut]
    rw [givenUnits_list, List.flatMap_eq_nil_iff] at h
    rw [List.map_congr_left fun i hi => hitem i (h i hi)]
  | Rows ns => rfl
  | Invalid n => rfl

/-- What the rules say of a place of a request value that reads nothing. -/
theorem AtParameter.given
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) {v : Option Given} (hv : Specification.provided request frame x = v)
    (hm : v ≠ none → (∀ n, v ≠ some (.Invalid n)) → measureOf parameter.declared = none) {a : Out} (ha : match v with
      | some (.Rows _) => False
      | some (.Invalid _) => a = .waits {(⟨place.frame, parameter.term⟩, .Shape)}
      | some g => a = givenOut ⟨0#usize, none, fun _ => 0, offsetOf request.instant⟩ g
      | none =>
        if parameter.declared.list = none then
          a = .waits {(⟨place.frame, parameter.term⟩, .Missing)}
        else a = .value (.list [])) (α : Analyses) :
    Rule plan.program request t.frames.val α place a [] node.term := by
  rw [ht]
  refine ⟨frame, definition, parameter, h.at_.frameAt, h.definitionAt, h.declared, ?_⟩
  rw [hv]
  cases v with
  | none => exact ⟨rfl, ha⟩
  | some g =>
    cases g with
    | Item i => rw [hm (by simp) (by simp)]; exact ⟨ha, rfl⟩
    | List is => rw [hm (by simp) (by simp)]; exact ⟨ha, rfl⟩
    | Rows rows => exact ha.elim
    | Invalid n => exact ⟨rfl, ha⟩

/-- What the rules say of a place of a request value of measures. -/
theorem AtParameter.givenMeasure
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) {g : Given} (hv : Specification.provided request frame x = some g)
    (hr : ∀ ns, g ≠ .Rows ns) (hi : ∀ n, g ≠ .Invalid n) {m : MeasureType}
    (hm : measureOf parameter.declared = some m)
    {α : Analyses} {a : Out} {reads : List Place}
    (hg : GivenMeasure plan.program t.frames.val α place (offsetOf request.instant) m.family
      parameter.owner g a reads) :
    Rule plan.program request t.frames.val α place a reads node.term := by
  rw [ht]
  refine ⟨frame, definition, parameter, h.at_.frameAt, h.definitionAt, h.declared, ?_⟩
  rw [hv, hm]
  cases g with
  | Item i => exact hg
  | List is => exact hg
  | Rows ns => exact absurd rfl (hr ns)
  | Invalid n => exact absurd rfl (hi n)

/-- A value of a shape is not invalid. -/
theorem shape_valid {p : Program} {g : Given} {T : Ty} (h : Shape p g T) : ∀ n, g ≠ .Invalid n := by
  rintro n rfl
  cases h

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
    WellFormedType plan.program definition.scope parameter.declared := h.typed.1.1

/-- 6.2: the owner of a request value, and its units when it has one, are below it. -/
theorem AtParameter.givenRanked
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) :
    (∀ o, parameter.owner = some o → IsBelow (rankingOf plan.program) o
      (levelOf (levelAt plan.program place.term))) ∧
      ∀ m, measureOf parameter.declared = some m → IsBy m.owned →
        ∀ u ∈ m.units.val, UnitRanked plan.program (rankingOf plan.program) m.family u
          (levelAt plan.program place.term).rank := by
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

/-- 7.8: a parameter without a request value waits for its key, or is the empty list. -/
theorem absent_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) (hv : Specification.provided request frame x = none) :
    (do let a ← evaluation.parameters.absent parameter place.frame
        evaluation.steps.alone a) ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.parameters.absent
  cases hl : parameter.declared.list with
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false]
    simp only [evaluation.parameters.key_of, Std.bind_ok]
    have hu := waits_spec (needsOf plan.program t.frames.val) ⟨place.frame, parameter.term⟩ .Missing
      (needsOf_missing h.parameterValid)
    step with hu as ⟨a, ha, haw, ns, hao⟩
    refine alone_spec haw (by rw [hao]; exact OutcomeIs.waits) (h.given ht hv (by simp) ?_)
    simp only [hl, ite_true]
    exact ha
  | some n =>
    simp only [core.option.Option.is_some, Option.isSome_some, ite_true, Std.bind_ok]
    refine literal_spec _ (ValueIs.subtype (.list ?_ ?_ ?_) h.fits) (h.given ht hv (by simp) ?_)
    · simp [hl]
    · simp
    · simp
    · simp [hl, val]

/-- 7.8: a request value that has not the shape of its parameter. -/
theorem invalid_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) {n : Usize}
    (hv : Specification.provided request frame x = some (.Invalid n)) :
    (do let p ← evaluation.parameters.key_of parameter place.frame
        let a ← evaluation.outcomes.waits p .Shape
        evaluation.steps.alone a) ⦃ r => StepOk plan request t place node state r ⦄ := by
  simp only [evaluation.parameters.key_of, Std.bind_ok]
  have hu := waits_spec (needsOf plan.program t.frames.val) ⟨place.frame, parameter.term⟩ .Shape
    (needsOf_shape h.parameterValid)
  step with hu as ⟨a, ha, haw, ns, hao⟩
  refine alone_spec haw (by rw [hao]; exact OutcomeIs.waits) (h.given ht hv ?_ ?_)
  · intro _ hi
    exact absurd rfl (hi n)
  · exact ha

/-- 7.8: a request value that reads no place. -/
theorem read_value_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) {said : evaluation.steps.Said}
    (hv : Specification.provided request frame x = some said.value)
    (hs : Shape plan.program said.value parameter.declared)
    (hoff : Calendar.ValidOffset said.offset.val) (sized : evaluation.measures.Sized)
    (hm : ∀ m, measureOf parameter.declared = some m →
      m.family = sized.family ∧ OwnerIs plan.program t.frames.val m sized.owner)
    (hu : ∀ u ∈ givenUnits said.value, IsLiteralUnit plan.program sized.family u)
    (hrule : (∀ ns, said.value ≠ .Rows ns) → ∀ α,
      Rule plan.program request t.frames.val α place (givenOut ⟨sized.family, sized.owner,
        scaleOf plan.program sized.family [] [], said.offset⟩ said.value) [] node.term) :
    evaluation.parameters.read_value said (alloc.vec.Vec.deref plan.program.families) sized
      ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.parameters.read_value
  have hread : (∀ ns, said.value ≠ .Rows ns) →
      (do
        let u ← evaluation.steps.no_units (alloc.vec.Vec.deref plan.program.families) sized.family
        let s ← lift (Array.to_slice (Std.Array.empty Value))
        let o ← evaluation.steps.read_said said u s sized
        evaluation.steps.alone o) ⦃ r => StepOk plan request t place node state r ⦄ := by
    intro hrows
    simp only [evaluation.steps.no_units, evaluation.steps.read_said, evaluation.steps.scales, lift, Std.bind_ok]
    have hok := no_scales h.at_.setting sized.family
      (units := Array.to_slice (Std.Array.empty Usize))
      (values := Array.to_slice (Std.Array.empty Value)) (empty_slice _) (empty_slice _)
    have hg := given_value_spec (needsOf plan.program t.frames.val)
      (key := keyAt plan.program t.frames.val place) (r := ⟨sized, said.offset⟩)
      (frames := t.frames.val) ⟨hok, hoff,
        fun m hb => (hm m (by rw [← baseMeasure_base]; exact hb)).1,
        fun m hb => (hm m (by rw [← baseMeasure_base]; exact hb)).2,
        fun u hmu => scaleRead_literal (hu u hmu) _⟩ hs hrows
    step with hg as ⟨o, how, hot, hoe⟩
    refine alone_spec how (OutcomeIs.subtype hot h.fits) fun α => ?_
    rw [hoe]
    exact hrule hrows α
  cases hg : said.value with
  | Item i => exact hread (by simp [hg])
  | List is => exact hread (by simp [hg])
  | Invalid n => exact absurd hg (shape_valid hs n)
  | Rows ns =>
    simp only [spec_ok]
    rw [hg] at hs hv
    cases hs with
    | rows hr hn =>
      obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.mp hr
      obtain ⟨m, hm⟩ : ∃ m, frame.part = some m := by
        cases hp : frame.part with
        | none => simp [Specification.provided, hp] at hv
        | some m => exact ⟨m, rfl⟩
      exact ⟨x, d, frame, definition, parameter, m, d', ns, ht, h.at_.frameAt, h.atScope,
        h.defined, h.declared, h.ownGiven ht, hd', hm, hv, hn⟩

/-- The family of a measure type. -/
theorem measure_family {p : Program} {s : Usize} {T : Ty} (h : WellFormedType p s T)
    {m : MeasureType} (hm : measureOf T = some m) :
    ∃ f, p.families.val[m.family.val]? = some f := by
  obtain ⟨hne, hunits, -⟩ := formed_measure h hm
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨unit, hunit⟩ := Option.ne_none_iff_exists'.mp (hunits u hu)
  obtain ⟨f, hf, -⟩ := family_of_unit hunit
  exact ⟨f, hf⟩

theorem family_index {p : Program} {family : Usize} {f : Family}
    (hf : p.families.val[family.val]? = some f) :
    alloc.vec.Vec.index_usize p.families family ⦃ r => r = f ⦄ := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hf
  step as ⟨r, hr⟩
  rw [hr, he]

/-- 7.8: a request value of no measures. -/
theorem read_plain_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) {said : evaluation.steps.Said}
    (hv : Specification.provided request frame x = some said.value)
    (hs : Shape plan.program said.value parameter.declared)
    (hoff : Calendar.ValidOffset said.offset.val) (hof : said.offset = offsetOf request.instant)
    (hm : measureOf parameter.declared = none) :
    evaluation.parameters.read_value said (alloc.vec.Vec.deref plan.program.families) ⟨0#usize, none⟩
      ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hunits := shape_unitless hs hm
  refine read_value_spec h ht hv hs hoff _ (by simp [hm]) (by simp [hunits]) fun hrows α => ?_
  refine h.given ht hv (fun _ _ => hm) ?_ α
  obtain ⟨g, offset⟩ := said
  cases g with
  | Rows ns => exact absurd rfl (hrows ns)
  | Invalid n => exact absurd rfl (shape_valid hs n)
  | Item i => exact givenOut_unitless hunits hof
  | List is => exact givenOut_unitless hunits hof

/-- 7.8: a request value of measures in literal units. -/
theorem read_measures_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) {said : evaluation.steps.Said}
    (hv : Specification.provided request frame x = some said.value)
    (hs : Shape plan.program said.value parameter.declared)
    (hoff : Calendar.ValidOffset said.offset.val) (hof : said.offset = offsetOf request.instant)
    {m : MeasureType} (hm : measureOf parameter.declared = some m)
    (ho : parameter.owner = none) :
    evaluation.parameters.read_value said (alloc.vec.Vec.deref plan.program.families) ⟨m.family, none⟩
      ⦃ r => StepOk plan request t place node state r ⦄ := by
  have horigin := (h.origin hm).1
  rw [ho] at horigin
  simp only [OriginOf] at horigin
  refine read_value_spec h ht hv hs hoff _ (fun m' hm' => ?_) (fun u hu => ?_) fun hrows α => ?_
  · rw [hm] at hm'
    obtain rfl := Option.some.inj hm'
    exact ⟨rfl, .unowned horigin⟩
  · rcases (shape_units hs hm u hu).2.2 with ⟨path, hp⟩ | hl
    · rw [hp] at horigin
      simp at horigin
    · exact hl
  · refine h.givenMeasure ht hv hrows (shape_valid hs) hm ?_
    rw [ho, hof]
    exact ⟨rfl, rfl⟩

/-- What a request value reads of the scales of an owner is of few units. -/
theorem AtParameter.unitCount
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    {g : Given} (hs : Shape plan.program g parameter.declared) {family : Usize} :
    (dynamicUnits plan.program family (givenUnits g)).length ≤ 2097152 ∧
      ∀ is, g = .List is → 2 * is.val.length < Usize.max := by
  have hw := (h.at_.setting.size.widths node (List.mem_of_getElem? h.at_.nodeAt)).2.1
  have hle := lengthOf_subtype h.fits
  have hlen := dynamicUnits_length plan.program family (givenUnits g)
  cases hs with
  | @item i _ hl hi =>
    have hi := itemUnits_length i
    simp only [givenUnits] at hlen ⊢
    exact ⟨by omega, by simp⟩
  | @list is _ hl hrow hinst hn hi =>
    have hi := flatMap_itemUnits_length is.val
    rw [givenUnits_list] at hlen ⊢
    refine ⟨by omega, fun is' he => ?_⟩
    cases he
    have : 2097152 < Usize.max := by scalar_tac
    omega
  | rows => exact ⟨by simp [givenUnits, dynamicUnits], by simp⟩

/-- 7.8: a request value of measures that the instance of a place sizes. -/
theorem read_sized_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) {said : evaluation.steps.Said}
    (hv : Specification.provided request frame x = some said.value)
    (hs : Shape plan.program said.value parameter.declared)
    (hoff : Calendar.ValidOffset said.offset.val) (hof : said.offset = offsetOf request.instant)
    {m : MeasureType} (hm : measureOf parameter.declared = some m) {e : Usize} (ho : parameter.owner = some e)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state)
    {u : Usize} {y : Entry} (hy : t.entries.val[u.val]? = some y)
    (hyp : y.place = ⟨place.frame, e⟩) :
    evaluation.parameters.read_sized plan.program plan.layout t m.family u said state ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.parameters.read_sized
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
  have hα : ∀ α, Agree t.entries.val α → α ⟨place.frame, e⟩ = out y'.outcome :=
    fun α hag => by rw [← hyp]; exact hag y' hmem
  have hio := instance_of_spec y'.outcome
  step with hio as ⟨oi, hoi⟩
  cases hii : instanceOf (out y'.outcome) with
  | none =>
    rw [hii] at hoi
    subst hoi
    simp only
    refine copied_head_spec h.at_ hy (hnone hii) fun α hag => ?_
    refine h.givenMeasure ht hv (shape_measure hs hm) (shape_valid hs) hm ?_
    simp only [GivenMeasure, ho, hα α hag, hii, hyp]
    trivial
  | some w =>
    rw [hii] at hoi
    subst hoi
    simp only
    obtain ⟨inst, d', hinst, hscope, hd', howned, hown⟩ := hsome w hii
    obtain ⟨fam, hfam⟩ := measure_family h.formed hm
    have hfi := family_index hfam
    step with hfi as ⟨fam', hfam'⟩
    subst hfam'
    have hmu : ∀ u ∈ givenUnits said.value, u ∈ m.units.val := fun u hu => (shape_units hs hm u hu).1
    have hexists := fun u hu => type_units h.formed hm u (hmu u hu)
    have hgu := given_units_spec hfam said.value (h.unitCount hs (family := m.family)).2 hexists
    step with hgu as ⟨units, hunits⟩
    have hda := definition_at_spec (plan := plan) hinst hscope
    step with hda as ⟨d'', hd''⟩
    subst hd''
    have hdeclared : ∀ u ∈ (alloc.vec.Vec.deref units).val,
        IsDynamicUnit plan.program m.family u ∧ IsDeclared plan.program m.family u d'' := by
      intro u hu
      rw [deref_val, hunits] at hu
      obtain ⟨hu1, hu2⟩ := (dynamicUnits_mem _ _ _ _).mp hu
      exact ⟨hu2, path_declares h.formed hm hpath hd' (hmu u hu1)⟩
    have hst' := scale_terms_spec hfam d'' (alloc.vec.Vec.deref units) hdeclared
    step with hst' as ⟨terms, _hmap, hterms, _hmem⟩
    have hplaces := hterms w
    rw [deref_val, hunits] at hplaces
    have hheaded : HeadedAt plan.program request t.frames.val t.entries.val place
        (scalePlaces plan.program d'' m.family
          (dynamicUnits plan.program m.family (givenUnits said.value)) w) node.term := by
      rw [ht]
      exact ⟨frame, definition, parameter, said.value, m, e, w, d'', h.at_.frameAt, h.definitionAt,
        h.declared, hv, hm, ho, fun α hag => by rw [hα α hag, hii], howned, rfl⟩
    obtain ⟨hframes, hstate⟩ := given_state ht hst
    have hwalk : evaluation.steps.headed_walk state ⦃ k => WalkAt .Strict t.entries.val
        (scalePlaces plan.program d'' m.family
          (dynamicUnits plan.program m.family (givenUnits said.value)) w) k ⦄ := by
      unfold evaluation.steps.headed_walk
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
        (dynamicUnits plan.program m.family (givenUnits said.value)) w).length < Usize.max := by
      rw [scalePlaces_length w (by rw [deref_val, hunits] at hdeclared; exact hdeclared)]
      have := (h.unitCount hs (family := m.family)).1
      scalar_tac
    refine walk_headed_spec h.at_ hy hops hcount (fun pl hpl => ⟨?_, ?_⟩) hheaded hk hframes _
      (f := fun vs => givenOut ⟨m.family, some w, scaleOf plan.program m.family
        (dynamicUnits plan.program m.family (givenUnits said.value)) vs, said.offset⟩ said.value)
      ?_ ?_
    · exact (scale_valid h.at_.setting h.at_.ok hinst hscope hpl).1
    · refine h.at_.scaleBelow hinst (fun u hu => ?_) hpl
      exact (h.givenRanked ht).2 m hm ⟨path, hpath⟩ u (hmu u ((dynamicUnits_mem _ _ _ _).mp hu).1)
    · intro vs hvs
      simp only [evaluation.steps.strict_value, evaluation.steps.read_said, evaluation.steps.scales, Std.bind_ok]
      have hscales := scales_read h.at_.setting h.at_.ok hinst hscope hdeclared
        (values := vs) (by rw [deref_val, hunits]; exact hvs)
      have hg := given_value_spec (needsOf plan.program t.frames.val)
        (key := keyAt plan.program t.frames.val place) (r := ⟨⟨m.family, some w⟩, said.offset⟩)
        (frames := t.frames.val) ⟨hscales, hoff, fun m' hb => ?_, fun m' hb => ?_, fun u hu => ?_⟩
        hs (shape_measure hs hm)
      · refine spec_mono hg fun o hoo => ?_
        obtain ⟨o1, o2, o3⟩ := hoo
        refine ⟨o1, OutcomeIs.subtype o2 h.fits, ?_⟩
        rw [o3]
        simp only [readerOf, deref_val, hunits]
      · rw [baseMeasure_base, hm] at hb
        rw [Option.some.inj hb]
      · rw [baseMeasure_base, hm] at hb
        rw [← Option.some.inj hb]
        exact hown m hpath (path_declarer h.formed hm hpath hd')
      · simp only [deref_val, hunits]
        exact scaleRead_dynamic hu (hexists u hu)
    · intro α hag a reads har
      refine h.givenMeasure ht hv (shape_measure hs hm) (shape_valid hs) hm ?_
      simp only [GivenMeasure, ho, hα α hag, hii]
      refine ⟨d'', howned, ?_⟩
      rw [har, hyp, hof]
      rfl

/-- 7.8: a request value of measures. -/
theorem read_measure_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) {said : evaluation.steps.Said}
    (hv : Specification.provided request frame x = some said.value)
    (hs : Shape plan.program said.value parameter.declared)
    (hoff : Calendar.ValidOffset said.offset.val) (hof : said.offset = offsetOf request.instant)
    {m : MeasureType} (hm : measureOf parameter.declared = some m)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.parameters.read_measure plan t m.family
      (parameter.owner.map fun e => ⟨place.frame, e⟩) said state ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.parameters.read_measure
  cases hown : parameter.owner with
  | none =>
    simp only [Option.map_none]
    exact read_measures_spec h ht hv hs hoff hof hm hown
  | some e =>
    simp only [Option.map_some]
    unfold evaluation.parameters.read_owned
    obtain ⟨hvalid, -⟩ := h.valid ((h.origin hm).2 e hown)
    have hbelow := (h.at_.below h.at_.frameAt rfl (le_refl _) ((h.givenRanked ht).1 e hown)).1
    have hfind := find_spec h.at_.setting h.at_.ok hvalid
    step with hfind as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [spec_ok]
      refine ⟨hvalid, hbelow, ho, hst, rfl, fun more α a reads _ _ hrule => ?_⟩
      have hrows := shape_measure hs hm
      rw [ht] at hrule
      obtain ⟨frame', definition', parameter', r1, r2, r3, hr⟩ := hrule
      obtain rfl := Option.some.inj (r1.symm.trans (get_extend more h.at_.frameAt))
      obtain rfl := Option.some.inj (r2.symm.trans (definitionAt_extend more h.definitionAt))
      obtain rfl := Option.some.inj (r3.symm.trans h.declared)
      rw [hv] at hr
      have hinvalid := shape_valid hs
      generalize said.value = g at hr hrows hinvalid
      cases g with
      | Rows rows => exact absurd rfl (hrows rows)
      | Invalid n => exact absurd rfl (hinvalid n)
      | _ =>
        simp only [hm, GivenMeasure, hown] at hr
        split at hr
        · obtain ⟨-, rfl⟩ := hr
          exact List.mem_cons_self
        · obtain ⟨d', -, hr⟩ := hr
          simp only [headed, scaled, Prod.mk.injEq] at hr
          rw [hr.2]; exact List.mem_cons_self
    | some u =>
      obtain ⟨y, hy, hyp⟩ := ho
      exact read_sized_spec h ht hv hs hoff hof hm hown hst hy hyp

/-- 7.8, 10.3: the place of the request value of a parameter. -/
theorem given_spec (h : At plan request owners pending t place frame node scope) {x : Usize}
    (ht : node.term = .Given x)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.parameters.given plan request t place x state ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  obtain ⟨d, definition, parameter, hp⟩ := at_parameter h (.inr ht)
  unfold evaluation.parameters.given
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
  | none => exact absent_spec hp ht (by simp [Specification.provided, hpart])
  | some n =>
    obtain ⟨part, hpt, hxl, hshape⟩ := hp.part hpart
    obtain ⟨hql, hqe⟩ := List.getElem?_eq_some_iff.mp hpt
    simp only
    step as ⟨q', hq'⟩
    rw [hqe] at hq'
    subst hq'
    step as ⟨o, ho⟩
    have ho' : q'.values.val[x.val]? = some o := by rw [List.getElem?_eq_getElem hxl, ho]
    have hprov : Specification.provided request f x = o := by simp [Specification.provided, hpart, hpt, ho']
    unfold evaluation.parameters.read_provided
    cases o with
    | none => exact absent_spec hp ht hprov
    | some g =>
      simp only
      have hro := request_offset_spec h.setting
      step with hro as ⟨offset, hof, hoff⟩
      unfold evaluation.parameters.read_marked
      rcases hshape g ho' with ⟨n, rfl⟩ | hshape
      · exact invalid_spec hp ht hprov
      have key : evaluation.parameters.read_given plan t q place.frame ⟨g, offset⟩ state ⦃ r =>
          StepOk plan request t place node state r ⦄ := by
        unfold evaluation.parameters.read_given
        have hbm := base_measure_spec q.declared
        step with hbm as ⟨om, hom⟩
        cases om with
        | none =>
          simp only [evaluation.parameters.unsized_value, Std.bind_ok]
          exact read_plain_spec hp ht (said := ⟨g, offset⟩) hprov hshape hoff hof hom.symm
        | some m =>
          simp only
          step as ⟨pl, hpl⟩
          subst hpl
          exact read_measure_spec hp ht (said := ⟨g, offset⟩) hprov hshape hoff hof hom.symm hst
      cases g with
      | Invalid n => exact absurd rfl (shape_valid hshape n)
      | _ => exact key

end Lemma.Proofs
