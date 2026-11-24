import Proofs.Measures
import Proofs.Stricts

/-! The places of the scales of units (`CORE.md` 3.3, 7.11): the terms of an owner's definition in
its instance frame. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table evaluation.walks evaluation.choices evaluation evaluation.steps evaluation.rules evaluation.parameters evaluation.elements evaluation.quantities evaluation.machine Specification

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner} {pending : List Place}
  {t : evaluation.table.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

/-! ## Families -/

theorem premises_family {p : Program} (h : Premises p) {f : Usize}
    {family : Family} (hf : p.families.val[f.val]? = some family) :
    FamilyScoped p family ∧ FamilyRanked (rankingOf p) f family ∧ FamilyTyped p family := by
  have := h (.Family f)
  simp only [failing, hf] at this
  exact firstOf_all this

/-- The family of a unit. -/
theorem family_of_unit {p : Program} {family u : Usize} {unit : ir.program.Unit}
    (h : unitOf p family u = some unit) :
    ∃ f, p.families.val[family.val]? = some f ∧ f.units.val[u.val]? = some unit := by
  cases hf : p.families.val[family.val]? with
  | none => simp [unitOf, hf] at h
  | some f =>
    rw [unitOf_eq hf] at h
    exact ⟨f, rfl, h⟩

/-- The term by which a definition gives a unit its scale: of its scope, below the unit, and a
number. -/
theorem scale_declared {p : Program} (h : Premises p) {family u : Usize}
    {unit : ir.program.Unit} (hu : unitOf p family u = some unit) {ds : alloc.vec.Vec Declarer}
    (hs : unit.scale = .Dynamic ds) {x : Declarer} (hx : x ∈ ds.val) :
    (∃ definition, p.definitions.val[x.definition.val]? = some definition ∧
      HasScope p x.term definition.scope) ∧ (∃ r, unitRank (rankingOf p) family u = some r ∧
        HasRankBelow (rankingOf p) x.term r) ∧
      HasKind p x.term .Number := by
  obtain ⟨f, hf, hg⟩ := family_of_unit hu
  have hm := List.mem_of_getElem? hg
  obtain ⟨h1, h2, h3⟩ := premises_family h hf
  have h3' := h3 unit hm
  rw [hs] at h3'
  obtain ⟨ranks, hr, h2⟩ := h2
  obtain ⟨r, hr', h2⟩ := h2 u.val unit hg ds hs
  exact ⟨(h1 unit hm ds hs).2.1 x hx, ⟨r, by simp [unitRank, hr, hr'], h2 x hx⟩, h3' x hx⟩

/-! ## Owners -/

/-- The frame of an owner is the instance frame of its definition. -/
theorem owner_scope (hok : TableIs plan request pending t) {w : Usize} {f : Frame} {d : Usize}
    (hf : t.frames.val[w.val]? = some f) (hs : scopeAt plan.program f = some (.Definition d)) :
    ∃ definition, plan.program.definitions.val[d.val]? = some definition ∧
      f.scope = definition.scope := by
  obtain ⟨s, hfo⟩ := hok.made.each _ _ hf
  have hse := hfo.atScope
  rw [hs] at hse
  obtain rfl := Option.some.inj hse
  obtain ⟨inst, definition, h1, -, h3, h4, -⟩ := hfo.instance' d rfl
  rw [hfo.own d rfl, hf] at h1
  obtain rfl := Option.some.inj h1
  exact ⟨definition, h3, h4⟩

theorem ownedBy_of {p : Program} {frames : List Frame} {w : Usize} {f : Frame} {d : Usize}
    (hf : frames[w.val]? = some f) (hs : scopeAt p f = some (.Definition d)) :
    OwnedBy p frames w d := ⟨f, _, hf, hs, rfl⟩

theorem base_measureOf {T : Ty} {m : MeasureType} (h : T.base = .Measure m) :
    measureOf T = some m := by rw [← baseMeasure_base, h]; rfl

/-- 4.3: the measure type of a well-formed type is well-formed. -/
theorem formed_measure {p : Program} {s : Usize} {T : Ty} (h : WellFormedType p s T)
    {m : MeasureType} (hm : measureOf T = some m) : MeasureIn p s m := by
  unfold WellFormedType at h
  unfold measureOf at hm
  split at hm
  · next hb =>
    rw [hb] at h
    exact Option.some.inj hm ▸ h
  · next hb =>
    rw [hb] at h
    exact Option.some.inj hm ▸ h
  · simp at hm

/-- The units of a type whose owner is at a path are declared by the definitions of the path. -/
theorem path_declares {p : Program} {s : Usize} {T : Ty} (h : WellFormedType p s T)
    {m : MeasureType} (hm : measureOf T = some m) {path : Path} (ho : m.owned = .By path) {d : Usize}
    (hd : d ∈ path.definitions.val) {u : Usize} (hu : u ∈ m.units.val) :
    IsDeclared p m.family u d := by
  have hown := (formed_measure h hm).2.2
  simp only [OwnedIn, ho] at hown
  exact (hown.2.2 d hd).2.2 u hu

/-- The definitions of the path of a type are owners of its family. -/
theorem path_owns {p : Program} {s : Usize} {T : Ty} (h : WellFormedType p s T) {m : MeasureType}
    (hm : measureOf T = some m) {path : Path} (ho : m.owned = .By path) {d : Usize}
    (hd : d ∈ path.definitions.val) : IsOwner p m.family d := by
  have hown := (formed_measure h hm).2.2
  simp only [OwnedIn, ho] at hown
  exact (hown.2.2 d hd).2.1

/-- The definitions of the path of a type are owners of its family that declare its units. -/
theorem path_declarer {p : Program} {s : Usize} {T : Ty} (h : WellFormedType p s T)
    {m : MeasureType} (hm : measureOf T = some m) {path : Path} (ho : m.owned = .By path) {d : Usize}
    (hd : d ∈ path.definitions.val) : Declares p m d :=
  ⟨path_owns h hm ho hd, fun _ hu => path_declares h hm ho hd hu⟩

/-- The units of a well-formed type are of its family. -/
theorem type_units {p : Program} {s : Usize} {T : Ty} (h : WellFormedType p s T)
    {m : MeasureType} (hm : measureOf T = some m) :
    ∀ u ∈ m.units.val, unitOf p m.family u ≠ none := (formed_measure h hm).2.1

/-! ## Places of scales -/

/-- A literal unit is no dynamic one. -/
theorem dynamicUnits_literal {p : Program} {family : Usize} {us : List Usize}
    (h : ∀ u ∈ us, IsLiteralUnit p family u) : dynamicUnits p family us = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro u hu
  obtain ⟨hm, unit, ds, h1, h2⟩ := (dynamicUnits_mem _ _ _ _).mp hu
  obtain ⟨unit', q, h3, h4⟩ := h u hm
  rw [h1] at h3
  obtain rfl := Option.some.inj h3
  rw [h2] at h4
  simp at h4

theorem scalePlaces_mem {p : Program} {d family : Usize} {units : List Usize} {w : Usize}
    {pl : Place} (h : pl ∈ scalePlaces p d family units w) : pl.frame = w ∧ ∃ u ∈ units,
      ∃ unit ds x, unitOf p family u = some unit ∧ unit.scale = .Dynamic ds ∧ x ∈ ds.val ∧
        x.definition = d ∧ x.term = pl.term := by
  rw [scalePlaces_eq, List.mem_filterMap] at h
  obtain ⟨u, hu, hpl⟩ := h
  obtain ⟨term, ht, rfl⟩ := Option.map_eq_some_iff.mp hpl
  exact ⟨rfl, u, hu, scaleTerm_some ht⟩

theorem scalePlaces_length {p : Program} {d family : Usize} {units : List Usize} (w : Usize)
    (h : ∀ u ∈ units, IsDynamicUnit p family u ∧ IsDeclared p family u d) :
    (scalePlaces p d family units w).length = units.length := by
  rw [scalePlaces_eq]
  induction units with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨term, ht⟩ := scaleTerm_declared (h u List.mem_cons_self).1 (h u List.mem_cons_self).2
    rw [List.filterMap_cons, ht]
    simp only [Option.map_some, List.length_cons]
    rw [ih fun v hv => h v (List.mem_cons_of_mem _ hv)]

/-- The place of a scale is valid, in the instance frame of its owner. -/
theorem scale_valid (hs : Setting plan request owners) (hok : TableIs plan request pending t)
    {w : Usize} {f : Frame} {d : Usize} (hf : t.frames.val[w.val]? = some f)
    (hd : scopeAt plan.program f = some (.Definition d)) {family : Usize} {units : List Usize}
    {pl : Place} (hpl : pl ∈ scalePlaces plan.program d family units w) :
    Valid plan.program t.frames.val pl ∧ HasKind plan.program pl.term .Number := by
  obtain ⟨hfr, u, -, unit, ds, x, h1, h2, h3, h4, h5⟩ := scalePlaces_mem hpl
  obtain ⟨⟨definition, hdef, n, hn, hns⟩, -, hk⟩ := scale_declared hs.premises h1 h2 h3
  obtain ⟨definition', hdef', hscope⟩ := owner_scope hok hf hd
  rw [h4, hdef'] at hdef
  obtain rfl := Option.some.inj hdef
  rw [h5] at hn hk
  exact ⟨⟨f, n, by rw [hfr]; exact hf, hn, hscope.trans hns.1.symm⟩, hk⟩

/-- The place of a scale is below a term whose units are of a lower rank. -/
theorem At.scaleBelow (h : At plan request owners pending t place frame node scope) {w : Usize}
    {f : Frame} (hf : t.frames.val[w.val]? = some f) {d family : Usize} {units : List Usize}
    (hr : ∀ u ∈ units, UnitRanked plan.program (rankingOf plan.program) family u
      (levelAt plan.program place.term).rank) {pl : Place}
    (hpl : pl ∈ scalePlaces plan.program d family units w) :
    (keyAt plan.program t.frames.val pl).Below (keyAt plan.program t.frames.val place) := by
  obtain ⟨hfr, u, hu, unit, ds, x, h1, h2, h3, -, h5⟩ := scalePlaces_mem hpl
  obtain ⟨-, ⟨r, hur, hrank⟩, -⟩ := scale_declared h.setting.premises h1 h2 h3
  obtain ⟨unit', h1', hlt⟩ := hr u hu
  rw [h1] at h1'
  obtain rfl := Option.some.inj h1'
  obtain ⟨r', hur', hle⟩ := hlt ds h2
  rw [hur] at hur'
  obtain rfl := Option.some.inj hur'
  rw [h5] at hrank
  have := h.lower (φ := pl.frame) (by rw [hfr]; exact hf) hrank hle.le
  exact this

/-- The scales that are read of an owner, when all its places have values. -/
theorem scales_read (hs : Setting plan request owners) (hok : TableIs plan request pending t)
    {w : Usize} {f : Frame} {d : Usize} (hf : t.frames.val[w.val]? = some f)
    (hd : scopeAt plan.program f = some (.Definition d)) {family : Usize} {units : Slice Usize}
    (hu : ∀ u ∈ units.val, IsDynamicUnit plan.program family u ∧ IsDeclared plan.program family u d)
    {values : Slice Value}
    (hv : List.Forall₂ (fun pl v => ∃ e ∈ t.entries.val, e.place = pl ∧
      e.analysis.outcome = .Value v) (scalePlaces plan.program d family units.val w) values.val) :
    ScalesOk plan.program family
      ⟨alloc.vec.Vec.deref plan.program.families, family, units, values⟩ where
  families := deref_val _
  ofFamily := rfl
  typed _ hf := (premises_family hs.premises hf).2.2
  length := by
    rw [← hv.length_eq]
    exact scalePlaces_length w hu
  numbers v hm := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    rw [List.forall₂_iff_get] at hv
    obtain ⟨e, he, hep, hev⟩ := hv.2 i (by rw [hv.1]; exact hi) hi
    obtain ⟨-, hk⟩ := scale_valid hs hok hf hd (List.get_mem _ ⟨i, by rw [hv.1]; exact hi⟩)
    obtain ⟨x, hx, hxk⟩ := entry_kind hok he (hep ▸ hk) _ hev
    simp only [List.get_eq_getElem] at hx
    cases hxk with
    | number hq => exact ⟨_, hx, hq⟩

/-- The scales of literal units are read from no place. -/
theorem no_scales (hs : Setting plan request owners) (family : Usize) {units : Slice Usize}
    {values : Slice Value} (hu : units.val = []) (hv : values.val = []) :
    ScalesOk plan.program family
      ⟨alloc.vec.Vec.deref plan.program.families, family, units, values⟩ where
  families := deref_val _
  ofFamily := rfl
  typed _ hf := (premises_family hs.premises hf).2.2
  length := by simp [hu, hv]
  numbers v hm := by simp [hv] at hm

theorem empty_slice (A : Type) : (Array.to_slice (Std.Array.empty A)).val = [] := rfl

/-! ## A walk over scales -/

/-- The walk over operands that depend on a place, from the state that the rule is in. -/
theorem headed_walk_spec
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state)
    (hwalk : walkOf node.term = none) (hchoose : ∀ d bs, node.term ≠ .Choose d bs)
    (hparameter : ∀ x, node.term ≠ .Parameter x) (heach : ∀ each, node.term ≠ .Each each)
    {ps : List Place}
    (hps : ∀ ps', HeadedAt plan.program request t.frames.val t.entries.val place ps' node.term →
      ps' = ps) :
    hasFrames state = false ∧
      evaluation.steps.headed_walk state ⦃ w => WalkAt .Strict t.entries.val ps w ⦄ := by
  cases state with
  | Start => exact ⟨rfl, no_operands_spec .Strict t.entries.val ps⟩
  | Walk w =>
    obtain ⟨mode, terms, hw, -⟩ := hst
    rw [hwalk] at hw
    simp at hw
  | Choice c =>
    obtain ⟨d, bs, ht, -⟩ := hst
    exact absurd ht (hchoose d bs)
  | Refining r =>
    obtain ⟨x, ht, -⟩ := hst
    exact absurd ht (hparameter x)
  | Elements s =>
    obtain ⟨each, ts, ks, ht, -⟩ := hst
    exact absurd ht (heach each)
  | Headed w =>
    obtain ⟨ps', hh, hw⟩ := hst
    obtain rfl := hps ps' hh
    refine ⟨rfl, ?_⟩
    simp only [evaluation.steps.headed_walk, spec_ok]
    exact hw

/-- 7.11, 10.3: what is made of the scales of some units for an owner. -/
theorem scaled_walk_spec (h : At plan request owners pending t place frame node scope) {u : Usize}
    {x : Entry} (hx : t.entries.val[u.val]? = some x) {family : Usize} {us : List Usize}
    {units terms : alloc.vec.Vec Usize} (hunits : units.val = dynamicUnits plan.program family us)
    {w : Usize} {f : Frame} {d : Usize} (hf : t.frames.val[w.val]? = some f)
    (hd : scopeAt plan.program f = some (.Definition d))
    (hdeclared : ∀ u ∈ us, IsDeclared plan.program family u d)
    (hranked : ∀ u ∈ us, UnitRanked plan.program (rankingOf plan.program) family u
      (levelAt plan.program place.term).rank)
    (hroom : us.length < Usize.max)
    (hterms : terms.val.map (⟨w, ·⟩) = scalePlaces plan.program d family units.val w)
    (hheaded : HeadedAt plan.program request t.frames.val t.entries.val place
      (scalePlaces plan.program d family (dynamicUnits plan.program family us) w) node.term)
    {walk : Walk} (hw : WalkAt .Strict t.entries.val
      (scalePlaces plan.program d family (dynamicUnits plan.program family us) w) walk)
    (hst : hasFrames state = false) (strictly : evaluation.steps.Strictly) {g : (Usize → ℚ) → Out}
    (hvalue : ∀ vs : Slice Value,
      ScalesOk plan.program family ⟨alloc.vec.Vec.deref plan.program.families, family,
        alloc.vec.Vec.deref units, vs⟩ →
      evaluation.steps.strict_value strictly vs ⦃ o => WfOutcome (placesOf plan.program t.frames.val) o ∧
        OutcomeIs plan.program t.frames.val (keyAt plan.program t.frames.val place) o node.ty ∧
        out o = g (scaleOf plan.program family (dynamicUnits plan.program family us)
          (vs.val.map val)) ⦄)
    (hrule : ∀ α, Agree t.entries.val α → ∀ a reads,
      (a, reads) = headed α x.place (scaled plan.program α d family us w g) →
      Rule plan.program request t.frames.val α place a reads node.term) :
    evaluation.steps.walk_headed plan.layout t u (.Terms w (alloc.vec.Vec.deref terms)) strictly walk
      ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hops := AreOperands.terms w (alloc.vec.Vec.deref terms)
  rw [deref_val, hterms, hunits] at hops
  have hdyn : ∀ u ∈ dynamicUnits plan.program family us,
      IsDynamicUnit plan.program family u ∧ IsDeclared plan.program family u d := by
    intro u hu
    obtain ⟨hm, hdu⟩ := (dynamicUnits_mem _ _ _ _).mp hu
    exact ⟨hdu, hdeclared u hm⟩
  refine walk_headed_spec h hx hops ?_ (fun pl hpl => ⟨(scale_valid h.setting h.ok hf hd hpl).1,
    h.scaleBelow hf (fun u hu => hranked u ((dynamicUnits_mem _ _ _ _).mp hu).1) hpl⟩) hheaded hw
    hst strictly (f := fun vs => g (scaleOf plan.program family
      (dynamicUnits plan.program family us) vs)) (fun vs hvs => hvalue vs ?_)
    fun α hα a reads ha => hrule α hα a reads ha
  · rw [scalePlaces_length w hdyn]
    exact lt_of_le_of_lt (dynamicUnits_length _ _ _) hroom
  · refine scales_read h.setting h.ok hf hd (by rw [deref_val, hunits]; exact hdyn) ?_
    rw [deref_val, hunits]
    exact hvs

end Lemma.Proofs
