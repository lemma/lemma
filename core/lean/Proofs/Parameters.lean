import Proofs.Steps

/-! The rule of the place of a parameter (`CORE.md` 7.8). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table evaluation.walks evaluation.choices evaluation evaluation.steps evaluation.rules evaluation.parameters evaluation.elements evaluation.quantities evaluation.machine Specification

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner} {pending : List Place}
  {t : evaluation.table.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

/-! ## The parameter -/

/-- The parameter that a scope has is of a definition, whose instance the frame has. -/
theorem scope_parameter {p : Program} {s : Scope} {x : Usize} {parameter : Parameter}
    (h : scopeParameter p s x = some parameter) : ∃ d definition, s = .Definition d ∧
      p.definitions.val[d.val]? = some definition ∧
      definition.parameters.val[x.val]? = some parameter := by
  cases s with
  | Definition d =>
    simp only [scopeParameter] at h
    cases hd : p.definitions.val[d.val]? with
    | none => simp [hd] at h
    | some definition =>
      simp only [hd, Option.bind_eq_bind, Option.bind_some] at h
      exact ⟨d, definition, rfl, hd, h⟩
  | Root => simp [scopeParameter] at h
  | Provider d => simp [scopeParameter] at h
  | Predicate d y => simp [scopeParameter] at h
  | Body e d => simp [scopeParameter] at h

/-- What is known at a place of a parameter: its own, or that of its request value. -/
structure AtParameter (plan : Plan) (request : Request) (owners : List evaluation.intake.Owner)
    (pending : List Place) (t : evaluation.table.Table) (place : Place) (frame : Frame) (node : Node)
    (d x : Usize) (definition : Definition) (parameter : Parameter) : Prop where
  at_ : At plan request owners pending t place frame node (.Definition d)
  term : node.term = .Parameter x ∧ parameter.term = place.term ∨
    node.term = .Given x ∧ parameter.given = place.term
  defined : plan.program.definitions.val[d.val]? = some definition
  declared : definition.parameters.val[x.val]? = some parameter

theorem at_parameter (h : At plan request owners pending t place frame node scope) {x : Usize}
    (ht : node.term = .Parameter x ∨ node.term = .Given x) : ∃ d definition parameter,
      AtParameter plan request owners pending t place frame node d x definition parameter := by
  obtain ⟨s, hs, -, hrest⟩ := h.inScope
  rw [h.scopeIs] at hs
  obtain rfl := Option.some.inj hs
  rcases ht with ht | ht <;> rw [ht] at hrest <;> simp only at hrest <;>
    obtain ⟨parameter, hsp, hown⟩ := hrest <;>
    obtain ⟨d, definition, rfl, hd, hx⟩ := scope_parameter hsp
  · exact ⟨d, definition, parameter, h, .inl ⟨ht, hown⟩, hd, hx⟩
  · exact ⟨d, definition, parameter, h, .inr ⟨ht, hown⟩, hd, hx⟩

variable {d x : Usize} {definition : Definition} {parameter : Parameter}

theorem AtParameter.scoped
    (h : AtParameter plan request owners pending t place frame node d x definition parameter) :
    ParameterScoped plan.program definition d x parameter := by
  obtain ⟨⟨-, -, -, -, -, hps, -⟩, -⟩ := premises_definition h.at_.setting.premises h.defined
  exact hps x parameter h.declared

theorem AtParameter.typed
    (h : AtParameter plan request owners pending t place frame node d x definition parameter) :
    ParameterTyped plan.program definition.scope parameter := by
  obtain ⟨-, -, hpt, -⟩ := premises_definition h.at_.setting.premises h.defined
  exact hpt parameter (List.mem_of_getElem? h.declared)

theorem AtParameter.atScope
    (h : AtParameter plan request owners pending t place frame node d x definition parameter) :
    scopeAt plan.program frame = some (.Definition d) := h.at_.frameOk.atScope

theorem AtParameter.definitionAt
    (h : AtParameter plan request owners pending t place frame node d x definition parameter) :
    definitionAt plan.program t.frames.val place.frame = some definition :=
  definitionAt_of h.at_.frameAt h.atScope h.defined

theorem AtParameter.sameScope
    (h : AtParameter plan request owners pending t place frame node d x definition parameter) :
    frame.scope = definition.scope := by
  obtain ⟨⟨n, hn, hns, -⟩, ⟨n', hn', hns', -⟩, -⟩ := h.scoped
  rcases h.term with ⟨-, hown⟩ | ⟨-, hown⟩
  · rw [hown, h.at_.nodeAt] at hn
    obtain rfl := Option.some.inj hn
    exact h.at_.same.trans hns
  · rw [hown, h.at_.nodeAt] at hn'
    obtain rfl := Option.some.inj hn'
    exact h.at_.same.trans hns'

theorem AtParameter.own
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x) : place.term = parameter.term := by
  rcases h.term with ⟨-, hown⟩ | ⟨ht', -⟩
  · exact hown.symm
  · rw [ht] at ht'
    cases ht'

theorem AtParameter.ownGiven
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) : place.term = parameter.given := by
  rcases h.term with ⟨ht', -⟩ | ⟨-, hown⟩
  · rw [ht] at ht'
    cases ht'
  · exact hown.symm

theorem AtParameter.instance'
    (h : AtParameter plan request owners pending t place frame node d x definition parameter) :
    frame.instance.val = place.frame.val := h.at_.frameOk.own d rfl

/-- A term of the scope of the definition is at a valid place of the frame, in its instance. -/
theorem AtParameter.valid
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    {e : Usize} (he : HasScope plan.program e definition.scope) :
    Valid plan.program t.frames.val ⟨place.frame, e⟩ ∧
      (keyAt plan.program t.frames.val ⟨place.frame, e⟩).inst = place.frame.val := by
  obtain ⟨n, hn, hns, -⟩ := he
  refine ⟨⟨frame, n, h.at_.frameAt, hn, h.sameScope.trans hns.symm⟩, ?_⟩
  rw [keyAt_eq (pl := ⟨place.frame, e⟩) h.at_.frameAt]
  exact h.instance'

/-- The place of the parameter, for the request value of it. -/
theorem AtParameter.parameterValid
    (h : AtParameter plan request owners pending t place frame node d x definition parameter) :
    Valid plan.program t.frames.val ⟨place.frame, parameter.term⟩ := by
  obtain ⟨⟨n, hn, hns, -⟩, -⟩ := h.scoped
  exact ⟨frame, n, h.at_.frameAt, hn, h.sameScope.trans hns.symm⟩

theorem AtParameter.fits
    (h : AtParameter plan request owners pending t place frame node d x definition parameter) :
    Specification.Subtype parameter.declared node.ty := by
  have hty := h.at_.typed
  have key : ∀ s q, plan.program.scopes.val[node.scope.val]? = some s →
      scopeParameter plan.program s x = some q → q = parameter := by
    intro s q hs hq
    rw [h.at_.scopeIs] at hs
    obtain rfl := Option.some.inj hs
    simp only [scopeParameter, h.defined, Option.bind_eq_bind, Option.bind_some,
      h.declared] at hq
    exact (Option.some.inj hq).symm
  rcases h.term with ⟨ht, -⟩ | ⟨ht, -⟩ <;> simp only [Typed, ht] at hty <;>
    obtain ⟨s, q, h1, h2, h3⟩ := hty <;> rw [key s q h1 h2] at h3 <;> exact h3

theorem AtParameter.termIs
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x) : place.term = parameter.term := by
  rcases h.term with ⟨-, h⟩ | ⟨ht', -⟩
  · exact h.symm
  · rw [ht] at ht'
    simp at ht'

theorem AtParameter.ranked
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x) :
      HasRankBelow (rankingOf plan.program) parameter.given
        (levelAt plan.program parameter.term).rank ∧
      (∀ t, parameter.default = some t → HasRankBelow (rankingOf plan.program) t
        (levelAt plan.program parameter.term).rank) ∧
      ∀ c ∈ parameter.predicates.val, IsBelow (rankingOf plan.program) c.condition
        (levelOf (levelAt plan.program place.term)) := by
  rw [← h.termIs ht]
  have hrk := h.at_.ranked.2
  simp only [ht] at hrk
  obtain ⟨s, q, h1, h2, h3⟩ := hrk
  rw [h.at_.scopeIs] at h1
  obtain rfl := Option.some.inj h1
  simp only [scopeParameter, h.defined, Option.bind_eq_bind, Option.bind_some, h.declared] at h2
  obtain rfl := Option.some.inj h2
  exact h3

theorem parameter_of_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter) :
    evaluation.steps.parameter_of (alloc.vec.Vec.deref plan.program.definitions) d x
      ⦃ r => r = parameter ⦄ := by
  unfold evaluation.steps.parameter_of
  obtain ⟨hdl, hde⟩ := List.getElem?_eq_some_iff.mp h.defined
  obtain ⟨hxl, hxe⟩ := List.getElem?_eq_some_iff.mp h.declared
  have hdl' : d.val < (alloc.vec.Vec.deref plan.program.definitions).length := by
    simpa using hdl
  step with Slice.index_usize_spec as ⟨def', hdef⟩
  have hdd : def' = definition := by
    rw [hdef]
    simpa using hde
  subst hdd
  step as ⟨q, hq⟩
  rw [hq, hxe]

/-! ## The request -/

/-- The part of the request that the frame has, if it has one, has a value or none for the
parameter, which is invalid or of its shape. -/
theorem AtParameter.part
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    {n : Usize} (hn : frame.part = some n) : ∃ part, request.parts.val[n.val]? = some part ∧
      x.val < part.values.val.length ∧
      ∀ g, part.values.val[x.val]? = some (some g) →
        (∃ n, g = .Invalid n) ∨ Shape plan.program g parameter.declared := by
  obtain ⟨part, owner, hp, ho, hod⟩ := frame_owner h.at_.setting h.at_.ok h.at_.frameAt h.atScope hn
  have hfit := (h.at_.setting.owners.fits n.val part owner hp ho).2
  rw [hod] at hfit
  simp only [definitionOf] at hfit
  obtain ⟨def', hdef', hlen, hvals⟩ := hfit
  rw [h.defined] at hdef'
  obtain rfl := Option.some.inj hdef'
  refine ⟨part, hp, ?_, fun g hg =>
    h.at_.setting.owners.shaped n.val part owner d definition x.val parameter g hp ho hod h.defined
      h.declared hg⟩
  rw [hlen]
  exact (List.getElem?_eq_some_iff.mp h.declared).1

theorem request_provides_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter) :
    evaluation.parameters.is_provided request frame x ⦃ b => b = (Specification.provided request frame x).isSome ⦄ := by
  unfold evaluation.parameters.is_provided Specification.provided
  cases hp : frame.part with
  | none => simp
  | some n =>
    obtain ⟨part, hpart, hxl, -⟩ := h.part hp
    obtain ⟨hql, hqe⟩ := List.getElem?_eq_some_iff.mp hpart
    simp only
    step as ⟨q, hq⟩
    rw [hqe] at hq
    subst hq
    step as ⟨o, ho⟩
    have ho' : q.values.val[x.val]? = some o := by rw [List.getElem?_eq_getElem hxl, ho]
    cases o <;> simp [hpart, ho']

/-! ## Where the value is from -/

/-- The term is a veto. -/
def IsVeto (p : Program) (e : Usize) : Prop :=
  ∃ n m, p.terms.val[e.val]? = some n ∧ n.term = .Veto m

/-- A source of the value of a parameter, and what the rules say of it. -/
structure SourceOk (plan : Plan) (request : Request) (t : evaluation.table.Table) (place : Place)
    (frame : Frame) (x : Usize) (parameter : Parameter) (s : Source) : Prop where
  valid : Valid plan.program t.frames.val s.place
  belowRaw : (keyAt plan.program t.frames.val s.place).Below (rawKey plan.program parameter frame place)
  typed : HasType plan.program s.place.term parameter.declared ∨
    IsVeto plan.program s.place.term
  same : Rowless parameter.declared ∨
    (keyAt plan.program t.frames.val s.place).inst = place.frame.val
  raw : ∀ α, Specification.raw plan.program request α frame parameter place x =
    ⟨α s.place, [s.place], s.provided⟩

/-- What has a lower rank than the value before its predicates is below it. -/
theorem below_raw {frames : List Frame} {pl : Place} (hv : Valid plan.program frames pl)
    (hr : HasRankBelow (rankingOf plan.program) pl.term
      (levelAt plan.program parameter.term).rank) :
    (keyAt plan.program frames pl).Below (rawKey plan.program parameter frame place) := by
  obtain ⟨n, hn, hlt⟩ := hr
  obtain ⟨f, n', hf, hn', -⟩ := hv
  rw [keyAt_eq hf]
  have hl := levelAt_eq hn
  unfold Key.Below keyOf
  simp only [hl]
  omega

/-- What is below the value before its predicates is below the place of the parameter. -/
theorem AtParameter.key
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x) :
    (rawKey plan.program parameter frame place).AtMost (keyAt plan.program t.frames.val place) := by
  rw [h.at_.key]
  have h2 := h.instance'
  unfold Key.AtMost keyOf
  rw [h.termIs ht]
  exact ⟨h2.symm, le_refl _, .inr ⟨rfl, Nat.zero_le _⟩⟩

theorem AtParameter.source
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x) {s : Source}
    (hs : SourceOk plan request t place frame x parameter s) :
    (keyAt plan.program t.frames.val s.place).Below (keyAt plan.program t.frames.val place) :=
  hs.belowRaw.atMost (h.key ht)

theorem application_at_spec {e : Usize} {n : Node} {application : Application}
    (hn : plan.program.terms.val[e.val]? = some n) (ht : n.term = .Apply application) :
    evaluation.steps.application_at plan.program e ⦃ r => r = application ⦄ := by
  unfold evaluation.steps.application_at
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hn
  step as ⟨n', hn'⟩
  rw [he] at hn'
  subst hn'
  rw [ht]
  simp

@[step]
theorem place_in_spec (φ : Usize) (term : Option Usize) :
    evaluation.steps.place_in φ term ⦃ r => r = term.map (fun t => ⟨φ, t⟩) ⦄ := by
  unfold evaluation.steps.place_in
  cases term <;> simp

theorem argument_place_spec (a : Option Argument) (caller own : Usize) :
    evaluation.parameters.argument_place a caller own ⦃ r =>
      r = a.map (fun a => ⟨if a.literal then own else caller, a.term⟩) ⦄ := by
  unfold evaluation.parameters.argument_place
  cases a with
  | none => simp
  | some a =>
    simp only
    split_ifs with hl <;> step as ⟨r, hr⟩ <;> rw [hr] <;> simp [hl]

/-- 7.8: the argument that binds the parameter. -/
theorem argument_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter) :
    evaluation.parameters.argument plan.program frame place.frame x ⦃ r =>
      r = argumentPlace plan.program frame place.frame x ∧
      ∀ pl, r = some pl → Valid plan.program t.frames.val pl ∧
        (keyAt plan.program t.frames.val pl).Below (rawKey plan.program parameter frame place) ∧
        (HasType plan.program pl.term parameter.declared ∨ IsVeto plan.program pl.term) ∧
        Rowless parameter.declared ⦄ := by
  unfold evaluation.parameters.argument argumentPlace
  cases ho : frame.origin with
  | Root => simp
  | Predicate pl => simp
  | Row pl j => simp
  | Element pl j => simp
  | Application pl =>
    have hmade := h.at_.ok.made.tree.made _ _ h.at_.frameAt
    unfold Made at hmade
    rw [h.atScope] at hmade
    simp only [ho, IsMade] at hmade
    obtain ⟨n, application, caller, hn, hna, hd', hcaller, -, hcs, -⟩ := hmade
    have ha := application_at_spec hn hna
    simp only
    step with ha as ⟨a, hae⟩
    subst hae
    have hfa := find_argument_spec (alloc.vec.Vec.deref a.arguments) x
    step with hfa as ⟨o, hoe⟩
    rw [deref_val] at hoe
    subst hoe
    have hap := argument_place_spec (argumentOf a.arguments.val x) pl.frame place.frame
    step with hap as ⟨r, hr⟩
    refine ⟨by rw [hr, hn]; simp [hna], ?_⟩
    intro pl' hpl'
    rw [hr] at hpl'
    obtain ⟨arg, harg, rfl⟩ := Option.map_eq_some_iff.mp hpl'
    -- the argument
    unfold argumentOf at harg
    have hbm := List.mem_of_find?_eq_some harg
    have hbx : arg.parameter = x := by simpa using List.find?_some harg
    obtain ⟨⟨s, -, -, hrest⟩, ⟨-, hrank⟩, -, hty⟩ := premises_term h.at_.setting.premises hn
    rw [hna] at hrest hrank
    simp only [Typed, hna] at hty
    obtain ⟨-, -, callee, hcallee, hargs, -⟩ := hrest
    obtain ⟨-, callee2, hcallee2, hrank2⟩ := hrank
    obtain ⟨-, -, callee3, hcallee3, -, hty3⟩ := hty
    rw [hd', h.defined] at hcallee hcallee2 hcallee3
    obtain rfl := Option.some.inj hcallee
    obtain rfl := Option.some.inj hcallee2
    obtain rfl := Option.some.inj hcallee3
    obtain ⟨hscope, -⟩ := hargs arg hbm
    obtain ⟨q, hq, hrb⟩ := hrank2 arg hbm
    obtain ⟨q', hq', hrow, hT⟩ := hty3 arg hbm
    rw [hbx, h.declared] at hq hq'
    obtain rfl := Option.some.inj hq
    obtain rfl := Option.some.inj hq'
    have hV : Valid plan.program t.frames.val
        ⟨if arg.literal then place.frame else pl.frame, arg.term⟩ := by
      cases hl : arg.literal with
      | true =>
        rw [hl] at hscope
        exact (h.valid hscope).1
      | false =>
        rw [hl] at hscope
        obtain ⟨m, hm, hms, -⟩ := hscope
        exact ⟨caller, m, hcaller, hm, hcs.trans hms.symm⟩
    refine ⟨hV, ?_, hT.imp_left And.left, hrow⟩
    obtain ⟨l, hl', hrb⟩ := hrb
    rw [← levelAt_eq hl'] at hrb
    rcases hrb with hrb | ⟨⟨d', hprov⟩, hl, m, hm, hle⟩
    · exact below_raw hV hrb
    · -- the application is in a provider frame, which is of a lesser depth than the instance
      obtain ⟨scope, hco⟩ := h.at_.ok.made.each _ _ hcaller
      have hcp : scope = .Provider d' := by
        have h1 := hco.atScope
        unfold scopeAt at h1
        rw [hcs, hprov] at h1
        exact (Option.some.inj h1).symm
      have e1 := hco.deep.provider d' hcp
      have e2 := h.at_.frameOk.deep.application d pl rfl ho
      rw [hl, ite_eq_right (by simp), keyAt_eq (pl := ⟨pl.frame, arg.term⟩) hcaller]
      have hlm := levelAt_eq hm
      unfold Key.Below keyOf
      simp only [hlm]
      omega

/-- 7.8: the cases. -/
theorem source_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x) :
    evaluation.parameters.source plan.program request t place parameter x ⦃ r =>
      SourceOk plan request t place frame x parameter r ⦄ := by
  unfold evaluation.parameters.source
  obtain ⟨hgR, hdR, -⟩ := h.ranked ht
  obtain ⟨-, ⟨gn, hgn, hgs, -⟩, hdS, -⟩ := h.scoped
  obtain ⟨-, -, -, -, -, -, hgT, hdT, -⟩ := h.typed
  have hgV : Valid plan.program t.frames.val ⟨place.frame, parameter.given⟩ :=
    ⟨frame, gn, h.at_.frameAt, hgn, h.sameScope.trans hgs.symm⟩
  have hgI : (keyAt plan.program t.frames.val ⟨place.frame, parameter.given⟩).inst =
      place.frame.val := by
    rw [keyAt_eq (pl := ⟨place.frame, parameter.given⟩) h.at_.frameAt]
    exact h.instance'
  obtain ⟨hfl, hfe⟩ := List.getElem?_eq_some_iff.mp h.at_.frameAt
  step as ⟨f, hf⟩
  rw [hfe] at hf
  subst hf
  have ha := argument_spec h
  step with ha as ⟨o, ho, hov⟩
  cases o with
  | some pl =>
    obtain ⟨h1, h2, h3, h4⟩ := hov pl rfl
    simp only [spec_ok]
    refine ⟨h1, h2, h3, .inl h4, fun α => ?_⟩
    unfold Specification.raw
    rw [← ho]
  | none =>
    simp only
    unfold evaluation.parameters.unbound evaluation.parameters.default_place
    have hp := request_provides_spec h
    step with hp as ⟨b, hb⟩
    cases hg : Specification.provided request f x with
    | some g =>
      rw [hg] at hb
      simp only [hb, Option.isSome_some, ite_true, spec_ok]
      refine ⟨hgV, below_raw hgV hgR, .inl hgT, .inr hgI, fun α => ?_⟩
      unfold Specification.raw
      rw [← ho]
      simp only [hg]
    | none =>
      rw [hg] at hb
      simp only [hb, Option.isSome_none, Bool.false_eq_true, ite_false]
      cases hdef : parameter.default with
      | none =>
        simp only [Std.bind_ok, spec_ok]
        refine ⟨hgV, below_raw hgV hgR, .inl hgT, .inr hgI, fun α => ?_⟩
        unfold Specification.raw
        rw [← ho]
        simp only [hg, hdef]
      | some e =>
        simp only [Std.bind_ok, spec_ok]
        obtain ⟨hV, hI⟩ := h.valid (hdS e hdef)
        refine ⟨hV, below_raw hV (hdR e hdef), .inl (hdT e hdef), .inr hI, fun α => ?_⟩
        unfold Specification.raw
        rw [← ho]
        simp only [hg, hdef]

end Lemma.Proofs
