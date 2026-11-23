import LemmaVerified.Terms

/-! The rule of the place of a parameter (`CORE.md` 7.8). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables walks choices evaluation Rules

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

/-! ## Where the value is from -/

/-- What is known at the place of a parameter. -/
structure AtParameter (plan : Plan) (request : Request) (owners : List intake.Owner)
    (pending : List Place) (t : tables.Table) (place : Place) (frame : Frame) (node : Node)
    (d x : Usize) (definition : Definition) (parameter : Parameter) : Prop where
  at_ : At plan request owners pending t place frame node (.Definition d)
  term : node.term = .Parameter x
  defined : plan.program.definitions.val[d.val]? = some definition
  declared : definition.parameters.val[x.val]? = some parameter
  own : parameter.term = place.term

theorem at_parameter (h : At plan request owners pending t place frame node scope) {x : Usize}
    (ht : node.term = .Parameter x) : ∃ d definition parameter,
      AtParameter plan request owners pending t place frame node d x definition parameter := by
  obtain ⟨s, hs, -, hrest⟩ := h.inScope
  rw [ht] at hrest
  simp only at hrest
  obtain ⟨parameter, hsp, hown⟩ := hrest
  have hss : s = scope := by
    have := h.scopeIs
    rw [hs] at this
    exact Option.some.inj this
  subst hss
  cases s with
  | Definition d =>
    simp only [scopeParameter] at hsp
    cases hd : plan.program.definitions.val[d.val]? with
    | none => simp [hd] at hsp
    | some definition =>
      simp only [hd, Option.bind_eq_bind, Option.bind_some] at hsp
      exact ⟨d, definition, parameter, h, ht, hd, hsp, hown⟩
  | Root => simp [scopeParameter] at hsp
  | Provider d => simp [scopeParameter] at hsp
  | Predicate d y => simp [scopeParameter] at hsp

variable {d x : Usize} {definition : Definition} {parameter : Parameter}

theorem AtParameter.facts
    (h : AtParameter plan request owners pending t place frame node d x definition parameter) :
    ParameterScoped plan.program definition d x parameter ∧
    (HasType plan.program parameter.term parameter.declared ∧
      (∀ t, parameter.default = some t → HasType plan.program t parameter.declared) ∧
      ∀ c ∈ parameter.predicates.val, HasKind plan.program c.condition .Boolean) ∧
    Rules.Subtype parameter.declared node.ty ∧
    (∀ t, parameter.default = some t → HasRankBelow plan.program t node.rank) ∧
    (∀ c ∈ parameter.predicates.val, HasRankBelow plan.program c.condition node.rank) ∧
    frame.scope = definition.scope ∧ scopeAt plan.program frame = some (.Definition d) := by
  obtain ⟨⟨hs1, -, -, hps, -⟩, -, ⟨hpt, -⟩⟩ :=
    premises_definition h.at_.setting.premises h.defined
  have hmem := List.mem_of_getElem? h.declared
  obtain ⟨-, hp1, hp2, hp3⟩ := hpt parameter hmem
  have hps' := hps x parameter h.declared
  have hsame : ∀ s, plan.program.scopes.val[node.scope.val]? = some s → s = .Definition d := by
    intro s hs
    have := h.at_.scopeIs
    rw [hs] at this
    exact Option.some.inj this
  have hpar : ∀ q, scopeParameter plan.program (.Definition d) x = some q → q = parameter := by
    intro q hq
    simp only [scopeParameter, h.defined, Option.bind_eq_bind, Option.bind_some] at hq
    rw [h.declared] at hq
    exact (Option.some.inj hq).symm
  have hty := h.at_.typed
  simp only [Typed, h.term] at hty
  obtain ⟨s, q, h1, h2, h3⟩ := hty
  have e1 := hsame s h1
  subst e1
  have e2 := hpar q h2
  subst e2
  have hrk := h.at_.ranked.2
  simp only [h.term] at hrk
  obtain ⟨s', q', g1, g2, g3, g4⟩ := hrk
  have e3 := hsame s' g1
  subst e3
  have e4 := hpar q' g2
  subst e4
  refine ⟨hps', ⟨hp1, hp2, hp3⟩, h3, g3, g4, ?_, h.at_.frameOk.atScope⟩
  obtain ⟨⟨n, hn, hns, -⟩, -⟩ := hps'
  rw [h.own, h.at_.nodeAt] at hn
  have := Option.some.inj hn
  subst this
  exact h.at_.same.trans hns

/-- A source of the value of a parameter, and what the rules say of it. -/
def SourceOk (plan : Plan) (request : Request) (t : tables.Table) (place : Place) (frame : Frame)
    (node : Node) (x : Usize) (parameter : Parameter) : Source → Prop
  | .Term pl => Valid plan.program t.frames.val pl ∧ rankOf plan.program pl.term < node.rank.val ∧
      HasType plan.program pl.term parameter.declared ∧
      ∀ α, Rules.raw plan.program request α frame parameter place x =
        ⟨α pl, [(pl, true)], false⟩
  | .Given v => ValueIs plan.program t.frames.val v parameter.declared ∧
      ∀ α, Rules.raw plan.program request α frame parameter place x =
        ⟨settledValue (val v), [], true⟩
  | .Missing => ∀ α, Rules.raw plan.program request α frame parameter place x =
        ⟨⟨.veto (.missing {place}), {place}, {place}⟩, [], false⟩

theorem application_at_spec {e : Usize} {n : Node} {application : Application}
    (hn : plan.program.terms.val[e.val]? = some n) (ht : n.term = .Apply application) :
    evaluation.application_at plan.program e ⦃ r => r = application ⦄ := by
  unfold evaluation.application_at
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hn
  step as ⟨n', hn'⟩
  rw [he] at hn'
  subst hn'
  rw [ht]
  simp

@[step]
theorem place_in_spec (φ : Usize) (term : Option Usize) :
    evaluation.place_in φ term ⦃ r => r = term.map (fun t => ⟨φ, t⟩) ⦄ := by
  unfold evaluation.place_in
  cases term <;> simp

theorem given_spec (g : Given) {T : Ty} (hs : Shape g T) (p : Program) (frames : List Frame) :
    evaluation.given g ⦃ v => ValueIs p frames v T ∧ val v = Rules.given g ⦄ := by
  unfold evaluation.given
  cases hs with
  | boolean hk => simp [val, Rules.given, ValueIs.boolean hk]
  | number hk hr =>
    simp only
    step as ⟨r', hr'⟩
    rw [hr']
    exact ⟨.number hk hr, rfl⟩
  | ratio hk hr =>
    simp only
    step as ⟨r', hr'⟩
    rw [hr']
    exact ⟨.ratio hk hr, rfl⟩

/-- 7.8: the argument that binds the parameter. -/
theorem argument_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter) :
    evaluation.argument plan.program frame x ⦃ r =>
      r = argumentPlace plan.program frame x ∧
      ∀ pl, r = some pl → Valid plan.program t.frames.val pl ∧
        rankOf plan.program pl.term < node.rank.val ∧
        HasType plan.program pl.term parameter.declared ⦄ := by
  unfold evaluation.argument argumentPlace
  cases ho : frame.origin with
  | Root => simp
  | Predicate pl => simp
  | Application pl =>
    obtain ⟨n, application, hn, hna, hv, hd⟩ := h.at_.frameOk.origin pl ho
    have hd' := hd d rfl
    have ha := application_at_spec hn hna
    simp only
    step with ha as ⟨a, hae⟩
    subst hae
    have hfa := find_argument_spec (alloc.vec.Vec.deref a.arguments) x
    step with hfa as ⟨o, hoe⟩
    rw [deref_val] at hoe
    subst hoe
    step as ⟨r, hr⟩
    refine ⟨by rw [hr, hn]; simp [hna], ?_⟩
    intro pl' hpl'
    rw [hr] at hpl'
    obtain ⟨arg, harg, rfl⟩ := Option.map_eq_some_iff.mp hpl'
    -- the argument
    unfold argumentOf at harg
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp harg
    have hbm := List.mem_of_find?_eq_some hb
    have hbx : b.parameter = x := by simpa using List.find?_some hb
    obtain ⟨⟨s, -, -, hrest⟩, ⟨-, hrank⟩, hty⟩ := premises_term h.at_.setting.premises hn
    rw [hna] at hrest hrank
    simp only [Typed, hna] at hty
    obtain ⟨-, -, callee, hcallee, hargs, -⟩ := hrest
    obtain ⟨-, callee2, hcallee2, hrank2⟩ := hrank
    obtain ⟨-, -, callee3, hcallee3, -, hty3⟩ := hty
    rw [hd', h.defined] at hcallee hcallee2 hcallee3
    have e1 := Option.some.inj hcallee
    have e2 := Option.some.inj hcallee2
    have e3 := Option.some.inj hcallee3
    subst e1 e2 e3
    obtain ⟨⟨m, hm, hms⟩, -⟩ := hargs b hbm
    obtain ⟨q, own, hq, hown, hrb⟩ := hrank2 b hbm
    obtain ⟨q', hq', hT⟩ := hty3 b hbm
    rw [hbx, h.declared] at hq hq'
    have e4 := Option.some.inj hq
    have e5 := Option.some.inj hq'
    subst e4 e5
    rw [h.own, h.at_.nodeAt] at hown
    have e6 := Option.some.inj hown
    subst e6
    obtain ⟨f', n', hf', hn', hsc'⟩ := hv
    rw [hn] at hn'
    have e7 := Option.some.inj hn'
    subst e7
    exact ⟨⟨f', m, hf', hm, hsc'.trans hms.symm⟩, rank_lt hrb, hT⟩

/-- 7.8: the value that the request gives. -/
theorem provided_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter) :
    evaluation.provided request frame x ⦃ r =>
      r.map val = (Rules.provided request frame x).map Rules.given ∧
      ∀ v, r = some v → ValueIs plan.program t.frames.val v parameter.declared ⦄ := by
  unfold evaluation.provided Rules.provided
  cases hp : frame.part with
  | none => simp
  | some n =>
    obtain ⟨q, owner, hq, ho, hod, hoa⟩ := h.at_.frameOk.part n hp
    obtain ⟨hql, hqe⟩ := List.getElem?_eq_some_iff.mp hq
    have hfit := h.at_.setting.owners.fits n.val q owner hq ho
    have hfit2 := hfit.2
    rw [hod] at hfit2
    simp only [definitionOf] at hfit2
    obtain ⟨def', hdef', hlen, hvals⟩ := hfit2
    rw [h.defined] at hdef'
    have e1 := Option.some.inj hdef'
    subst e1
    have hxl : x.val < q.values.val.length := by
      rw [hlen]; exact (List.getElem?_eq_some_iff.mp h.declared).1
    simp only
    step as ⟨q', hq'⟩
    rw [hqe] at hq'
    subst hq'
    step as ⟨o, hoe⟩
    have hoe' : q'.values.val[x.val]? = some o := by rw [List.getElem?_eq_getElem hxl, hoe]
    unfold evaluation.given_value
    cases o with
    | none => simp [hq, hoe']
    | some g =>
      simp only
      obtain ⟨-, hshape⟩ := hvals x parameter g h.declared hoe'
      have hg := given_spec g hshape plan.program t.frames.val
      step with hg as ⟨v, hv, hve⟩
      refine ⟨by simp [hq, hoe', hve], ?_⟩
      intro v' hv'
      injection hv' with hv'
      exact hv' ▸ hv

/-- 7.8: the cases. -/
theorem source_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter) :
    evaluation.source plan.program request frame
      (parameter.default.map (fun t => ⟨place.frame, t⟩)) x ⦃ r =>
        SourceOk plan request t place frame node x parameter r ⦄ := by
  unfold evaluation.source
  obtain ⟨hps, ⟨-, hdT, -⟩, -, hdR, -, hfs, -⟩ := h.facts
  have ha := argument_spec h
  step with ha as ⟨o, ho, hov⟩
  cases o with
  | some pl =>
    obtain ⟨h1, h2, h3⟩ := hov pl rfl
    simp only [spec_ok]
    refine ⟨h1, h2, h3, fun α => ?_⟩
    unfold Rules.raw
    rw [← ho]
  | none =>
    simp only
    unfold evaluation.unbound
    have hp := provided_spec h
    step with hp as ⟨o2, ho2, ho2v⟩
    cases o2 with
    | some v =>
      simp only [spec_ok]
      refine ⟨ho2v v rfl, fun α => ?_⟩
      unfold Rules.raw
      rw [← ho]
      simp only [Option.map_some] at ho2
      obtain ⟨g, hg, hge⟩ := Option.map_eq_some_iff.mp ho2.symm
      simp only [hg, hge]
    | none =>
      simp only [Option.map_none] at ho2
      have hnone : Rules.provided request frame x = none := by
        cases hg : Rules.provided request frame x with
        | none => rfl
        | some g => rw [hg] at ho2; simp at ho2
      simp only
      cases hdef : parameter.default with
      | none =>
        simp only [Option.map_none, spec_ok]
        intro α
        unfold Rules.raw
        rw [← ho]
        simp only [hnone, hdef]
      | some e =>
        simp only [Option.map_some, spec_ok]
        obtain ⟨n, hn, hns⟩ := hps.2.1 e hdef
        refine ⟨⟨frame, n, h.at_.frameAt, hn, hfs.trans hns.symm⟩, rank_lt (hdR e hdef),
          hdT e hdef, fun α => ?_⟩
        unfold Rules.raw
        rw [← ho]
        simp only [hnone, hdef]

end Lemma.Proofs
