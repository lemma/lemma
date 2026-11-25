import Proofs.Parameters
import Proofs.Stricts

/-! Refinement of the value of a parameter (`CORE.md` 7.8). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table evaluation.walks evaluation.choices evaluation evaluation.steps evaluation.rules evaluation.parameters evaluation.elements evaluation.quantities evaluation.machine Specification

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner} {pending : List Place}
  {t : evaluation.table.Table} {place : Place} {frame : Frame} {node : Node} {state : State}
  {d x : Usize} {definition : Definition} {parameter : Parameter} {scope : Scope}

/-! ## The functions -/

/-- 10.2: the outcome of the checks of a value. -/
theorem refined_outcome_spec {U : Universe} (hU : U.card ≤ Usize.max) {xs : List Outcome}
    {s : evaluation.analyses.Strict} (hxs : Stricts U xs s) (hwf : ∀ a ∈ xs, Wf U a) (v : Value) :
    evaluation.parameters.refined_outcome s (.Value v) ⦃ o => Wf U o ∧
      (o = .Value v ∨ ∀ w, o ≠ .Value w) ∧
      out o = strict (xs.map out) (fun _ => .value (val v)) ⦄ := by
  classical
  unfold evaluation.parameters.refined_outcome
  have h := hxs.state
  have hv := h.veto
  unfold strict
  rw [← hv]
  cases hs : s.veto with
  | some m =>
    simp only [spec_ok]
    exact ⟨wf_veto _ _, .inr (by simp), rfl⟩
  | none =>
    simp only
    unfold evaluation.parameters.refined_unvetoed
    step as ⟨b, hb⟩
    have hbe : b = true ↔ s.runs.val = [] := by rw [hb]; simp
    by_cases hr : b = true
    · rw [ite_eq_left hr, ite_eq_right (h.runs.empty.mp (hbe.mp hr))]
      simp only [spec_ok]
      exact ⟨wf_value _ _, .inl trivial, rfl⟩
    · have hne : s.runs.val ≠ [] := fun hx => hr (hbe.mpr hx)
      have hw : ∃ o ∈ xs.map out, o.IsWaiting := by
        by_contra hc
        exact hne (h.runs.empty.mpr hc)
      rw [ite_eq_right hr, ite_eq_left hw]
      have hset := set_of_out hU h.runs hne fun N hN => by
        obtain ⟨a, ha, hao⟩ := List.mem_map.mp hN
        exact wf_waits (hwf a ha) hao
      step with hset as ⟨ns, hnw, hnn⟩
      exact ⟨hnw, .inr (by simp), by rw [out, hnn]⟩

/-- What a parameter is before its predicates, and what the rules say of it. -/
structure RawOk (plan : Plan) (request : Request) (t : evaluation.table.Table) (place : Place) (frame : Frame)
    (x : Usize) (parameter : Parameter) (r : evaluation.parameters.Raw) : Prop where
  wf : Wf (needsOf plan.program t.frames.val) r.outcome
  typed : OutcomeIs plan.program t.frames.val (rawKey plan.program parameter frame place) r.outcome
    parameter.declared
  short : r.reads.val.length ≤ 1
  reads : ∃ places, Reads t.entries.val r.reads.val places ∧ ∀ α, Agree t.entries.val α →
    Specification.raw plan.program request α frame parameter place x =
      ⟨out r.outcome, places, r.provided⟩

/-- A value before the predicates is a value of the place. -/
theorem RawOk.value
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x) {r : evaluation.parameters.Raw}
    (hr : RawOk plan request t place frame x parameter r) :
    OutcomeIs plan.program t.frames.val (keyAt plan.program t.frames.val place) r.outcome
      node.ty :=
  hr.typed.lift (fun _ hx => hx.atMost (h.key ht)) h.fits (.inr (h.key ht).1)

theorem unrefined_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x)
    {r : evaluation.parameters.Raw} (hr : RawOk plan request t place frame x parameter r)
    (hno : (∀ v, r.outcome ≠ .Value v) ∨ parameter.predicates.val = []) :
    evaluation.parameters.unrefined r ⦃ s => StepOk plan request t place node state s ⦄ := by
  unfold evaluation.parameters.unrefined
  simp only [spec_ok]
  obtain ⟨places, hrd, hα⟩ := hr.reads
  refine ⟨hr.wf, hr.value h ht, places, hrd, fun α ha => ?_⟩
  rw [ht]
  refine ⟨frame, definition, parameter, h.at_.frameAt, h.definitionAt,
    h.declared, ?_⟩
  simp only [hα α ha]
  left
  refine ⟨hno.imp_left fun hv v hv' => ?_, trivial, trivial⟩
  cases ho : r.outcome with
  | Value w => exact hv w ho
  | Veto w => simp [out, ho] at hv'
  | Waits ns => simp [out, ho] at hv'

/-- What a predicate of a place refuses is in the set of the table. -/
theorem refused_need
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    {k : Usize} {v : Val} (hk : IsPredicate t.frames.val k place parameter.scope v)
    {c : Predicate} (hc : c ∈ parameter.predicates.val) :
    (⟨place, .Refused c.message⟩ : Need) ∈ needsOf plan.program t.frames.val := by
  obtain ⟨f, -, hf, -, hs, -, ho, -⟩ := hk
  obtain ⟨-, -, -, hsc, -⟩ := h.scoped
  refine needsOf_refused hf ho (d := d) (x := x) ?_ ?_ hs.symm hc
  · rw [scopeAt, hs]
    exact hsc
  · simp [scopeParameter, h.defined, h.declared]

/-- The predicates that a walk over their conditions has read, when it has ended, are those up to
the first whose check is a veto. -/
theorem checks_read {es : List Entry} {k : Usize} {cs : List Predicate} {provided : Bool} {w : Walk}
    (hw : WalkAt (.Checks provided) es (cs.map fun c => ⟨k, c.condition⟩) w)
    (hend : w.reads.val.length = cs.length ∨ w.stopped = true) {α : Analyses} (hα : Agree es α)
    (place : Place) :
    readUntil (fun c : Predicate => (check (refusal place provided c.message)
      (α ⟨k, c.condition⟩)).IsVeto) cs = cs.take w.reads.val.length := by
  conv_lhs => rw [← List.take_append_drop w.reads.val.length cs]
  simp only [← stopsAt_checks]
  apply readUntil_prefix
  · intro c hc
    refine hw.places hα ⟨k, c.condition⟩ ?_
    rw [← List.map_take, ← List.map_dropLast]
    exact List.mem_map_of_mem hc
  · rcases hend with hl | hs
    · left; rw [hl, List.drop_length]
    · right
      obtain ⟨a, ha, hstop⟩ := hw.stopped.mp hs
      rw [← hw.agree α hα, ← List.map_take, List.map_map] at ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      exact ⟨c, hc, hstop⟩

/-- The outcomes of the checks of the predicates that a walk over their conditions has read. -/
theorem checksOf_out {es : List Entry} {k : Usize} {cs : List Predicate} {provided : Bool} {w : Walk}
    (hw : WalkAt (.Checks provided) es (cs.map fun c => ⟨k, c.condition⟩) w) {α : Analyses}
    (hα : Agree es α) (place : Place) :
    (checksOf es w.reads.val cs place provided).map out =
      (cs.take w.reads.val.length).map fun c =>
        check (refusal place provided c.message) (α ⟨k, c.condition⟩) := by
  have hl : (outcomesOf es w.reads.val).length = w.reads.val.length := by simp [outcomesOf]
  have hle : w.reads.val.length ≤ cs.length := by simpa using hw.le
  have he : (checksOf es w.reads.val cs place provided).map out =
      (outsOf es w.reads.val).zipWith (fun a (c : Predicate) =>
        check (refusal place provided c.message) a) (cs.take w.reads.val.length) := by
    unfold checksOf
    rw [List.zipWith_eq_zipWith_take_min, hl, Nat.min_eq_left hle, ← hl, List.take_length,
      List.map_zipWith, ← outcomesOf_out hw.inRange, List.zipWith_map_left]
    simp only [checkA_out, refusalA_out]
  rw [he, ← hw.agree α hα, ← List.map_take, List.map_map, List.zipWith_map_left, List.zipWith_self]
  rfl

theorem conclude_checks_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x)
    {r : evaluation.parameters.Raw} (hr : RawOk plan request t place frame x parameter r) {v : Value}
    (hv : r.outcome = .Value v) {k : Usize}
    (hk : IsPredicate t.frames.val k place parameter.scope (val v))
    (hne : parameter.predicates.val ≠ []) {w : Walk}
    (hw : WalkAt (.Checks r.provided) t.entries.val
      (parameter.predicates.val.map fun c => ⟨k, c.condition⟩) w)
    (hend : w.reads.val.length = parameter.predicates.val.length ∨ w.stopped = true) :
    evaluation.parameters.conclude_checks t (alloc.vec.Vec.deref parameter.predicates) place r
      (alloc.vec.Vec.deref w.reads) ⦃ c =>
        StepOk plan request t place node state (.Done c) ⦄ := by
  unfold evaluation.parameters.conclude_checks
  have hok := h.at_.ok
  have hcard := hok.card h.at_.setting
  have hlen : w.reads.val.length ≤ parameter.predicates.val.length := by simpa using hw.le
  have hca := check_all_spec _ hcard (alloc.vec.Vec.deref t.entries)
    (alloc.vec.Vec.deref w.reads) (alloc.vec.Vec.deref parameter.predicates) place r.provided
    (by simpa using hlen) (by simpa using hw.inRange) (by simpa using hok.wf)
    (fun _ c hc => refused_need h hk (by simpa using hc))
  step with hca as ⟨s, hst⟩
  rw [deref_val, deref_val, deref_val] at hst
  rw [hv]
  have hwf : ∀ a ∈ checksOf t.entries.val w.reads.val parameter.predicates.val place r.provided,
      Wf (needsOf plan.program t.frames.val) a := by
    intro a ha
    unfold checksOf at ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [List.getElem_zipWith]
    exact checkA_wf (refusalA_wf fun _ => refused_need h hk (List.getElem_mem _))
      (outcomes_wf hok hw.inRange _ (List.getElem_mem _))
  have hro := refined_outcome_spec hcard hst hwf v
  step with hro as ⟨o, how, hoc, hoe⟩
  have hsmall := h.at_.setting.size.parameters definition (List.mem_of_getElem? h.defined)
  have hpl := hsmall.2.2 parameter (List.mem_of_getElem? h.declared)
  have hshort := hr.short
  have har := append_reads_spec r.reads (alloc.vec.Vec.deref w.reads)
    (by rw [deref_val]; scalar_tac)
  step with har as ⟨rs, hrs⟩
  rw [deref_val] at hrs
  obtain ⟨places, hrd, hα⟩ := hr.reads
  refine ⟨how, ?_, _, hrs ▸ hrd.append hw.reads, fun α ha => ?_⟩
  · rcases hoc with ho | ho
    · rw [ho, ← hv]
      exact hr.value h ht
    · exact fun w hw => absurd hw (ho w)
  · rw [ht]
    refine ⟨frame, definition, parameter, h.at_.frameAt, h.definitionAt, h.declared, ?_⟩
    simp only [hα α ha]
    right
    have hread := checks_read hw hend ha place
    refine ⟨val v, k, by simp [out, hv], hne, hk, ?_, ?_⟩
    · rw [hoe, checksOf_out hw ha place, ← hread, ← readUntil_map, strict_readUntil]
    · rw [hread, List.map_take]

/-- The outcome of a value that is read is the value. -/
theorem raw_value {r : evaluation.parameters.Raw} (hr : RawOk plan request t place frame x parameter r)
    {v : Value} (hv : r.outcome = .Value v) :
    ∀ α, Agree t.entries.val α →
      (Specification.raw plan.program request α frame parameter place x).outcome =
        .value (val v) := by
  intro α hα
  obtain ⟨places, -, h⟩ := hr.reads
  rw [h α hα]
  simp [out, hv]

/-- The frame for the predicates of a parameter is made once. -/
theorem predicate_once {p : Program} {frames : List Frame} (h : FrameTree p request frames)
    {k k' : Usize} {scope : Usize} {v v' : Val} (hk : IsPredicate frames k place scope v)
    (hk' : IsPredicate frames k' place scope v') : k = k' := by
  obtain ⟨f, -, hf, -, hs, -, ho, -⟩ := hk
  obtain ⟨f', -, hf', -, hs', -, ho', -⟩ := hk'
  exact UScalar.eq_of_val_eq (h.once _ _ f f' hf hf' (hs.trans hs'.symm) (ho.trans ho'.symm))

/-- A parameter whose predicates are read reads what the walk over them does. -/
theorem checks_needs
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x)
    {r : evaluation.parameters.Raw} (hr : RawOk plan request t place frame x parameter r) {v : Value}
    (hv : r.outcome = .Value v) {k : Usize} (hne : parameter.predicates.val ≠ [])
    (hk : IsPredicate t.frames.val k place parameter.scope (val v)) {pl : Place}
    (hn : WalkNeeds (.Checks r.provided) t.entries.val
      (parameter.predicates.val.map fun c => ⟨k, c.condition⟩) pl) :
    TermNeeds plan request t place node.term pl := by
  intro more α a reads htree hα hrule
  rw [ht] at hrule
  obtain ⟨frame', definition', parameter', r1, r2, r3, hcase⟩ := hrule
  obtain rfl := Option.some.inj (r1.symm.trans (get_extend more h.at_.frameAt))
  obtain rfl := Option.some.inj (r2.symm.trans (definitionAt_extend more h.definitionAt))
  obtain rfl := Option.some.inj (r3.symm.trans h.declared)
  have hval := raw_value hr hv α hα
  rcases hcase with ⟨hno | hno, -⟩ | ⟨w, k', hw, -, hk', -, rfl⟩
  · exact absurd hval (hno _)
  · exact absurd hno hne
  · obtain rfl := predicate_once htree (predicate_extend more hk) hk'
    have hprov : (Specification.raw plan.program request α frame' parameter' place x).provided =
        r.provided := by
      obtain ⟨places, -, hr'⟩ := hr.reads
      rw [hr' α hα]
    refine List.mem_append_right _ ?_
    have hb := hn α hα
    unfold walkReads at hb
    rw [readUntil_map] at hb
    obtain ⟨c, hc, hcp⟩ := List.mem_map.mp hb
    refine List.mem_map.mpr ⟨c, ?_, hcp⟩
    rw [hprov]
    have hstops : (fun c : Predicate => StopsAt (.Checks r.provided) (α ⟨k, c.condition⟩)) =
        fun c => (check (refusal place r.provided c.message) (α ⟨k, c.condition⟩)).IsVeto := by
      funext c
      exact propext (stopsAt_checks place r.provided c.message _)
    rw [← hstops]
    exact hc

/-- A parameter reads its source. -/
theorem source_needs
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x) {s : Source}
    (hs : SourceOk plan request t place frame x parameter s) :
    TermNeeds plan request t place node.term s.place := by
  intro more α a reads _ _ hrule
  rw [ht] at hrule
  obtain ⟨frame', definition', parameter', r1, r2, r3, hcase⟩ := hrule
  obtain rfl := Option.some.inj (r1.symm.trans (get_extend more h.at_.frameAt))
  obtain rfl := Option.some.inj (r2.symm.trans (definitionAt_extend more h.definitionAt))
  obtain rfl := Option.some.inj (r3.symm.trans h.declared)
  rw [hs.raw α] at hcase
  rcases hcase with ⟨-, -, rfl⟩ | ⟨-, -, -, -, -, -, rfl⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_self

theorem check_predicates_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x)
    {r : evaluation.parameters.Raw} (hr : RawOk plan request t place frame x parameter r) {v : Value}
    (hv : r.outcome = .Value v) {ref : Refining}
    (hst : StateOk plan.program request t.frames.val t.entries.val place node (.Refining ref)) :
    evaluation.parameters.check_predicates plan.layout t (alloc.vec.Vec.deref parameter.predicates) place r ref
      ⦃ s => StepOk plan request t place node (.Refining ref) s ⦄ := by
  unfold evaluation.parameters.check_predicates
  obtain ⟨-, -, -, -, -, hcs, -⟩ := h.scoped
  obtain ⟨-, -, hbelow⟩ := h.ranked ht
  -- the state
  obtain ⟨x', hx', hat⟩ := hst
  rw [ht] at hx'
  injection hx' with hx'
  subst hx'
  obtain ⟨fr, df, pm, w, e1, e2, e3, hne, hval, hk, hw⟩ := hat.at_
  rw [h.at_.frameAt] at e1
  have g1 := Option.some.inj e1
  subst g1
  rw [h.definitionAt] at e2
  have g2 := Option.some.inj e2
  subst g2
  rw [h.declared] at e3
  have g3 := Option.some.inj e3
  subst g3
  have hw' : w = val v := by
    have a1 := hval _ (h.at_.ok.agree)
    have a2 := raw_value hr hv _ (h.at_.ok.agree)
    rw [a1] at a2
    injection a2
  subst hw'
  have hvalid : ∀ pl ∈ parameter.predicates.val.map fun c => (⟨ref.frame, c.condition⟩ : Place),
      Valid plan.program t.frames.val pl ∧ (keyAt plan.program t.frames.val pl).Below
        (keyAt plan.program t.frames.val place) := by
    intro pl hpl
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hpl
    obtain ⟨n, hn, hns, -⟩ := hcs c hcm
    obtain ⟨f, inst, hf, hg, hfs, hfi, hfo, -⟩ := hk
    have hi : f.instance = frame.instance := by
      rw [hfi]
      exact (UScalar.eq_of_val_eq h.instance').symm
    refine ⟨⟨f, n, hf, hn, hfs.trans hns.symm⟩, (h.at_.below hf hi ?_ (hbelow c hcm)).1⟩
    obtain ⟨_, hfk⟩ := h.at_.ok.made.each _ _ hf
    obtain ⟨caller, hc, hd⟩ := hfk.deep.predicate place hfo
    rw [h.at_.frameAt] at hc
    cases hc
    rw [hd]
  have hprov : isProvided plan.program request frame place x = r.provided := by
    obtain ⟨places, -, hr'⟩ := hr.reads
    rw [← raw_isProvided plan.program request (analysisAt t.entries.val) frame parameter place x,
      hr' _ h.at_.ok.agree]
  rw [hprov] at hw
  have hro := walk_operands_spec h.at_.setting h.at_.ok
    (AreOperands.conditions ref.frame (alloc.vec.Vec.deref parameter.predicates))
    (by rw [deref_val]; exact fun pl hpl => (hvalid pl hpl).1) (by rw [deref_val]; exact hw)
  step with hro as ⟨q, hwk⟩
  obtain ⟨hq, hn⟩ := hwk
  rw [deref_val] at hq hn
  cases hneed : q.need with
  | some pl =>
    rw [hneed] at hn
    obtain ⟨hm, habs, hnd⟩ := hn
    obtain ⟨h1, h2⟩ := hvalid pl hm
    simp only [spec_ok]
    refine ⟨h1, h2, habs, ⟨x, ht, ⟨frame, definition, parameter, val v, h.at_.frameAt,
      h.definitionAt, h.declared, hne, hval, hk, hprov ▸ hq⟩⟩, rfl,
      checks_needs h ht hr hv hne hk hnd⟩
  | none =>
    rw [hneed] at hn
    simp only at hn ⊢
    have hcc := conclude_checks_spec (state := .Refining ref) h ht hr hv hk hne hq
      (by simpa using hn)
    step with hcc as ⟨c, hcst⟩
    exact hcst

theorem refine_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x)
    {r : evaluation.parameters.Raw} (hr : RawOk plan request t place frame x parameter r)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.parameters.refine plan.layout t parameter place r state ⦃ s =>
      StepOk plan request t place node state s ⦄ := by
  unfold evaluation.parameters.refine
  step as ⟨b, hb⟩
  split_ifs with hc
  · exact unrefined_spec h ht hr (.inr (by simpa [hb] using hc))
  · have hne : parameter.predicates.val ≠ [] := by
      intro he
      apply hc
      rw [hb]
      simp [he]
    unfold evaluation.parameters.refine_outcome
    cases ho : r.outcome with
    | Veto w =>
      exact unrefined_spec h ht hr (.inl fun v hv => by rw [ho] at hv; simp at hv)
    | Waits ns =>
      exact unrefined_spec h ht hr (.inl fun v hv => by rw [ho] at hv; simp at hv)
    | Value v =>
      simp only
      step as ⟨v', hv'⟩
      subst hv'
      unfold evaluation.parameters.refine_value
      cases state with
      | Start =>
        simp only [spec_ok]
        exact ⟨rfl, x, d, frame, definition, parameter, ht, h.at_.frameAt, h.atScope, h.defined,
          h.declared, h.own ht, rfl, hne, hr.typed _ ho, raw_value hr ho⟩
      | Refining ref =>
        simp only
        exact check_predicates_spec h ht hr ho hst
      | Walk w =>
        obtain ⟨mode, terms, hw, -⟩ := hst
        simp [ht, walkOf] at hw
      | Choice c =>
        obtain ⟨d, bs, hc, -⟩ := hst
        simp [ht] at hc
      | Elements s =>
        obtain ⟨each, ts, ks, he, -⟩ := hst
        simp [ht] at he
      | Headed w =>
        obtain ⟨ps, hh, -⟩ := hst
        simp [ht, HeadedAt] at hh

/-- A parameter that is refined has read its source. -/
theorem refining_read
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x) {s : Source}
    (hs : SourceOk plan request t place frame x parameter s) (habs : Absent plan t s.place)
    {ref : Refining} (hst : StateOk plan.program request t.frames.val t.entries.val place node
      (.Refining ref)) : False := by
  classical
  obtain ⟨x', hx', hat⟩ := hst
  rw [ht] at hx'
  injection hx' with hx'
  subst hx'
  obtain ⟨fr, df, pm, w, e1, e2, e3, -, hval, -⟩ := hat.at_
  rw [h.at_.frameAt] at e1
  obtain rfl := Option.some.inj e1
  rw [h.definitionAt] at e2
  obtain rfl := Option.some.inj e2
  rw [h.declared] at e3
  obtain rfl := Option.some.inj e3
  -- two analyses that agree and differ at the source
  have hno : ∀ e ∈ t.entries.val, e.place ≠ s.place := by
    intro e he hep
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨u, -, hu⟩ := h.at_.ok.slot i _ (List.getElem?_eq_getElem hi)
    rw [hep, habs] at hu
    simp at hu
  have hagree : Agree t.entries.val
      (Function.update (analysisAt t.entries.val) s.place (.waits ∅)) := by
    intro e he
    rw [Function.update_of_ne (hno e he)]
    exact h.at_.ok.agree e he
  have := hval _ hagree
  rw [hs.raw] at this
  simp at this

/-- The entry of a veto term has no value. -/
theorem entry_veto (hok : TableIs plan request pending t) {e : Entry} (he : e ∈ t.entries.val)
    (hv : IsVeto plan.program e.place.term) {key : Key} {T : Ty} :
    OutcomeIs plan.program t.frames.val key e.outcome T := by
  obtain ⟨n, m, hn, hnt⟩ := hv
  obtain ⟨n', hn', places, -, hrule⟩ := hok.ruled e he
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  have hr := hrule _ hok.agree
  simp only [hnt, Rule] at hr
  intro v hv
  have := hr.1
  simp [out, hv] at this

theorem refine_term_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x) {s : Source}
    (hs : SourceOk plan request t place frame x parameter s)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.parameters.refine_term plan.layout t parameter place s state ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.parameters.refine_term
  have hfind := find_spec h.at_.setting h.at_.ok hs.valid
  step with hfind as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨hs.valid, h.source ht hs, ho, trivial, ?_, source_needs h ht hs⟩
    cases state with
    | Start => rfl
    | Walk _ => rfl
    | Choice _ => rfl
    | Refining ref => exact (refining_read h ht hs ho hst).elim
    | Elements s =>
      obtain ⟨each, ts, ks, he, -⟩ := hst
      simp [ht] at he
    | Headed _ => rfl
  | some u =>
    obtain ⟨e, he, hep⟩ := ho
    have hmem := List.mem_of_getElem? he
    simp only
    have hix := index_entry he
    step with hix as ⟨e', he'⟩
    subst he'
    step as ⟨a, ha⟩
    subst ha
    unfold math.vectors.pushed
    have hroom : (alloc.vec.Vec.new Usize).length < Usize.max := by simp; scalar_tac
    step as ⟨rs, hrs⟩
    refine refine_spec h ht ⟨h.at_.ok.wf e' hmem, ?_, ?_, [s.place], ?_,
      fun α hag => ?_⟩ hst
    · rcases hs.typed with hT | hV
      · exact entry_typed h.at_.ok hmem (hep ▸ hT) (hep ▸ hs.belowRaw) (hep ▸ hs.same)
      · exact entry_veto h.at_.ok hmem (hep ▸ hV)
    · simp [hrs]
    · have := (Reads.nil t.entries.val).push he
      rw [hep] at this
      simpa [hrs] using this
    · rw [hs.raw α, ← hep, hag e' hmem]

/-- 7.8, 10.3: the place of a parameter. -/
theorem parameter_spec (h : At plan request owners pending t place frame node scope) {x : Usize}
    (ht : node.term = .Parameter x)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.parameters.parameter plan request t place x state ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  obtain ⟨d, definition, parameter, hp⟩ := at_parameter h (.inl ht)
  unfold evaluation.parameters.parameter
  have hd := definition_at_spec (plan := plan) hp.at_.frameAt hp.atScope
  step with hd as ⟨d', hd'⟩
  subst hd'
  have hpo := parameter_of_spec hp
  step with hpo as ⟨q, hq⟩
  subst hq
  have hsrc := source_spec hp ht
  step with hsrc as ⟨src, hs⟩
  exact refine_term_spec hp ht hs hst

end Lemma.Proofs
