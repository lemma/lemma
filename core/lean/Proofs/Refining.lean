import Proofs.Parameters
import Proofs.Stricts

/-! Refinement of the value of a parameter (`CORE.md` 7.8). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables walks choices evaluation Specification

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table} {place : Place} {frame : Frame} {node : Node} {state : State}
  {d x : Usize} {definition : Definition} {parameter : Parameter} {scope : Scope}

/-! ## Checks as operands -/

theorem refusal_hard (pl : Place) (b : Bool) (m : Usize) (K A : Set Place) :
    (⟨.veto (refusal pl b m), K, A⟩ : Reading).hard = some (refusal pl b m) := by
  cases b <;> rfl

theorem check_hard (pl : Place) (b : Bool) (m : Usize) (a : Reading) :
    (check (refusal pl b m) a).Hard ↔ a.Hard ∨ a.Absorbs false := by
  unfold Specification.check Reading.Absorbs
  by_cases h : a.outcome = .value (.boolean false)
  · rw [ite_eq_left h]
    simp [Reading.Hard, refusal_hard, h]
  · rw [ite_eq_right h]
    simp [h]

theorem check_definitive (pl : Place) (b : Bool) (m : Usize) (a : Reading) :
    (check (refusal pl b m) a).Definitive ↔ a.Settled ∧ (a.Hard ∨ a.Absorbs false) := by
  have hh := check_hard pl b m a
  unfold Reading.Definitive
  rw [show ((check (refusal pl b m) a).hard ≠ none) = (check (refusal pl b m) a).Hard from rfl, hh]
  have : (check (refusal pl b m) a).Settled ↔ a.Settled := by
    unfold Specification.check
    split_ifs <;> rfl
  rw [this]

/-- The checks of predicates, from the readings of their conditions. -/
noncomputable def checksIn (pl : Place) (b : Bool) (ops : List Reading) (cs : List Predicate) :
    List Reading :=
  ops.zipWith (fun a (c : Predicate) => check (refusal pl b c.message) a) cs

theorem checks_read (pl : Place) (b : Bool) : ∀ (ops : List Reading) (cs : List Predicate),
    ops.length = cs.length → readUntil Reading.Definitive (checksIn pl b ops cs) =
      checksIn pl b (readUntil (StopsAt .Checks) ops) cs := by
  intro ops
  induction ops with
  | nil => intro cs _; cases cs <;> rfl
  | cons a ops ih =>
    intro cs hl
    cases cs with
    | nil => simp at hl
    | cons c cs =>
      simp only [checksIn, List.zipWith_cons_cons, readUntil] at ih ⊢
      by_cases h : a.Settled ∧ (a.Hard ∨ a.Absorbs false)
      · have h1 : (check (refusal pl b c.message) a).Definitive :=
          (check_definitive pl b c.message a).mpr h
        have h2 : StopsAt .Checks a := h
        rw [ite_eq_left h1, ite_eq_left h2]
        simp
      · have h1 : ¬ (check (refusal pl b c.message) a).Definitive :=
          fun hx => h ((check_definitive pl b c.message a).mp hx)
        have h2 : ¬ StopsAt .Checks a := h
        rw [ite_eq_right h1, ite_eq_right h2, List.zipWith_cons_cons,
          ih cs (by simpa using hl)]

theorem checks_demand (pl : Place) (b : Bool) : ∀ (ops : List Reading) (cs : List Predicate),
    ops.length ≤ cs.length → demandUntil Reading.Hard (checksIn pl b ops cs) =
      demandUntil (EndsAt .Checks) ops := by
  intro ops
  induction ops with
  | nil => intro cs _; cases cs <;> rfl
  | cons a ops ih =>
    intro cs hl
    cases cs with
    | nil => simp at hl
    | cons c cs =>
      simp only [checksIn, List.zipWith_cons_cons, demandUntil] at ih ⊢
      have hl' : ops.length ≤ cs.length := by simpa using hl
      by_cases h : a.Hard ∨ a.Absorbs false
      · have h1 : (check (refusal pl b c.message) a).Hard := (check_hard pl b c.message a).mpr h
        have h2 : EndsAt .Checks a := h
        rw [ite_eq_left h1, ite_eq_left h2]
        congr 1
        rw [List.map_const', List.map_const', List.length_zipWith, Nat.min_eq_left hl']
      · have h1 : ¬ (check (refusal pl b c.message) a).Hard :=
          fun hx => h ((check_hard pl b c.message a).mp hx)
        have h2 : ¬ EndsAt .Checks a := h
        rw [ite_eq_right h1, ite_eq_right h2, ih cs hl']

/-! ## The functions -/

/-- 10.2: the analysis of the checks of a value. -/
theorem checks_analysis_spec {U : Universe} {xs : List Analysis} {s : analyses.Strict}
    (hxs : Stricts U xs s) (v : Value)
    (hread : readUntil Reading.Definitive (xs.map reading) = xs.map reading) :
    evaluation.checks_analysis s (.Value v) ⦃ a => Wf U a ∧
      ((∃ r, a.outcome = .Veto r) ∨ a.outcome = .Value v) ∧
      reading a = strict (xs.map reading) (fun _ => .value (val v)) ⦄ := by
  classical
  unfold evaluation.checks_analysis
  have h := hxs.state
  obtain ⟨hv1, hv2, hv3⟩ := strict_veto h (fun _ => .value (val v))
  have hout : evaluation.refined_outcome s.hard s.missing s.keys (.Value v) ⦃ o => WfOutcome U o ∧
      ((∃ r, o = .Veto r) ∨ o = .Value v) ∧ out o =
        strictOut (xs.map reading) (fun _ => .value (val v)) ⦄ := by
    unfold evaluation.refined_outcome
    cases hs : s.hard with
    | some r =>
      obtain ⟨h1, h2⟩ := hv1 r hs
      simp only [spec_ok]
      exact ⟨h1, .inl ⟨r, rfl⟩, by rw [h2]; rfl⟩
    | none =>
      simp only
      cases hmb : s.missing with
      | true =>
        obtain ⟨h1, h2⟩ := hv2 hs hmb
        simp only [ite_true, spec_ok]
        exact ⟨h1, .inl ⟨_, rfl⟩, by rw [h2]; rfl⟩
      | false =>
        obtain ⟨-, -, h2⟩ := hv3 hs hmb
        simp only [Bool.false_eq_true, ite_false, spec_ok]
        exact ⟨fun ks hk => by simp at hk, .inr trivial, by rw [h2]; rfl⟩
  step with hout as ⟨o, how, hoc, hoe⟩
  have hasked := strict_asked_spec h
  step with hasked as ⟨A, hA, hAe⟩
  have hana := analysis_spec U o s.«open» A how h.openB hA
  step with hana as ⟨a, ha, haw, hao⟩
  refine ⟨haw, hao ▸ hoc, ?_⟩
  rw [ha, hoe, h.openKeys, hAe, strict, hread]

/-- What a parameter is before its predicates, and what the rules say of it. -/
structure RawOk (plan : Plan) (request : Request) (t : tables.Table) (place : Place) (frame : Frame)
    (x : Usize) (parameter : Parameter) (r : evaluation.Raw) : Prop where
  wf : Wf (placesOf plan.program t.frames.val) r.analysis
  typed : OutcomeIs plan.program t.frames.val (rawKey parameter frame place) r.analysis.outcome
    parameter.declared
  short : r.reads.val.length ≤ 1
  reads : ∃ places, Reads t.entries.val r.reads.val places ∧ ∀ α, Agree t.entries.val α →
    Specification.raw plan.program request α frame parameter place x =
      ⟨reading r.analysis, places, r.provided⟩

/-- A value before the predicates is a value of the place. -/
theorem RawOk.value
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x) {r : evaluation.Raw}
    (hr : RawOk plan request t place frame x parameter r) :
    OutcomeIs plan.program t.frames.val (keyAt plan.program t.frames.val place) r.analysis.outcome
      node.ty :=
  hr.typed.lift (fun _ hx => hx.atMost (h.key ht)) h.fits (.inr (h.key ht).1)

theorem unrefined_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x)
    {r : evaluation.Raw} (hr : RawOk plan request t place frame x parameter r)
    (hno : (∀ v, r.analysis.outcome ≠ .Value v) ∨ parameter.predicates.val = []) :
    evaluation.unrefined r ⦃ s => StepOk plan request t place node state s ⦄ := by
  unfold evaluation.unrefined
  simp only [spec_ok]
  obtain ⟨places, hrd, hα⟩ := hr.reads
  refine ⟨hr.wf, hr.value h ht, places, hrd, fun α ha => ?_⟩
  rw [ht]
  refine ⟨frame, definition, parameter, h.at_.frameAt, h.definitionAt,
    h.declared, ?_⟩
  simp only [hα α ha]
  left
  refine ⟨hno.imp_left fun hv v hv' => ?_, trivial, trivial⟩
  cases ho : r.analysis.outcome with
  | Value w => exact hv w ho
  | Veto w => simp [reading, out, ho] at hv'

theorem conclude_checks_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x)
    {r : evaluation.Raw} (hr : RawOk plan request t place frame x parameter r) {v : Value}
    (hv : r.analysis.outcome = .Value v) {k : Usize}
    (hk : IsPredicate t.frames.val k place parameter.scope (val v))
    (hne : parameter.predicates.val ≠ []) {w : Walk}
    (hw : WalkAt .Checks t.entries.val
      (parameter.predicates.val.map fun c => ⟨k, c.condition⟩) w)
    (hend : w.reads.val.length = parameter.predicates.val.length ∨ w.stopped = true) :
    evaluation.conclude_checks t (alloc.vec.Vec.deref parameter.predicates) place r
      (alloc.vec.Vec.deref w.reads) ⦃ c =>
        StepOk plan request t place node state (.Done c) ⦄ := by
  unfold evaluation.conclude_checks
  have hok := h.at_.ok
  have hin := hw.inRange
  have hin' : InRange (alloc.vec.Vec.deref t.entries).val (alloc.vec.Vec.deref w.reads).val := by
    simpa using hin
  have hwf' : ∀ x ∈ (alloc.vec.Vec.deref t.entries).val,
      Wf (placesOf plan.program t.frames.val) x.analysis := by simpa using hok.wf
  have hlen : w.reads.val.length ≤ parameter.predicates.val.length := by simpa using hw.le
  have hca := check_all_spec _ hok.card (alloc.vec.Vec.deref t.entries)
    (alloc.vec.Vec.deref w.reads) (alloc.vec.Vec.deref parameter.predicates) place r.provided
    (by simpa using hlen) hin' hwf'
  step with hca as ⟨s, hst⟩
  rw [deref_val, deref_val, deref_val] at hst
  step as ⟨o, ho⟩
  subst ho
  rw [hv]
  -- the readings of the checks
  have hmap : (checksOf t.entries.val w.reads.val parameter.predicates.val place r.provided).map
      reading = checksIn place r.provided (readingsOf t.entries.val w.reads.val)
        parameter.predicates.val := by
    unfold checksOf checksIn
    rw [← analysesOf_reading hin, List.map_zipWith, List.zipWith_map_left]
    congr 1
    funext a c
    rw [checkA_reading, refusalA_why]
  have hrl : (readingsOf t.entries.val w.reads.val).length = w.reads.val.length := by
    simp [readingsOf]
  have hreadW := hw.readUntil
  have hread : readUntil Reading.Definitive
      ((checksOf t.entries.val w.reads.val parameter.predicates.val place r.provided).map reading) =
      (checksOf t.entries.val w.reads.val parameter.predicates.val place r.provided).map reading := by
    rw [hmap]
    have htake : checksIn place r.provided (readingsOf t.entries.val w.reads.val)
        parameter.predicates.val = checksIn place r.provided (readingsOf t.entries.val w.reads.val)
          (parameter.predicates.val.take w.reads.val.length) := by
      unfold checksIn
      conv_lhs => rw [List.zipWith_eq_zipWith_take_min, hrl, Nat.min_eq_left hlen, ← hrl,
        List.take_length, hrl]
    rw [htake, checks_read _ _ _ _ (by rw [hrl, List.length_take]; omega), hreadW]
  have hcs := checks_analysis_spec hst v hread
  step with hcs as ⟨a, haw, hao, har⟩
  have hdep := dependent_spec _ hok.card r.analysis a hr.wf haw
  step with hdep as ⟨b, hbw, hbo, hbr⟩
  have hsmall := h.at_.setting.size.parameters definition (List.mem_of_getElem? h.defined)
  have hpl := hsmall.2.2 parameter (List.mem_of_getElem? h.declared)
  have hshort := hr.short
  have har' := append_reads_spec r.reads (alloc.vec.Vec.deref w.reads)
    (by rw [deref_val]; scalar_tac)
  step with har' as ⟨rs, hrs⟩
  rw [deref_val] at hrs
  obtain ⟨places, hrd, hα⟩ := hr.reads
  have hend' : w.reads.val.length =
      (parameter.predicates.val.map fun c => (⟨k, c.condition⟩ : Place)).length ∨
      w.stopped = true := by simpa using hend
  obtain ⟨places', hrd', hended⟩ := hw.ended hend'
  refine ⟨hbw, ?_, places ++ places', ?_, fun α ha => ?_⟩
  · rw [hbo]
    rcases hao with ⟨q, hq⟩ | hq
    · rw [hq]; exact OutcomeIs.veto
    · rw [hq, ← hv]; exact hr.value h ht
  · simp only [hrs]
    exact hrd.append hrd'
  · obtain ⟨e1, e2⟩ := hended α ha
    rw [ht]
    refine ⟨frame, definition, parameter, h.at_.frameAt,
      h.definitionAt, h.declared, ?_⟩
    simp only [hα α ha]
    right
    refine ⟨val v, k, by simp [reading, out, hv], hne, hk, ?_, ?_⟩
    · have hchecks : parameter.predicates.val.map (fun c =>
          check (refusal place r.provided c.message) (α ⟨k, c.condition⟩)) =
          checksIn place r.provided ((parameter.predicates.val.map fun c =>
            (⟨k, c.condition⟩ : Place)).map α) parameter.predicates.val := by
        unfold checksIn
        rw [List.map_map, List.zipWith_map_left, List.zipWith_self]
        rfl
      have hlast : strict (parameter.predicates.val.map (fun c =>
          check (refusal place r.provided c.message) (α ⟨k, c.condition⟩)))
          (fun _ => .value (val v)) = strict (checksIn place r.provided
            (readingsOf t.entries.val w.reads.val) parameter.predicates.val)
            (fun _ => .value (val v)) := by
        unfold strict
        rw [hchecks, checks_read _ _ _ _ (by simp), e1, ← hmap, hread]
      rw [hbr, har, hmap, hlast]
    · have hdem : (parameter.predicates.val.map fun c => (⟨k, c.condition⟩ : Place)).zip
          (demandUntil Reading.Hard (readUntil Reading.Definitive
            (parameter.predicates.val.map fun c =>
              check (refusal place r.provided c.message) (α ⟨k, c.condition⟩)))) = places' := by
        rw [← e2, walkReads, e1]
        have hchecks : parameter.predicates.val.map (fun c =>
            check (refusal place r.provided c.message) (α ⟨k, c.condition⟩)) =
            checksIn place r.provided ((parameter.predicates.val.map fun c =>
              (⟨k, c.condition⟩ : Place)).map α) parameter.predicates.val := by
          unfold checksIn
          rw [List.map_map, List.zipWith_map_left, List.zipWith_self]
          rfl
        rw [hchecks, checks_read _ _ _ _ (by simp), e1,
          checks_demand _ _ _ _ (by rw [hrl]; exact hlen)]
      rw [hdem]

/-- The outcome of a value that is read is the value. -/
theorem raw_value {r : evaluation.Raw} (hr : RawOk plan request t place frame x parameter r)
    {v : Value} (hv : r.analysis.outcome = .Value v) :
    ∀ α, Agree t.entries.val α →
      (Specification.raw plan.program request α frame parameter place x).reading.outcome =
        .value (val v) := by
  intro α hα
  obtain ⟨places, -, h⟩ := hr.reads
  rw [h α hα]
  simp [reading, out, hv]

theorem readUntil_length (P : Reading → Prop) (ops : List Reading) :
    (readUntil P ops).length ≤ ops.length := by
  induction ops with
  | nil => exact le_refl _
  | cons a ops ih =>
    unfold Specification.readUntil
    split_ifs
    · simp
    · simpa using ih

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
    {r : evaluation.Raw} (hr : RawOk plan request t place frame x parameter r) {v : Value}
    (hv : r.analysis.outcome = .Value v) {k : Usize} (hne : parameter.predicates.val ≠ [])
    (hk : IsPredicate t.frames.val k place parameter.scope (val v)) {pl : Place}
    (hn : WalkNeeds .Checks t.entries.val
      (parameter.predicates.val.map fun c => ⟨k, c.condition⟩) pl) :
    Needs plan request t place node.term pl := by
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
    obtain ⟨b, hb⟩ := hn α hα
    refine ⟨b, List.mem_append_right _ ?_⟩
    have hchecks : parameter'.predicates.val.map (fun c => check (refusal place
        (Specification.raw plan.program request α frame' parameter' place x).provided c.message)
          (α ⟨k, c.condition⟩)) = checksIn place
        (Specification.raw plan.program request α frame' parameter' place x).provided
        ((parameter'.predicates.val.map fun c => (⟨k, c.condition⟩ : Place)).map α)
          parameter'.predicates.val := by
      unfold checksIn
      rw [List.map_map, List.zipWith_map_left, List.zipWith_self]
      rfl
    rw [hchecks, checks_read _ _ _ _ (by simp), checks_demand _ _ _ _
      ((readUntil_length _ _).trans (by simp))]
    exact hb

/-- A parameter reads its source. -/
theorem source_needs
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x) {s : Source}
    (hs : SourceOk plan request t place frame x parameter s) :
    Needs plan request t place node.term s.place := by
  intro more α a reads _ _ hrule
  rw [ht] at hrule
  obtain ⟨frame', definition', parameter', r1, r2, r3, hcase⟩ := hrule
  obtain rfl := Option.some.inj (r1.symm.trans (get_extend more h.at_.frameAt))
  obtain rfl := Option.some.inj (r2.symm.trans (definitionAt_extend more h.definitionAt))
  obtain rfl := Option.some.inj (r3.symm.trans h.declared)
  rw [hs.raw α] at hcase
  rcases hcase with ⟨-, -, rfl⟩ | ⟨-, -, -, -, -, -, rfl⟩
  · exact ⟨true, List.mem_cons_self⟩
  · exact ⟨true, List.mem_cons_self⟩

theorem check_predicates_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x)
    {r : evaluation.Raw} (hr : RawOk plan request t place frame x parameter r) {v : Value}
    (hv : r.analysis.outcome = .Value v) {ref : Refining}
    (hst : StateOk plan.program request t.frames.val t.entries.val place node (.Refining ref)) :
    evaluation.check_predicates plan.layout t (alloc.vec.Vec.deref parameter.predicates) place r ref
      ⦃ s => StepOk plan request t place node (.Refining ref) s ⦄ := by
  unfold evaluation.check_predicates
  obtain ⟨-, -, -, -, -, hcs⟩ := h.scoped
  obtain ⟨-, -, -, hbelow⟩ := h.ranked ht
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
    obtain ⟨⟨n, hn, hns, -⟩, -⟩ := hcs c hcm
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
      h.definitionAt, h.declared, hne, hval, hk, hq⟩⟩, rfl,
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
    {r : evaluation.Raw} (hr : RawOk plan request t place frame x parameter r)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.refine plan.layout t parameter place r state ⦃ s =>
      StepOk plan request t place node state s ⦄ := by
  unfold evaluation.refine
  step as ⟨b, hb⟩
  split_ifs with hc
  · exact unrefined_spec h ht hr (.inr (by simpa [hb] using hc))
  · have hne : parameter.predicates.val ≠ [] := by
      intro he
      apply hc
      rw [hb]
      simp [he]
    unfold evaluation.refine_outcome
    cases ho : r.analysis.outcome with
    | Veto w =>
      exact unrefined_spec h ht hr (.inl fun v hv => by rw [ho] at hv; simp at hv)
    | Value v =>
      simp only
      step as ⟨v', hv'⟩
      subst hv'
      unfold evaluation.refine_value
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
      (Function.update (analysisAt t.entries.val) s.place (fixed (.missing ∅))) := by
    intro e he
    rw [Function.update_of_ne (hno e he)]
    exact h.at_.ok.agree e he
  have := hval _ hagree
  rw [hs.raw] at this
  simp [fixed] at this

/-- The entry of a veto term has no value. -/
theorem entry_veto (hok : TableIs plan request pending t) {e : Entry} (he : e ∈ t.entries.val)
    (hv : IsVeto plan.program e.place.term) {key : Key} {T : Ty} :
    OutcomeIs plan.program t.frames.val key e.analysis.outcome T := by
  obtain ⟨n, k, m, hn, hnt⟩ := hv
  obtain ⟨n', hn', places, -, hrule⟩ := hok.ruled e he
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  have hr := hrule _ hok.agree
  simp only [hnt, Rule] at hr
  intro v hv
  have := congrArg Reading.outcome hr.1
  cases k <;> simp [reading, out, hv, Specification.veto, fixed] at this

theorem refine_term_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Parameter x) {s : Source}
    (hs : SourceOk plan request t place frame x parameter s)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.refine_term plan.layout t parameter place s state ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.refine_term
  have hfind := find_spec h.at_.setting h.at_.ok hs.valid
  step with hfind as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨hs.valid, hs.below, ho, trivial, ?_, source_needs h ht hs⟩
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
    have hroom : (alloc.vec.Vec.new Read).length < Usize.max := by simp; scalar_tac
    step as ⟨rs, hrs⟩
    refine refine_spec h ht ⟨h.at_.ok.wf e' hmem, ?_, ?_, [(s.place, true)], ?_,
      fun α hag => ?_⟩ hst
    · rcases hs.typed with hT | hV
      · rcases hs.ranked with hr | hl
        · exact entry_typed h.at_.ok hmem (hep ▸ hT) (hep ▸ hs.belowRaw hr) (hep ▸ hs.same)
        · -- a value that is no list is one at any key of its instance
          have hv := entry_typed h.at_.ok hmem (hep ▸ hT) (hep ▸ hs.below) (k := keyAt plan.program
            t.frames.val place) (hs.same.imp_right fun hi => by
              rw [hep, hi, h.at_.key]; exact h.instance'.symm)
          intro v hvo
          cases hv v hvo with
          | list hn => exact absurd hl hn
          | item hn hi =>
            refine .item hn ?_
            rw [h.at_.key] at hi
            have he : (keyOf node frame).inst = place.frame.val := h.instance'
            rw [he] at hi
            exact hi
      · exact entry_veto h.at_.ok hmem (hep ▸ hV)
    · simp [hrs]
    · have := (Reads.nil t.entries.val).push he true
      rw [hep] at this
      simpa [hrs] using this
    · rw [hs.raw α, ← hep, hag e' hmem]

/-- 7.8, 10.3: the place of a parameter. -/
theorem parameter_spec (h : At plan request owners pending t place frame node scope) {x : Usize}
    (ht : node.term = .Parameter x)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.parameter plan request t place x state ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  obtain ⟨d, definition, parameter, hp⟩ := at_parameter h (.inl ht)
  unfold evaluation.parameter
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
