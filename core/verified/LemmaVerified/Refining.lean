import LemmaVerified.Parameters

/-! Refinement of the value of a parameter (`CORE.md` 7.8). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables walks choices evaluation Rules

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table} {place : Place} {frame : Frame} {node : Node} {state : State}
  {d x : Usize} {definition : Definition} {parameter : Parameter} {scope : Scope}

/-! ## Checks as operands -/

theorem refusal_hard (pl : Place) (b : Bool) (m : Usize) (K A : Set Place) :
    (⟨.veto (refusal pl b m), K, A⟩ : Reading).hard = some (refusal pl b m) := by
  cases b <;> rfl

theorem check_hard (pl : Place) (b : Bool) (m : Usize) (a : Reading) :
    (check (refusal pl b m) a).Hard ↔ a.Hard ∨ a.Absorbs false := by
  unfold Rules.check Reading.Absorbs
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
    unfold Rules.check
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

theorem conditions_spec (cs : Slice Predicate) :
    evaluation.conditions cs ⦃ r => r.val = cs.val.map (·.condition) ⦄ := by
  unfold evaluation.conditions evaluation.conditions_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => cs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ cs.val.length ∧
      q.1.val = (cs.val.take q.2.val).map (·.condition))
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    unfold evaluation.conditions_loop.body
    simp only at hi hv ⊢
    split_ifs with hc
    · have hi' : i.val < cs.val.length := by scalar_tac
      have hlen : v.val.length = i.val := by rw [hv, List.length_map, List.length_take]; omega
      have hcap := cs.property
      have : v.length < Usize.max := by scalar_tac
      step as ⟨c, hce⟩
      step as ⟨v', hv'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hv', hv, hi'', List.take_succ_eq_append_getElem hi', List.map_append, hce]
      rfl
    · have : i.val = cs.val.length := by scalar_tac
      simpa [this] using hv
  · simp

theorem append_reads_spec (rs : alloc.vec.Vec Read) (more : Slice Read)
    (h : rs.val.length + more.val.length ≤ Usize.max) :
    evaluation.append_reads rs more ⦃ r => r.val = rs.val ++ more.val ⦄ := by
  unfold evaluation.append_reads evaluation.append_reads_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Read × Usize) => more.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ more.val.length ∧ q.1.val = rs.val ++ more.val.take q.2.val)
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    unfold evaluation.append_reads_loop.body
    simp only at hi hv ⊢
    split_ifs with hc
    · have hi' : i.val < more.val.length := by scalar_tac
      have hlen : v.val.length = rs.val.length + i.val := by
        rw [hv, List.length_append, List.length_take]; omega
      unfold evaluation.append_read
      step as ⟨c, hce⟩
      have : v.length < Usize.max := by scalar_tac
      step as ⟨v', hv'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hv', hv, hi'', List.take_succ_eq_append_getElem hi', hce, List.append_assoc]
    · have : i.val = more.val.length := by scalar_tac
      simpa [this] using hv
  · simp

/-- 10.2: the analysis of the checks of a value. -/
theorem checks_analysis_spec {U : Universe} {xs : List Analysis} {s : analyses.Strict}
    (hxs : Stricts U xs s) (v : Value)
    (hread : readUntil Reading.Definitive (xs.map reading) = xs.map reading) :
    evaluation.checks_analysis s (.Value v) ⦃ a => Wf U a ∧
      ((∃ r, a.outcome = .Veto r) ∨ a.outcome = .Value v) ∧
      reading a = strict (xs.map reading) (fun _ => .value (val v)) ⦄ := by
  classical
  unfold evaluation.checks_analysis
  obtain ⟨hraws, h⟩ := hxs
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
  typed : OutcomeIs plan.program t.frames.val r.analysis.outcome parameter.declared
  short : r.reads.val.length ≤ 1
  reads : ∃ places, Reads t.entries.val r.reads.val places ∧ ∀ α, Agree t.entries.val α →
    Rules.raw plan.program request α frame parameter place x =
      ⟨reading r.analysis, places, r.provided⟩

/-- The states of a parameter. -/
def ParameterState : State → Prop
  | .Start => True
  | .Refining _ => True
  | _ => False

theorem unrefined_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    {r : evaluation.Raw} (hr : RawOk plan request t place frame x parameter r)
    (hno : (∀ v, r.analysis.outcome ≠ .Value v) ∨ parameter.predicates.val = []) :
    evaluation.unrefined r ⦃ s => StepOk plan request t place node state s ⦄ := by
  unfold evaluation.unrefined
  simp only [spec_ok]
  obtain ⟨-, -, hsub, -, -, -, hsc⟩ := h.facts
  obtain ⟨places, hrd, hα⟩ := hr.reads
  refine ⟨hr.wf, hr.typed.subtype hsub, places, hrd, fun α ha => ?_⟩
  rw [h.term]
  refine ⟨frame, definition, parameter, h.at_.frameAt, definitionAt_of h.at_.frameAt hsc h.defined,
    h.declared, ?_⟩
  simp only [hα α ha]
  left
  refine ⟨hno.imp_left fun hv v hv' => ?_, trivial, trivial⟩
  cases ho : r.analysis.outcome with
  | Value w => exact hv w ho
  | Veto w => simp [reading, out, ho] at hv'

theorem conclude_checks_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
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
  obtain ⟨-, -, hsub, -, -, -, hsc⟩ := h.facts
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
    · rw [hq, ← hv]; exact hr.typed.subtype hsub
  · simp only [hrs]
    exact hrd.append hrd'
  · obtain ⟨e1, e2⟩ := hended α ha
    rw [h.term]
    refine ⟨frame, definition, parameter, h.at_.frameAt,
      definitionAt_of h.at_.frameAt hsc h.defined, h.declared, ?_⟩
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
      (Rules.raw plan.program request α frame parameter place x).reading.outcome =
        .value (val v) := by
  intro α hα
  obtain ⟨places, -, h⟩ := hr.reads
  rw [h α hα]
  simp [reading, out, hv]

theorem check_predicates_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    {r : evaluation.Raw} (hr : RawOk plan request t place frame x parameter r) {v : Value}
    (hv : r.analysis.outcome = .Value v) {ref : Refining}
    (hst : StateOk plan.program request t.frames.val t.entries.val place node (.Refining ref)) :
    evaluation.check_predicates plan.layout t (alloc.vec.Vec.deref parameter.predicates) place r ref
      ⦃ s => StepOk plan request t place node (.Refining ref) s ⦄ := by
  unfold evaluation.check_predicates
  obtain ⟨hps, -, -, -, hrank, -, hsc⟩ := h.facts
  -- the state
  obtain ⟨x', hx', hat⟩ := hst
  rw [h.term] at hx'
  injection hx' with hx'
  subst hx'
  obtain ⟨fr, df, pm, w, e1, e2, e3, hne, hval, hk, hw⟩ := hat.at_
  have hself := hat
  rw [h.at_.frameAt] at e1
  have g1 := Option.some.inj e1
  subst g1
  rw [definitionAt_of h.at_.frameAt hsc h.defined] at e2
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
  have hc := conditions_spec (alloc.vec.Vec.deref parameter.predicates)
  step with hc as ⟨cs, hcs⟩
  rw [deref_val] at hcs
  have hplaces : (parameter.predicates.val.map fun c => (⟨ref.frame, c.condition⟩ : Place)) =
      cs.val.map (⟨ref.frame, ·⟩) := by
    rw [hcs, List.map_map]; rfl
  have hvalid : ∀ a ∈ cs.val, Valid plan.program t.frames.val ⟨ref.frame, a⟩ ∧
      rankOf plan.program a < node.rank.val := by
    intro a ha
    rw [hcs, List.mem_map] at ha
    obtain ⟨c, hcm, rfl⟩ := ha
    obtain ⟨⟨n, hn, hns⟩, -⟩ := hps.2.2.2 c hcm
    obtain ⟨f, inst, hf, -, hfs, -⟩ := hk
    exact ⟨⟨f, n, hf, hn, hfs.trans hns.symm⟩, rank_lt (hrank c hcm)⟩
  have hro := walk_operands_spec h.at_.setting h.at_.ok ref.frame (alloc.vec.Vec.deref cs) ref.walk
    (ps := parameter.predicates.val.map fun c => ⟨ref.frame, c.condition⟩)
    (by rw [deref_val]; exact hplaces)
    (by intro a ha; rw [deref_val] at ha; exact (hvalid a ha).1) hw
  step with hro as ⟨q, hwk⟩
  obtain ⟨hq, hn⟩ := hwk
  cases hneed : q.need with
  | some pl =>
    rw [hneed] at hn
    obtain ⟨hm, habs⟩ := hn
    rw [hplaces, List.mem_map] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    obtain ⟨h1, h2⟩ := hvalid a ha
    simp only [spec_ok]
    refine ⟨h1, h2, habs, ⟨x, h.term, ⟨frame, definition, parameter, val v, h.at_.frameAt,
      definitionAt_of h.at_.frameAt hsc h.defined, h.declared, hne, hval, hk, hq⟩⟩, rfl⟩
  | none =>
    rw [hneed] at hn
    simp only at hn ⊢
    have hcc := conclude_checks_spec (state := .Refining ref) h hr hv hk hne hq (by simpa using hn)
    step with hcc as ⟨c, hcst⟩
    exact hcst

theorem refine_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    {r : evaluation.Raw} (hr : RawOk plan request t place frame x parameter r)
    (hps : ParameterState state)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.refine plan.layout t parameter place r state ⦃ s =>
      StepOk plan request t place node state s ⦄ := by
  unfold evaluation.refine
  obtain ⟨hpsc, -, -, -, -, -, hsc⟩ := h.facts
  step as ⟨b, hb⟩
  split_ifs with hc
  · exact unrefined_spec h hr (.inr (by simpa [hb] using hc))
  · have hne : parameter.predicates.val ≠ [] := by
      intro he
      apply hc
      rw [hb]
      simp [he]
    unfold evaluation.refine_outcome
    cases ho : r.analysis.outcome with
    | Veto w =>
      exact unrefined_spec h hr (.inl fun v hv => by rw [ho] at hv; simp at hv)
    | Value v =>
      simp only
      step as ⟨v', hv'⟩
      subst hv'
      unfold evaluation.refine_value
      cases state with
      | Start =>
        simp only [spec_ok]
        exact ⟨rfl, x, d, frame, definition, parameter, h.term, h.at_.frameAt, hsc, h.defined,
          h.declared, h.own.symm, rfl, hne, hr.typed _ ho, raw_value hr ho⟩
      | Refining ref =>
        simp only
        exact check_predicates_spec h hr ho hst
      | Walk _ => exact hps.elim
      | Choice _ => exact hps.elim

theorem raw_alone_spec (a : Analysis) (b : Bool) :
    evaluation.raw_alone a b ⦃ r => r.analysis = a ∧ r.reads.val = [] ∧ r.provided = b ⦄ := by
  unfold evaluation.raw_alone
  simp

theorem parameter_spec (h : At plan request owners pending t place frame node scope) {x : Usize}
    (ht : node.term = .Parameter x) (hps : ParameterState state)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.parameter plan request t place x state ⦃ s =>
      StepOk plan request t place node state s ⦄ := by
  obtain ⟨d, definition, parameter, hp⟩ := at_parameter h ht
  obtain ⟨-, -, -, -, -, -, hsc⟩ := hp.facts
  unfold evaluation.parameter
  obtain ⟨hfl, hfe⟩ := List.getElem?_eq_some_iff.mp h.frameAt
  obtain ⟨hdl, hde⟩ := List.getElem?_eq_some_iff.mp hp.defined
  obtain ⟨hxl, hxe⟩ := List.getElem?_eq_some_iff.mp hp.declared
  step as ⟨f, hf⟩
  rw [hfe] at hf
  subst hf
  have hd := definition_at_spec (plan := plan) hp.at_.frameAt hsc
  step with hd as ⟨d', hd'⟩
  subst hd'
  have hpo : evaluation.parameter_of (alloc.vec.Vec.deref plan.program.definitions) d' x
      ⦃ r => r = parameter ⦄ := by
    unfold evaluation.parameter_of
    have hdl' : d'.val < (alloc.vec.Vec.deref plan.program.definitions).length := by
      simpa using hdl
    step with Slice.index_usize_spec as ⟨def', hdef⟩
    have hdd : def' = definition := by
      rw [hdef]
      simpa using hde
    subst hdd
    step as ⟨q, hq⟩
    rw [hq, hxe]
  step with hpo as ⟨q, hq⟩
  subst hq
  step as ⟨def0, hdef0⟩
  subst hdef0
  have hsrc := source_spec hp
  step with hsrc as ⟨src, hs⟩
  cases src with
  | Term pl =>
    obtain ⟨hv, hrank, hT, hα⟩ := hs
    simp only
    unfold evaluation.refine_term
    have hfind := find_spec h.setting h.ok hv
    step with hfind as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [spec_ok]
      refine ⟨hv, hrank, ho, trivial, ?_⟩
      -- a parameter that is refined has read its source
      cases state with
      | Start => rfl
      | Refining ref =>
        exfalso
        obtain ⟨x', hx', hat⟩ := hst
        rw [ht] at hx'
        injection hx' with hx'
        subst hx'
        obtain ⟨fr, df, pm, w, e1, e2, e3, -, hval, -⟩ := hat.at_
        rw [h.frameAt] at e1
        have g1 := Option.some.inj e1
        subst g1
        rw [definitionAt_of h.frameAt hsc hp.defined] at e2
        have g2 := Option.some.inj e2
        subst g2
        rw [hp.declared] at e3
        have g3 := Option.some.inj e3
        subst g3
        -- two analyses that agree and differ at the source
        classical
        let α := analysisAt t.entries.val
        have hno : ∀ e ∈ t.entries.val, e.place ≠ pl := by
          intro e he hep
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
          obtain ⟨u, -, hu⟩ := h.ok.slot i _ (List.getElem?_eq_getElem hi)
          rw [hep] at hu
          rw [ho] at hu
          simp at hu
        have hagree : Agree t.entries.val (Function.update α pl (fixed (.missing ∅))) := by
          intro e he
          rw [Function.update_of_ne (hno e he)]
          exact h.ok.agree e he
        have := hval _ hagree
        rw [hα] at this
        simp [fixed] at this
      | Walk _ => exact hps.elim
      | Choice _ => exact hps.elim
    | some u =>
      obtain ⟨e, he, hep⟩ := ho
      have hmem := List.mem_of_getElem? he
      simp only
      have hix := index_entry he
      step with hix as ⟨e', he'⟩
      subst he'
      step as ⟨a, ha⟩
      subst ha
      have := no_reads
      step as ⟨rs, hrs⟩
      refine refine_spec hp ⟨h.ok.wf e' hmem, ?_, ?_, [(pl, true)], ?_, fun α hag => ?_⟩ hps hst
      · exact entry_typed h.ok hmem (hep ▸ hT)
      · simp [hrs]
      · have := (Reads.nil t.entries.val).push he true
        rw [hep] at this
        simpa [hrs] using this
      · rw [hα α, ← hep, hag e' hmem]
  | Given v =>
    obtain ⟨hv, hα⟩ := hs
    simp only
    have hu := settled_spec (placesOf plan.program t.frames.val) v
    step with hu as ⟨a, ha, haw, hao⟩
    have hra := raw_alone_spec a true
    step with hra as ⟨r, r1, r2, r3⟩
    refine refine_spec hp ⟨r1 ▸ haw, ?_, by simp [r2], [], by rw [r2]; exact Reads.nil _,
      fun α _ => ?_⟩ hps hst
    · intro v' hv'
      rw [r1, hao] at hv'
      injection hv' with hv'
      exact hv' ▸ hv
    · rw [hα α, r1, r3, ← ha]
  | Missing =>
    simp only
    have hvalid : Valid plan.program t.frames.val place :=
      ⟨_, node, h.frameAt, h.nodeAt, h.same⟩
    have hu := unprovided_spec (placesOf plan.program t.frames.val) place (mem_placesOf hvalid)
    step with hu as ⟨a, ha, haw, w, hao⟩
    have hra := raw_alone_spec a false
    step with hra as ⟨r, r1, r2, r3⟩
    refine refine_spec hp ⟨r1 ▸ haw, ?_, by simp [r2], [], by rw [r2]; exact Reads.nil _,
      fun α _ => ?_⟩ hps hst
    · rw [r1, hao]; exact OutcomeIs.veto
    · rw [hs α, r1, r3, ← ha]

end Lemma.Proofs
