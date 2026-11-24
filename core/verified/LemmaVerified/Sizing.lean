import LemmaVerified.Reads
import LemmaVerified.Scales
import LemmaVerified.Terms

/-! The rules of the terms of measures (`CORE.md` 7.11): literals, magnitudes and primitives whose
result is a measure. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables walks choices evaluation Rules

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

theorem index_family {p : Program} {family : Usize} {f : Family}
    (hf : p.families.val[family.val]? = some f) :
    alloc.vec.Vec.index_usize p.families family ⦃ r => r = f ⦄ := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hf
  step as ⟨r, hr⟩
  rw [hr, he]

theorem strict_nil (f : List Val → Out) : strict [] f = constant (f []) := by
  unfold strict strictOut
  simp [readUntil, Rules.analysis, constant, union]
  cases f [] <;> simp

theorem constant_spec (U : Universe) {o : Outcome} (ho : WfOutcome U o) :
    analyses.analysis o (alloc.vec.Vec.new Place) (alloc.vec.Vec.new Place) ⦃ a =>
      reading a = constant (out o) ∧ Wf U a ∧ a.outcome = o ⦄ := by
  have hn : Bounded U (alloc.vec.Vec.new Place).val := by simpa using Bounded.nil U
  refine spec_mono (analysis_spec U o _ _ ho hn hn) ?_
  rintro a ⟨h1, h2, h3⟩
  refine ⟨?_, h2, h3⟩
  rw [h1, keys_nil]
  cases out o <;> rfl

/-! ## Literals -/

theorem literal_unowned_spec (h : At plan request owners pending t place frame node scope)
    {q : Quantity} (ht : node.term = .Quantity q) (ho : q.owner = none) :
    evaluation.literal_quantity plan.program q ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht, ho, OriginOf] at hty
  obtain ⟨m, hm, hexact, hfam, ⟨-, -, hlit⟩, horigin⟩ := hty
  have hlit' : IsLiteralUnit plan.program q.family q.unit := by
    rcases hlit with ⟨path, hp⟩ | hlit
    · rcases horigin with hn | hn <;> rw [hn] at hp <;> simp at hp
    · rwa [hfam] at hlit
  unfold evaluation.literal_quantity
  simp only [evaluation.scales, lift, Std.bind_ok]
  have hs := no_scales h.setting q.family (units := Array.to_slice (Std.Array.empty Usize))
    (values := Array.to_slice (Std.Array.empty Value)) (empty_slice _) (empty_slice _)
  have hl := literal_quantity_spec (placesOf plan.program t.frames.val) hs hexact none
    (scaleRead_literal hlit' _)
  step with hl as ⟨o, ho1, ho2, ho3⟩
  step with constant_spec _ ho1 as ⟨a, ha1, ha2, ha3⟩
  refine alone_spec ha2 ?_ fun α => ?_
  · rw [ha3]
    refine ho2.outcomeIs hm hfam.symm ?_
    rcases horigin with hn | hn
    · rw [hn]; exact rfl
    · rw [hn]; intro w hw; simp at hw
  · rw [ht, ha1, ho3, empty_slice, empty_slice, List.map_nil]
    simp only [Rule, QuantityRule, ho, and_self]

/-- 7.11, 10.3: a measure literal. -/
theorem quantity_spec (h : At plan request owners pending t place frame node scope) {q : Quantity}
    (ht : node.term = .Quantity q)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.quantity plan.program plan.layout t place.frame q state ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.quantity evaluation.place_in
  cases ho : q.owner with
  | none =>
    simp only [Std.bind_ok]
    exact literal_unowned_spec h ht ho
  | some e =>
    simp only [Std.bind_ok]
    have hty := h.typed
    simp only [Typed, ht, ho, OriginOf] at hty
    obtain ⟨m, hm, hexact, hfam, ⟨hum, -, -⟩, path, hby, hspells⟩ := hty
    have hrk := h.ranked.2
    simp only [ht] at hrk
    obtain ⟨hv, hbelow, hinst⟩ := h.part (a := e) (by rw [ht]; simp [parts, ho])
    unfold evaluation.owned_quantity
    step with find_spec h.setting h.ok hv as ⟨o, hfind⟩
    cases o with
    | none =>
      simp only [spec_ok]
      refine ⟨hv, hbelow, hfind, hst, rfl, fun more α a reads _ _ hrule => ?_⟩
      rw [ht] at hrule
      simp only [Rule, QuantityRule, ho] at hrule
      split at hrule
      · obtain ⟨-, rfl⟩ := hrule
        exact ⟨true, List.mem_cons_self⟩
      · obtain ⟨d, -, hr⟩ := hrule
        simp only [headed, Prod.mk.injEq] at hr
        exact ⟨true, by rw [hr.2]; exact List.mem_cons_self⟩
    | some u =>
      obtain ⟨x, hx, hxp⟩ := hfind
      simp only
      have hmem := List.mem_of_getElem? hx
      have hαx : ∀ α, Agree t.entries.val α → α ⟨place.frame, e⟩ = reading x.analysis :=
        fun α hα => by rw [← hxp]; exact hα x hmem
      obtain ⟨n, hn, -⟩ := hspells.1
      obtain ⟨hveto, hvalue⟩ := owner_head hn (h.ok.typed x hmem n (by rw [hxp]; exact hn)) hspells
      unfold evaluation.quantity_of
      step with index_entry hx as ⟨x', hx'⟩
      subst hx'
      step with instance_of_spec x'.analysis as ⟨o, hio⟩
      subst hio
      cases hi : instanceOf (reading x'.analysis) with
      | none =>
        simp only
        refine copied_head_spec h hx (hveto hi) fun α hα => ?_
        rw [ht]
        simp only [Rule, QuantityRule, ho, hαx α hα, hi, hxp, and_self]
      | some w =>
        simp only
        obtain ⟨f, d, hf, hd, hdp, howned, howner⟩ := hvalue w hi
        have hdecl : IsDeclared plan.program q.family q.unit d := by
          rw [← hfam]
          exact path_declares h.formed (base_measureOf hm.2) hby hdp hum
        obtain ⟨unit, hunit, -⟩ := id hdecl
        obtain ⟨fam, hfm, -⟩ := family_of_unit hunit
        step with index_family hfm as ⟨fam', hfam'⟩
        subst hfam'
        step with unit_alone_spec hfm (u := q.unit) (by rw [hunit]; simp) as ⟨units, hunits⟩
        step with definition_at_spec (plan := plan) hf hd as ⟨d', hd'⟩
        subst hd'
        have hterms := scale_terms_spec hfm d' (alloc.vec.Vec.deref units) (by
          rw [deref_val, hunits]
          intro v hv
          obtain ⟨hm', hdy⟩ := (dynamicUnits_mem _ _ _ _).mp hv
          rw [List.mem_singleton] at hm'
          subst hm'
          exact ⟨hdy, hdecl⟩)
        step with hterms as ⟨terms, hterms1, hterms2, hterms3⟩
        rw [deref_val] at hterms2
        have hheaded : HeadedAt plan.program request t.frames.val t.entries.val place
            (scalePlaces plan.program d' q.family (dynamicUnits plan.program q.family [q.unit]) w)
            node.term := by
          rw [ht]
          exact ⟨e, w, d', ho, fun α hα => by rw [hαx α hα]; exact hi, howned, rfl⟩
        obtain ⟨hfr, hwalk⟩ := headed_walk_spec hst (by rw [ht]; rfl) (by rw [ht]; simp)
          (by rw [ht]; simp) (by rw [ht]; simp) (ps := scalePlaces plan.program d' q.family
            (dynamicUnits plan.program q.family [q.unit]) w) (by
            intro ps' hps'
            rw [ht] at hps'
            obtain ⟨e', w', d'', ho', hw', hd'', rfl⟩ := hps'
            rw [ho] at ho'
            obtain rfl := Option.some.inj ho'
            have hw'' := hw' _ h.ok.agree
            rw [hαx _ h.ok.agree, hi] at hw''
            obtain rfl := Option.some.inj hw''
            obtain rfl := ownedBy_unique hd'' howned
            rfl)
        step with hwalk as ⟨walk, hwalk'⟩
        refine scaled_walk_spec h hx hunits hf hd
          (by intro v hv; rw [List.mem_singleton] at hv; exact hv ▸ hdecl)
          (by intro v hv; rw [List.mem_singleton] at hv; exact hv ▸ hrk)
          (by simp; scalar_tac) (hterms2 w) hheaded hwalk' hfr _
          (g := fun scale => inUnit q.family (some w) (rational q.number) (scale q.unit))
          (fun vs hscales => ?_) fun α hα a reads ha => ?_
        · simp only [evaluation.strict_value, evaluation.scales, Std.bind_ok]
          have hl := literal_quantity_spec (placesOf plan.program t.frames.val) hscales hexact
            (some w) (by
              rw [deref_val, hunits]
              exact scaleRead_dynamic (by simp) (by rw [hunit]; simp))
          step with hl as ⟨o, ho1, ho2, ho3⟩
          refine ⟨ho1, ho2.outcomeIs hm hfam.symm (hby ▸ howner _
            (path_owns h.formed (base_measureOf hm.2) hby hdp)), ?_⟩
          rw [ho3, deref_val, hunits]
        · rw [ht]
          simp only [Rule, QuantityRule, ho, hαx α hα, hi]
          exact ⟨d', howned, by rw [ha, hxp]⟩

/-! ## Magnitudes -/

/-- The measure type of the term that a magnitude is of. -/
theorem magnitude_operand (h : At plan request owners pending t place frame node scope)
    {m : Magnitude} (ht : node.term = .Magnitude m) : ∃ n mt,
      plan.program.terms.val[m.measure.val]? = some n ∧ IsMeasure n.ty mt ∧
      WellFormedType plan.program n.scope n.ty ∧ mt.family = m.family ∧
      m.unit ∈ mt.units.val ∧ (IsBy mt.owned ∨ IsLiteralUnit plan.program m.family m.unit) ∧
      kindOfType node.ty = some .Number := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨hk, n, mt, hn, hmt, hfam, hu, -, hlit⟩ := hty
  rw [hfam] at hlit
  exact ⟨n, mt, hn, hmt, (premises_term h.setting.premises hn).2.2.1, hfam, hu, hlit, hk⟩

/-- The magnitude of a measure without an owner: no scale is read. -/
theorem magnitude_unowned_spec (h : At plan request owners pending t place frame node scope)
    {m : Magnitude} (ht : node.term = .Magnitude m) {u : Usize} {x : Entry}
    (hx : t.entries.val[u.val]? = some x) (hxp : x.place = ⟨place.frame, m.measure⟩)
    {v : Measure} (hv : x.analysis.outcome = .Value (.Item (.Measure v)))
    (hexact : Exact v.magnitude) (hown : v.owner = none)
    (hlit : IsLiteralUnit plan.program m.family m.unit)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.magnitude_of plan.program plan.layout t m u v state ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  have hmem := List.mem_of_getElem? hx
  have hαx : ∀ α, Agree t.entries.val α →
      (α ⟨place.frame, m.measure⟩).outcome = .value (.measure (rational v.magnitude) v.family none) :=
    fun α hα => by rw [← hxp, hα x hmem]; simp [reading, out, val, item, measureVal, hv, hown]
  obtain ⟨unit, c, hunit, -⟩ := id hlit
  obtain ⟨fam, hfm, -⟩ := family_of_unit hunit
  unfold evaluation.magnitude_of
  step with index_family hfm as ⟨fam', hfam'⟩
  subst hfam'
  step with unit_alone_spec hfm (u := m.unit) (by rw [hunit]; simp) as ⟨units, hunits⟩
  have hnil : dynamicUnits plan.program m.family [m.unit] = [] := dynamicUnits_literal (by
    intro v hv; rw [List.mem_singleton] at hv; exact hv ▸ hlit)
  rw [hnil] at hunits
  simp only [evaluation.owner_terms, hown, Std.bind_ok]
  have hheaded : HeadedAt plan.program request t.frames.val t.entries.val place [] node.term := by
    rw [ht]
    exact ⟨_, _, none, hαx, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨hfr, hwalk⟩ := headed_walk_spec hst (by rw [ht]; rfl) (by rw [ht]; simp)
    (by rw [ht]; simp) (by rw [ht]; simp) (ps := []) (by
      intro ps' hps'
      rw [ht] at hps'
      obtain ⟨q, family, owner, hα, hps⟩ := hps'
      have hα' := hα _ h.ok.agree
      rw [hαx _ h.ok.agree] at hα'
      simp only [Out.value.injEq, Val.measure.injEq] at hα'
      rcases hps with ⟨-, hps⟩ | ⟨w, d, hw, -⟩
      · exact hps
      · rw [hw] at hα'; simp at hα')
  step with hwalk as ⟨walk, hwalk'⟩
  obtain ⟨-, -, -, -, -, -, -, -, hk⟩ := magnitude_operand h ht
  have hops := AreOperands.terms 0#usize (alloc.vec.Vec.deref (alloc.vec.Vec.new Usize))
  refine walk_headed_spec h hx hops (by simp; scalar_tac) (by simp) (by simpa using hheaded)
    (by simpa using hwalk') hfr _ (f := fun vs => magnitudeIn (rational v.magnitude)
      (scaleOf plan.program m.family [] vs m.unit)) (fun vs hvs => ?_) fun α hα a reads ha => ?_
  · simp only [evaluation.strict_value, evaluation.scales, Std.bind_ok]
    have hvs' : vs.val = [] := by simpa using hvs
    have hs := no_scales h.setting m.family (units := alloc.vec.Vec.deref units) (values := vs)
      (by rw [deref_val, hunits]) hvs'
    have hl := magnitude_in_spec (placesOf plan.program t.frames.val) hs hexact
      (scaleRead_literal hlit _)
    step with hl as ⟨o, ho1, ho2, ho3⟩
    refine ⟨ho1, of_kind ho2 hk, ?_⟩
    rw [ho3, deref_val, hunits]
  · rw [ht]
    simp only [Rule, MagnitudeRule, hαx α hα]
    rw [ha, hxp]
    simp [strict_nil, primitiveReads, walkReads]

/-- The magnitude of a measure of an owner: the scale is read of the owner. -/
theorem magnitude_owned_spec (h : At plan request owners pending t place frame node scope)
    {m : Magnitude} (ht : node.term = .Magnitude m) {u : Usize} {x : Entry}
    (hx : t.entries.val[u.val]? = some x) (hxp : x.place = ⟨place.frame, m.measure⟩)
    {v : Measure} (hv : x.analysis.outcome = .Value (.Item (.Measure v)))
    (hexact : Exact v.magnitude) {w d : Usize} {f : Frame} (hown : v.owner = some w)
    (hf : t.frames.val[w.val]? = some f) (hd : scopeAt plan.program f = some (.Definition d))
    (hdecl : IsDeclared plan.program m.family m.unit d)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.magnitude_of plan.program plan.layout t m u v state ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  have hmem := List.mem_of_getElem? hx
  have hαx : ∀ α, Agree t.entries.val α → (α ⟨place.frame, m.measure⟩).outcome =
      .value (.measure (rational v.magnitude) v.family (some w)) :=
    fun α hα => by rw [← hxp, hα x hmem]; simp [reading, out, val, item, measureVal, hv, hown]
  have howned := ownedBy_of hf hd
  have hrk := h.ranked.2
  simp only [ht] at hrk
  obtain ⟨unit, hunit, -⟩ := id hdecl
  obtain ⟨fam, hfm, -⟩ := family_of_unit hunit
  unfold evaluation.magnitude_of
  step with index_family hfm as ⟨fam', hfam'⟩
  subst hfam'
  step with unit_alone_spec hfm (u := m.unit) (by rw [hunit]; simp) as ⟨units, hunits⟩
  simp only [evaluation.owner_terms, hown]
  step with index_family hfm as ⟨fam', hfam'⟩
  subst hfam'
  step with definition_at_spec (plan := plan) hf hd as ⟨d', hd'⟩
  subst hd'
  have hterms := scale_terms_spec hfm d' (alloc.vec.Vec.deref units) (by
    rw [deref_val, hunits]
    intro v hv
    obtain ⟨hm', hdy⟩ := (dynamicUnits_mem _ _ _ _).mp hv
    rw [List.mem_singleton] at hm'
    subst hm'
    exact ⟨hdy, hdecl⟩)
  step with hterms as ⟨terms, hterms1, hterms2, hterms3⟩
  rw [deref_val] at hterms2
  have hheaded : HeadedAt plan.program request t.frames.val t.entries.val place
      (scalePlaces plan.program d' m.family (dynamicUnits plan.program m.family [m.unit]) w)
      node.term := by
    rw [ht]
    exact ⟨_, _, some w, hαx, .inr ⟨w, d', rfl, howned, rfl⟩⟩
  obtain ⟨hfr, hwalk⟩ := headed_walk_spec hst (by rw [ht]; rfl) (by rw [ht]; simp)
    (by rw [ht]; simp) (by rw [ht]; simp) (ps := scalePlaces plan.program d' m.family
      (dynamicUnits plan.program m.family [m.unit]) w) (by
      intro ps' hps'
      rw [ht] at hps'
      obtain ⟨q, family, owner, hα, hps⟩ := hps'
      have hα' := hα _ h.ok.agree
      rw [hαx _ h.ok.agree] at hα'
      simp only [Out.value.injEq, Val.measure.injEq] at hα'
      obtain ⟨-, -, ho⟩ := hα'
      subst ho
      rcases hps with ⟨ho, -⟩ | ⟨w', d'', hw, hd'', rfl⟩
      · simp at ho
      · obtain rfl := Option.some.inj hw
        obtain rfl := ownedBy_unique hd'' howned
        rfl)
  step with hwalk as ⟨walk, hwalk'⟩
  obtain ⟨-, -, -, -, -, -, -, -, hk⟩ := magnitude_operand h ht
  refine scaled_walk_spec h hx hunits hf hd
    (by intro v hv; rw [List.mem_singleton] at hv; exact hv ▸ hdecl)
    (by intro v hv; rw [List.mem_singleton] at hv; exact hv ▸ hrk)
    (by simp; scalar_tac) (hterms2 w) hheaded hwalk' hfr _
    (g := fun scale => magnitudeIn (rational v.magnitude) (scale m.unit))
    (fun vs hscales => ?_) fun α hα a reads ha => ?_
  · simp only [evaluation.strict_value, evaluation.scales, Std.bind_ok]
    have hl := magnitude_in_spec (placesOf plan.program t.frames.val) hscales hexact
      (u := m.unit) (by
        rw [deref_val, hunits]
        exact scaleRead_dynamic (by simp) (by rw [hunit]; simp))
    step with hl as ⟨o, ho1, ho2, ho3⟩
    refine ⟨ho1, of_kind ho2 hk, ?_⟩
    rw [ho3, deref_val, hunits]
  · rw [ht]
    simp only [Rule, MagnitudeRule, hαx α hα]
    exact ⟨d', howned, by rw [ha, hxp]⟩

/-- 7.11, 10.3: the magnitude of a measure in a unit. -/
theorem measure_magnitude_spec (h : At plan request owners pending t place frame node scope)
    {m : Magnitude} (ht : node.term = .Magnitude m)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.magnitude plan.program plan.layout t m ⟨place.frame, m.measure⟩ state ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  obtain ⟨n, mt, hn, hmt, hformed, hfam, hum, hlit, -⟩ := magnitude_operand h ht
  obtain ⟨hv, hbelow, hinst⟩ := h.part (a := m.measure) (by rw [ht]; simp [parts])
  unfold evaluation.magnitude
  step with find_spec h.setting h.ok hv as ⟨o, hfind⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨hv, hbelow, hfind, hst, rfl, fun more α a reads _ _ hrule => ?_⟩
    rw [ht] at hrule
    simp only [Rule, MagnitudeRule] at hrule
    split at hrule
    · obtain ⟨d, -, hr⟩ := hrule
      simp only [headed, Prod.mk.injEq] at hr
      exact ⟨true, by rw [hr.2]; exact List.mem_cons_self⟩
    · simp only [headed, Prod.mk.injEq] at hrule
      exact ⟨true, by rw [hrule.2]; exact List.mem_cons_self⟩
    · obtain ⟨-, rfl⟩ := hrule
      exact ⟨true, List.mem_cons_self⟩
  | some u =>
    obtain ⟨x, hx, hxp⟩ := hfind
    simp only
    have hmem := List.mem_of_getElem? hx
    step with index_entry hx as ⟨x', hx'⟩
    subst hx'
    have hout := h.ok.typed x' hmem n (by rw [hxp]; exact hn)
    cases ho : x'.analysis.outcome with
    | Veto r =>
      simp only
      refine copied_head_spec h hx (by rw [ho]; simp) fun α hα => ?_
      have hα' : α ⟨place.frame, m.measure⟩ = reading x'.analysis := by
        rw [← hxp]; exact hα x' hmem
      rw [ht]
      simp only [Rule, MagnitudeRule, hα', hxp]
      simp [reading, out, ho]
    | Value v =>
      obtain ⟨v, rfl, hvf, hexact, howner⟩ := (hout _ ho).measure_of hmt
      simp only
      cases hown : v.owner with
      | none =>
        refine magnitude_unowned_spec h ht hx hxp ho hexact hown ?_ hst
        rcases hlit with ⟨path, hp⟩ | hlit
        · rw [hp, hown] at howner
          obtain ⟨w, f, d, hw, -⟩ := howner
          simp at hw
        · exact hlit
      | some w =>
        rw [hown] at howner
        have hfd : ∃ f d, t.frames.val[w.val]? = some f ∧
            scopeAt plan.program f = some (.Definition d) ∧
            IsDeclared plan.program m.family m.unit d := by
          rcases hlit with ⟨path, hp⟩ | ⟨unit, c, hu, hs⟩
          · rw [hp] at howner
            obtain ⟨w', f, d, hw, hf, hd, -, hdp⟩ := howner
            obtain rfl := Option.some.inj hw
            exact ⟨f, d, hf, hd, hfam ▸ path_declares hformed (base_measureOf hmt.2) hp hdp hum⟩
          · have hdecl : ∀ d, IsDeclared plan.program m.family m.unit d :=
              fun d => ⟨unit, hu, fun ds hd => by rw [hs] at hd; simp at hd⟩
            cases hmo : mt.owned with
            | None =>
              rw [hmo] at howner
              exact absurd howner (by simp [OwnerIs])
            | By path =>
              rw [hmo] at howner
              obtain ⟨w', f, d, hw, hf, hd, -⟩ := howner
              obtain rfl := Option.some.inj hw
              exact ⟨f, d, hf, hd, hdecl d⟩
            | Several =>
              rw [hmo] at howner
              obtain ⟨f, d, hf, hd, -⟩ := howner w rfl
              exact ⟨f, d, hf, hd, hdecl d⟩
        obtain ⟨f, d, hf, hd, hdecl⟩ := hfd
        exact magnitude_owned_spec h ht hx hxp ho hexact hown hf hd hdecl hst

/-! ## Primitives whose result is a measure -/

/-- The walk over the operands of a term, from the state that the rule is in. -/
theorem walk_of_spec
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) {mode : Mode}
    {terms : List Usize} (hwalk : walkOf node.term = some (mode, terms))
    (hheaded : ∀ ps, ¬ HeadedAt plan.program request t.frames.val t.entries.val place ps
      node.term) :
    hasFrames state = false ∧ evaluation.walk_of state ⦃ w =>
      WalkAt mode t.entries.val (terms.map (⟨place.frame, ·⟩)) w ⦄ := by
  cases state with
  | Start => exact ⟨rfl, no_operands_spec mode t.entries.val _⟩
  | Walk w =>
    obtain ⟨mode', terms', hw, hat⟩ := hst
    rw [hwalk] at hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨rfl, ?_⟩
    simp only [evaluation.walk_of, spec_ok]
    exact hat
  | Choice c =>
    obtain ⟨d, bs, ht, -⟩ := hst
    rw [ht] at hwalk
    simp [walkOf] at hwalk
  | Refining r =>
    obtain ⟨x, ht, -⟩ := hst
    rw [ht] at hwalk
    simp [walkOf] at hwalk
  | Elements s =>
    obtain ⟨each, ts, ks, ht, -⟩ := hst
    rw [ht] at hwalk
    simp [walkOf] at hwalk
  | Headed w =>
    obtain ⟨ps, hh, -⟩ := hst
    exact absurd hh (hheaded ps)

/-- A primitive whose result is a measure of an owner that a term gives. -/
theorem fresh_of_spec (h : At plan request owners pending t place frame node scope) {op : Operator}
    {es : alloc.vec.Vec Usize} {family e : Usize}
    (ht : node.term = .Sized op es (.Fresh family (some e))) {u : Usize} {x : Entry}
    (hx : t.entries.val[u.val]? = some x) (hxp : x.place = ⟨place.frame, e⟩)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.fresh_of plan.layout t ⟨op, alloc.vec.Vec.deref es, .Fresh family (some e)⟩
      place.frame u state ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨m, hm, hfam, hmade⟩ := id hty
  have hor : OriginOf plan.program (some e) m.owned := by
    rcases MadeTyped.cases hmade with (⟨-, hn, -⟩ | ⟨-, -, hor⟩) | ⟨-, -, hor⟩
    · simp at hn
    · exact hor
    · exact hor
  obtain ⟨path, hby, hspells⟩ := hor
  have hmem := List.mem_of_getElem? hx
  have hαx : ∀ α, Agree t.entries.val α → α ⟨place.frame, e⟩ = reading x.analysis :=
    fun α hα => by rw [← hxp]; exact hα x hmem
  obtain ⟨n, hn, -⟩ := hspells.1
  obtain ⟨hveto, hvalue⟩ := owner_head hn (h.ok.typed x hmem n (by rw [hxp]; exact hn)) hspells
  have hpart : ∀ a ∈ es.val, a ∈ parts node.term := fun a ha => by
    rw [ht]; exact List.mem_append_left _ ha
  have hwidth := (h.setting.size.widths node (List.mem_of_getElem? h.nodeAt)).1
  rw [ht] at hwidth
  simp only [width] at hwidth
  unfold evaluation.fresh_of
  step with index_entry hx as ⟨x', hx'⟩
  subst hx'
  step with instance_of_spec x'.analysis as ⟨o, hio⟩
  subst hio
  cases hi : instanceOf (reading x'.analysis) with
  | none =>
    simp only
    refine copied_head_spec h hx (hveto hi) fun α hα => ?_
    rw [ht]
    simp only [Rule, SizedRule, hαx α hα, hi, hxp, and_self]
  | some w =>
    simp only
    obtain ⟨f, d, hf, hd, hdp, howned, howner⟩ := hvalue w hi
    have hheaded : HeadedAt plan.program request t.frames.val t.entries.val place
        (es.val.map (⟨place.frame, ·⟩)) node.term := by
      rw [ht]
      exact ⟨rfl, w, fun α hα => by rw [hαx α hα]; exact hi⟩
    obtain ⟨hfr, hwalk⟩ := headed_walk_spec hst (by rw [ht]; rfl) (by rw [ht]; simp)
      (by rw [ht]; simp) (by rw [ht]; simp) (ps := es.val.map (⟨place.frame, ·⟩)) (by
        intro ps' hps'
        rw [ht] at hps'
        exact hps'.1)
    step with hwalk as ⟨walk, hwalk'⟩
    have hops := AreOperands.terms place.frame (alloc.vec.Vec.deref es)
    rw [deref_val] at hops
    refine walk_headed_spec h hx hops (by simp; scalar_tac) (fun pl hpl => ?_) hheaded hwalk' hfr _
      (f := applySized op (.Fresh family (some e)) (some w)) (fun vs hvs => ?_)
      fun α hα a reads ha => ?_
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hpl
      exact ⟨(h.part (hpart a ha)).1, (h.part (hpart a ha)).2.1⟩
    · simp only [evaluation.strict_value]
      refine apply_sized_spec _ hty (some w) ?_ vs (h.operands hpart hvs)
      intro family' e' m' hs hm'
      have hmm : m = m' := by
        have hb := hm.2.symm.trans hm'.2
        simpa using hb
      rw [← hmm, hby]
      exact howner _ (path_owns h.formed (base_measureOf hm.2) hby hdp)
    · rw [ht]
      simp only [Rule, SizedRule, hαx α hα, hi]
      rw [ha, hxp]

/-- 7.11, 10.3: a primitive whose result is a measure. -/
theorem sized_spec (h : At plan request owners pending t place frame node scope) {op : Operator}
    {es : alloc.vec.Vec Usize} {sizing : Sizing} (ht : node.term = .Sized op es sizing)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.sized plan.layout t node.term ⟨op, alloc.vec.Vec.deref es, sizing⟩ place.frame state
      ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hwalks : walkOf node.term = some (.Strict, es.val) →
      (∀ ps, ¬ HeadedAt plan.program request t.frames.val t.entries.val place ps node.term) →
      (do
        let w ← evaluation.walk_of state
        evaluation.operands plan.layout t node.term .Strict place.frame
          (alloc.vec.Vec.deref es) w) ⦃ r => StepOk plan request t place node state r ⦄ := by
    intro hwalk hheaded
    obtain ⟨hfr, hw⟩ := walk_of_spec hst hwalk hheaded
    step with hw as ⟨w, hw'⟩
    exact operands_spec h es hwalk w hw' hfr
  unfold evaluation.sized
  cases sizing with
  | Keep j =>
    simp only [evaluation.sizing_owner, evaluation.place_in, Std.bind_ok]
    exact hwalks (by rw [ht]; rfl) (by rw [ht]; exact fun _ hh => hh)
  | Fresh family owner =>
    cases owner with
    | none =>
      simp only [evaluation.sizing_owner, evaluation.place_in, Std.bind_ok]
      exact hwalks (by rw [ht]; rfl) (by rw [ht]; exact fun _ hh => hh)
    | some e =>
      simp only [evaluation.sizing_owner, evaluation.place_in, Std.bind_ok]
      obtain ⟨hv, hbelow, -⟩ := h.part (a := e) (by rw [ht]; simp [parts])
      unfold evaluation.owned_sized
      step with find_spec h.setting h.ok hv as ⟨o, hfind⟩
      cases o with
      | none =>
        simp only [spec_ok]
        refine ⟨hv, hbelow, hfind, hst, rfl, fun more α a reads _ _ hrule => ?_⟩
        rw [ht] at hrule
        simp only [Rule, SizedRule] at hrule
        split at hrule
        · obtain ⟨-, rfl⟩ := hrule
          exact ⟨true, List.mem_cons_self⟩
        · simp only [headed, Prod.mk.injEq] at hrule
          exact ⟨true, by rw [hrule.2]; exact List.mem_cons_self⟩
      | some u =>
        obtain ⟨x, hx, hxp⟩ := hfind
        exact fresh_of_spec h ht hx hxp hst

end Lemma.Proofs
