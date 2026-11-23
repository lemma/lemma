import LemmaVerified.Stricts

/-! The rules of operators, choices, probes and projections. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables walks choices evaluation Rules

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

/-! ## Strict operators and junctions -/

theorem walk_parts {term : Term} {mode : Mode} {terms : List Usize}
    (h : walkOf term = some (mode, terms)) : parts term = terms := by
  cases term <;> simp [walkOf] at h <;> simp [parts, ← h.2]

/-- The operands of a primitive are terms of lists that are not too long. -/
theorem At.lengths (h : At plan request owners pending t place frame node scope) {a : Usize}
    (ha : a ∈ parts node.term) :
    ∃ n, plan.program.terms.val[a.val]? = some n ∧ lengthOf n.ty ≤ 1048576 := by
  obtain ⟨-, -, hparts, -⟩ := h.inScope
  obtain ⟨n, hn, -⟩ := hparts a ha
  exact ⟨n, hn, (h.setting.size.widths n (List.mem_of_getElem? hn)).2⟩

/-- The value of an operand that is read has the type of its term. -/
theorem At.operand (h : At plan request owners pending t place frame node scope) {a : Usize}
    (ha : a ∈ parts node.term) {e : Entry} (he : e ∈ t.entries.val)
    (hp : e.place = ⟨place.frame, a⟩) {v : Value} (hv : e.analysis.outcome = .Value v) :
    ∃ n, plan.program.terms.val[a.val]? = some n ∧ ValueIs plan.program t.frames.val
      (keyAt plan.program t.frames.val place) v n.ty := by
  obtain ⟨-, hbelow, hinst⟩ := h.part ha
  obtain ⟨n, hn, -⟩ := h.lengths ha
  rw [← hp] at hbelow hinst
  refine ⟨n, hn, (h.ok.typed e he n (by rw [hp]; exact hn) v hv).lift
    (fun _ hx => hx.trans hbelow) ⟨?_, ?_⟩ (.inr hinst)⟩
  · cases hl : n.ty.list <;> simp [ListFits]
  · cases hb : n.ty.base with
    | Instance ds => exact .instance' fun _ hd => hd
    | _ => constructor

theorem conclude_spec (h : At plan request owners pending t place frame node scope) {mode : Mode}
    {terms : List Usize} (hwalk : walkOf node.term = some (mode, terms)) {w : Walk}
    (hw : WalkAt mode t.entries.val (terms.map (⟨place.frame, ·⟩)) w)
    (hend : w.reads.val.length = terms.length ∨ w.stopped = true) :
    evaluation.conclude t node.term (alloc.vec.Vec.deref w.reads) ⦃ a =>
      Wf (placesOf plan.program t.frames.val) a ∧
      OutcomeIs plan.program t.frames.val (keyAt plan.program t.frames.val place)
        a.outcome node.ty ∧
      Ruled plan.program request t.frames.val t.entries.val place (reading a) w.reads.val
        node.term ⦄ := by
  unfold evaluation.conclude
  have hok := h.ok
  have hin := hw.inRange
  have hin' : InRange (alloc.vec.Vec.deref t.entries).val (alloc.vec.Vec.deref w.reads).val := by
    simpa using hin
  have hwf' : ∀ x ∈ (alloc.vec.Vec.deref t.entries).val,
      Wf (placesOf plan.program t.frames.val) x.analysis := by simpa using hok.wf
  have hend' : w.reads.val.length =
      (terms.map (⟨place.frame, ·⟩ : Usize → Place)).length ∨ w.stopped = true := by
    simpa using hend
  have hread := hw.readUntil
  obtain ⟨places, hplaces, hended⟩ := hw.ended hend'
  have hty := h.typed
  have hparts := walk_parts hwalk
  unfold Typed at hty
  generalize hterm : node.term = term at hwalk hty ⊢
  rw [hterm] at hparts
  cases term with
  | Primitive op es =>
    simp only [walkOf, Option.some.injEq, Prod.mk.injEq] at hwalk
    obtain ⟨rfl, rfl⟩ := hwalk
    have hpart : ∀ a ∈ es.val, a ∈ parts node.term := fun a ha => by rw [hterm, hparts]; exact ha
    have hall := strict_all_spec _ hok.card (alloc.vec.Vec.deref t.entries)
      (alloc.vec.Vec.deref w.reads) hin' hwf'
    simp only
    step with hall as ⟨s, hst⟩
    rw [deref_val, deref_val] at hst
    have hrs := analysesOf_reading hin
    have hsa := strict_analysis_spec (.Apply op) hst
      (f := fun vs => (Rules.apply op vs).getD (.veto (.missing ∅)))
      (Q := fun o => OutcomeIs plan.program t.frames.val
        (keyAt plan.program t.frames.val place) o node.ty) (fun _ => OutcomeIs.veto)
      (fun hvs => by
        unfold evaluation.strict_value
        simp only
        have hfor := hst.entries hw hend' hvs
        rw [List.forall₂_map_left_iff] at hfor
        have hv : List.Forall₂ (fun e v => ∃ n, plan.program.terms.val[e.val]? = some n ∧
            ValueIs plan.program t.frames.val (keyAt plan.program t.frames.val place) v n.ty)
            es.val s.values.val := by
          rw [List.forall₂_iff_get] at hfor ⊢
          refine ⟨hfor.1, fun i h1 h2 => ?_⟩
          obtain ⟨e, he, hep, hev⟩ := hfor.2 i h1 h2
          exact h.operand (hpart _ (List.get_mem _ _)) he hep hev
        refine spec_mono (primitive_outcome (placesOf plan.program t.frames.val) hty
          (fun a ha => h.lengths (hpart a ha)) (alloc.vec.Vec.deref s.values)
          (by rw [deref_val]; exact hv)) fun o ho => ?_
        obtain ⟨h1, h2, h3⟩ := ho
        refine ⟨h1, h2, ?_⟩
        rw [deref_val] at h3
        rw [h3]
        rfl)
      (by rw [hrs]; exact hread)
    step with hsa as ⟨a, haw, haT, har⟩
    refine ⟨haw, haT, places, hplaces, fun α hα => ?_⟩
    obtain ⟨h1, h2⟩ := hended α hα
    refine ⟨?_, h2.symm⟩
    rw [har, Rules.primitive, strict, strict, hrs]
    simp only [StopsAt] at h1 hread
    rw [h1, hread]
  | Junction β es =>
    simp only [walkOf, Option.some.injEq, Prod.mk.injEq] at hwalk
    obtain ⟨rfl, rfl⟩ := hwalk
    have hja := junction_analysis_spec _ hok.card β
      (alloc.vec.Vec.deref t.entries) (alloc.vec.Vec.deref w.reads) hin' hwf'
      (by rw [deref_val, deref_val]; exact hread)
    simp only
    step with hja as ⟨a, haw, hab, har⟩
    rw [deref_val, deref_val] at har
    refine ⟨haw, fun v hv => ?_, places, hplaces, fun α hα => ?_⟩
    · obtain ⟨b, rfl⟩ := hab v hv
      exact ValueOfKind.valueIs ⟨_, rfl, .boolean⟩ hty.1
    · obtain ⟨h1, h2⟩ := hended α hα
      refine ⟨?_, h2.symm⟩
      rw [har, junctionOf, junction, junction]
      simp only [StopsAt] at h1 hread
      rw [h1, hread]
  | _ => simp [walkOf] at hwalk

theorem operands_spec (h : At plan request owners pending t place frame node scope) {mode : Mode}
    (terms : alloc.vec.Vec Usize) (hwalk : walkOf node.term = some (mode, terms.val)) (w : Walk)
    (hw : WalkAt mode t.entries.val (terms.val.map (⟨place.frame, ·⟩)) w)
    (hst : hasFrames state = false) :
    evaluation.operands plan.layout t node.term mode place.frame (alloc.vec.Vec.deref terms) w ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.operands
  have hparts := walk_parts hwalk
  have hops := AreOperands.terms place.frame (alloc.vec.Vec.deref terms)
  rw [deref_val] at hops
  have hro := walk_operands_spec h.setting h.ok hops (by
    intro pl hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    exact (h.part (hparts ▸ ha)).1) hw
  step with hro as ⟨r, hwk⟩
  obtain ⟨hr, hn⟩ := hwk
  cases hneed : r.need with
  | some pl =>
    rw [hneed] at hn
    obtain ⟨hm, hsl⟩ := hn
    rw [List.mem_map] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    simp only [spec_ok]
    obtain ⟨hv, hbelow, -⟩ := h.part (hparts ▸ ha)
    exact ⟨hv, hbelow, hsl, ⟨mode, terms.val, hwalk, hr⟩, hst.symm⟩
  | none =>
    rw [hneed] at hn
    simp only at hn ⊢
    have hc := conclude_spec h hwalk hr (by simpa using hn)
    step with hc as ⟨a, h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩

/-! ## Choices -/

theorem mem_parts_choose {d : Usize} {bs : alloc.vec.Vec Branch} {a : Usize} :
    a ∈ parts (.Choose d bs) ↔ a = d ∨ ∃ b ∈ bs.val, a = b.condition ∨ a = b.body := by
  simp only [parts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

theorem choose_spec (h : At plan request owners pending t place frame node scope) {d : Usize}
    {bs : alloc.vec.Vec Branch} (ht : node.term = .Choose d bs) (c : Choosing)
    (hc : ChoiceAt plan.program t.frames.val (keyAt plan.program t.frames.val place) node.ty
      t.entries.val (branchPlaces place.frame bs.val) (some ⟨place.frame, d⟩) c)
    (hopen : c.«end» = none) (hst : hasFrames state = false) :
    evaluation.choose plan.layout t place.frame d (alloc.vec.Vec.deref bs) c ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.choose
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨hdT, hbT⟩ := hty
  have hbody : ∀ a, a ∈ parts node.term → HasType plan.program a node.ty →
      BodyIs plan.program t.frames.val (keyAt plan.program t.frames.val place) node.ty
        ⟨place.frame, a⟩ := fun a ha hT =>
    ⟨(h.part ha).1, (h.part ha).2.1, (h.part ha).2.2, hT⟩
  have hd := hbody d (by rw [ht]; exact mem_parts_choose.mpr (.inl rfl)) hdT
  have hplaces : ∀ b ∈ branchPlaces place.frame bs.val,
      (Valid plan.program t.frames.val b.1 ∧ (keyAt plan.program t.frames.val b.1).Below
        (keyAt plan.program t.frames.val place)) ∧
      BodyIs plan.program t.frames.val (keyAt plan.program t.frames.val place) node.ty b.2 := by
    intro b hbm
    simp only [branchPlaces, List.mem_reverse, List.mem_map] at hbm
    obtain ⟨b', hb', rfl⟩ := hbm
    have hcond := h.part (a := b'.condition)
      (by rw [ht]; exact mem_parts_choose.mpr (.inr ⟨b', hb', .inl rfl⟩))
    exact ⟨⟨hcond.1, hcond.2.1⟩, hbody _
      (by rw [ht]; exact mem_parts_choose.mpr (.inr ⟨b', hb', .inr rfl⟩)) (hbT b' hb').2⟩
  have hat : AtBranches plan request owners pending (keyAt plan.program t.frames.val place)
      node.ty t (branchPlaces place.frame bs.val) (some ⟨place.frame, d⟩) c := by
    refine ⟨h.setting, h.ok, hc, hopen, ?_, fun b hbm => (hplaces b hbm).1.1,
      fun b hbm => (hplaces b hbm).2, fun pl hpl => ?_⟩
    · rw [branchPlaces_length]
      have := (h.setting.size.widths _ (List.mem_of_getElem? h.nodeAt)).1
      rw [ht] at this
      simp only [width] at this
      omega
    · injection hpl with hpl
      exact hpl ▸ hd
  have hbr := AreBranches.terms place.frame d (alloc.vec.Vec.deref bs)
  rw [deref_val] at hbr
  have hrb := read_branches_spec hbr hat
  step with hrb as ⟨s, hscan⟩
  obtain ⟨hc', hn⟩ := hscan
  cases hneed : s.need with
  | some pl =>
    rw [hneed] at hn
    obtain ⟨h1, h2, h3⟩ := hn
    simp only [spec_ok]
    have hpl : Valid plan.program t.frames.val pl ∧ (keyAt plan.program t.frames.val pl).Below
        (keyAt plan.program t.frames.val place) := by
      rcases h3 with h3 | ⟨b, hbm, rfl | rfl⟩
      · injection h3 with h3
        exact h3 ▸ ⟨hd.valid, hd.below⟩
      · exact (hplaces b hbm).1
      · exact ⟨(hplaces b hbm).2.valid, (hplaces b hbm).2.below⟩
    exact ⟨hpl.1, hpl.2, h2, ⟨d, bs, ht, h1, hc'⟩, hst.symm⟩
  | none =>
    rw [hneed] at hn
    simp only at hn ⊢
    cases hend : s.choosing.«end» with
    | none => exact absurd hend hn
    | some a =>
      simp only
      have hf := fold_branches_spec (T := node.ty) h.ok (alloc.vec.Vec.deref s.choosing.unsettled)
        a (hc'.wf a hend) (hc'.typed a hend) (by rw [deref_val]; exact hc'.scope)
        (by rw [deref_val]; exact hc'.bodies)
      step with hf as ⟨r, hr, hrT, hre⟩
      obtain ⟨places, hrd, hpl⟩ := hc'.reads
      refine ⟨hr, hrT, places, hrd, fun α hα => ?_⟩
      rw [ht]
      simp only [Rule]
      have hv := hc'.value α hα
      have hp := hpl α hα
      rw [hend] at hv hp
      refine ⟨?_, ?_⟩
      · rw [hre, deref_val, ← hv]; rfl
      · rw [List.append_nil] at hp
        exact hp.symm

/-! ## Probes and projections -/

theorem no_reads : (alloc.vec.Vec.new Read).length < Usize.max := by simp; scalar_tac

theorem probing_spec (h : At plan request owners pending t place frame node scope) {a : Usize}
    (ht : node.term = .Probe a) (hst : hasFrames state = false) :
    evaluation.probing plan.layout t ⟨place.frame, a⟩ ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.probing
  obtain ⟨hv, hbelow, -⟩ := h.part (a := a) (by rw [ht]; simp [parts])
  have hty := h.typed
  simp only [Typed, ht] at hty
  have hfind := find_spec h.setting h.ok hv
  step with hfind as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    exact ⟨hv, hbelow, ho, trivial, hst.symm⟩
  | some u =>
    obtain ⟨x, hx, hxp⟩ := ho
    simp only
    have hix := index_entry hx
    step with hix as ⟨x', hx'⟩
    subst hx'
    have hmem := List.mem_of_getElem? hx
    have hp := probe_spec _ x'.analysis (h.ok.wf x' hmem)
    step with hp as ⟨r, hrw, hrb, hrr⟩
    have := no_reads
    step as ⟨rs, hrs⟩
    refine ⟨hrw, fun v hv' => ?_, [(x'.place, true)], ?_, fun α hα => ?_⟩
    · obtain ⟨b, rfl⟩ := hrb v hv'
      exact ValueOfKind.valueIs ⟨_, rfl, .boolean⟩ hty.1
    · have := (Reads.nil t.entries.val).push hx true
      simpa [hrs] using this
    · rw [ht]
      refine ⟨?_, by rw [hxp]⟩
      rw [hrr, ← hxp, hα x' hmem]

theorem instance_of_spec (a : Analysis) :
    evaluation.instance_of a.outcome ⦃ r => r = instanceOf (reading a) ⦄ := by
  unfold evaluation.instance_of
  cases ho : a.outcome with
  | Value v =>
    cases v with
    | Item i => cases i <;> simp [instanceOf, reading, out, val, item, ho]
    | List es => simp [instanceOf, reading, out, val, ho]
  | Veto r => simp [instanceOf, reading, out, ho]

theorem label_place_spec (hs : Setting plan request owners) {φ : Usize} {inst : Frame} {d label : Usize}
    {definition : Definition} {f : Usize × Ty × Usize} (h1 : t.frames.val[φ.val]? = some inst)
    (h2 : scopeAt plan.program inst = some (.Definition d))
    (h3 : plan.program.definitions.val[d.val]? = some definition)
    (h4 : fieldOf definition label = some f) :
    evaluation.label_place plan.program t φ label ⦃ r => r = ⟨φ, f.2.2⟩ ⦄ := by
  unfold evaluation.label_place
  have hd := definition_at_spec (plan := plan) h1 h2
  step with hd as ⟨d', hd'⟩
  subst hd'
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp h3
  step as ⟨def', hdef⟩
  rw [he] at hdef
  subst hdef
  have hff := find_field_spec (Sized.fields hs.size h3) label
  step with hff as ⟨o, ho⟩
  cases hi : fieldIndex def' label with
  | none =>
    rw [fieldIndex_none hi] at h4
    simp at h4
  | some l =>
    obtain ⟨g, hg, hg', -⟩ := fieldIndex_some hi
    rw [h4] at hg'
    have hfg := Option.some.inj hg'
    subst hfg
    rw [hi, Option.map_eq_some_iff] at ho
    obtain ⟨u, rfl, hu⟩ := ho
    simp only
    exact field_place_spec h1 h2 h3 (by rw [hu]; exact hg)

/-- A value that is of an instance type is an instance of one of its definitions. A row is of an
instance made later. -/
theorem instance_value {p : Program} {frames : List Frame} {key : Key} {v : Value} {T : Ty}
    {ds : alloc.vec.Vec Usize} (h : ValueIs p frames key v T) (hl : T.list = none)
    (hb : BaseFits T.base (.Instance ds)) : ∃ i inst d, v = .Item (.Instance i) ∧
      frames[i.val]? = some inst ∧ scopeAt p inst = some (.Definition d) ∧ d ∈ ds.val ∧
      (¬ Rowless T → key.inst < i.val) := by
  cases h with
  | list hn => exact absurd hl hn
  | item hl' hi =>
    unfold Rowless
    generalize T.base = b at hb hi ⊢
    cases hb with
    | instance' hsub =>
      cases hi with
      | boolean hk => simp [baseKind] at hk
      | number hk => simp [baseKind] at hk
      | ratio hk => simp [baseKind] at hk
      | instance' hf hs hd =>
        exact ⟨_, _, _, rfl, hf, hs, hsub _ hd, fun hn => absurd (by simp) hn⟩
    | rowInstance hm =>
      cases hi with
      | boolean hk => simp [baseKind] at hk
      | number hk => simp [baseKind] at hk
      | ratio hk => simp [baseKind] at hk
      | row hf hs hlt => exact ⟨_, _, _, rfl, hf, hs, hm, fun _ => hlt⟩

theorem project_spec (h : At plan request owners pending t place frame node scope) {a label : Usize}
    {ds : alloc.vec.Vec Usize} (ht : node.term = .Project a label ds)
    (hst : hasFrames state = false) :
    evaluation.project plan.program plan.layout t ⟨place.frame, a⟩ label ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.project
  obtain ⟨hv, hbelow, hinst'⟩ := h.part (a := a) (by rw [ht]; simp [parts])
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨⟨operand, hop, hlists, hbase⟩, hfields⟩ := hty
  have hrk := h.ranked.2
  simp only [ht] at hrk
  obtain ⟨operand', hop', hrk⟩ := hrk
  rw [hop] at hop'
  cases hop'
  have hfind := find_spec h.setting h.ok hv
  step with hfind as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    exact ⟨hv, hbelow, ho, trivial, hst.symm⟩
  | some u =>
    obtain ⟨x, hx, hxp⟩ := ho
    have hmem := List.mem_of_getElem? hx
    simp only
    unfold evaluation.project_instance
    have hix := index_entry hx
    step with hix as ⟨x', hx'⟩
    subst hx'
    have hio := instance_of_spec x'.analysis
    step with hio as ⟨oi, hoi⟩
    have hread1 : Reads t.entries.val [⟨u, true⟩] [(⟨place.frame, a⟩, true)] := by
      have := (Reads.nil t.entries.val).push hx true
      rw [hxp] at this
      simpa using this
    have hroom := no_reads
    cases hii : instanceOf (reading x'.analysis) with
    | none =>
      rw [hii] at hoi
      subst hoi
      simp only
      step as ⟨a', ha'⟩
      subst ha'
      step as ⟨rs, hrs⟩
      refine ⟨h.ok.wf x' hmem, ?_, [(⟨place.frame, a⟩, true)], by simpa [hrs] using hread1,
        fun α hα => ?_⟩
      · intro v hv'
        exfalso
        have hnode : plan.program.terms.val[x'.place.term.val]? = some operand := by
          rw [hxp]; exact hop
        obtain ⟨i, -, -, hi, -⟩ := instance_value (h.ok.typed x' hmem operand hnode v hv') hlists
          hbase
        subst hi
        unfold instanceOf reading at hii
        rw [hv'] at hii
        simp [out, val, item] at hii
      · rw [ht]
        have hαx : α ⟨place.frame, a⟩ = reading x'.analysis := by rw [← hxp]; exact hα x' hmem
        simp only [Rule, ProjectRule, hαx, hii]
        trivial
    | some i =>
      rw [hii] at hoi
      subst hoi
      simp only
      -- the instance is of one of the definitions
      have hval : ∃ v, x'.analysis.outcome = .Value v := by
        cases hox : x'.analysis.outcome with
        | Veto r => simp [instanceOf, reading, out, hox] at hii
        | Value v => exact ⟨v, rfl⟩
      obtain ⟨v, hval⟩ := hval
      have hnode : plan.program.terms.val[x'.place.term.val]? = some operand := by
        rw [hxp]; exact hop
      obtain ⟨i', inst, d, hv', hinst, hinstS, hd, hlater⟩ :=
        instance_value (h.ok.typed x' hmem operand hnode v hval) hlists hbase
      have hii' : i' = i := by
        subst hv'
        simpa [instanceOf, reading, out, val, item, hval] using hii
      subst hii'
      rw [hxp, hinst'] at hlater
      obtain ⟨definition, f, hdef, hfo, hsubT, hrow⟩ := hfields d hd
      obtain ⟨definition', f', hdef', hfo', hrank'⟩ := hrk d hd
      rw [hdef] at hdef'
      have e1 := Option.some.inj hdef'
      subst e1
      rw [hfo] at hfo'
      have e2 := Option.some.inj hfo'
      subst e2
      have hlp := label_place_spec h.setting (plan := plan) hinst hinstS hdef hfo
      step with hlp as ⟨pl, hpl⟩
      subst hpl
      obtain ⟨scope', hfo'⟩ := h.ok.made.each _ _ hinst
      have hscope' : scope' = .Definition d := by
        have := hfo'.atScope
        rw [hinstS] at this
        exact (Option.some.inj this).symm
      subst hscope'
      have hfm : f ∈ fields definition := by
        unfold fieldOf at hfo
        exact List.mem_of_find?_eq_some hfo
      have hown : inst.instance = i' := by
        have := hfo'.own d rfl
        scalar_tac
      have hinstScope : inst.scope = definition.scope := by
        obtain ⟨inst', def', g1, g2, g3, g4, -⟩ := hfo'.instance' d rfl
        rw [hdef] at g3
        have e3 := Option.some.inj g3
        subst e3
        rw [hown, hinst] at g1
        have e4 := Option.some.inj g1
        subst e4
        exact g4
      obtain ⟨hfv, n, hn, hnT⟩ := field_valid h.setting hinst hinstScope hdef hfm
      have hfb : (keyAt plan.program t.frames.val ⟨i', f.2.2⟩).Below
          (keyAt plan.program t.frames.val place) := by
        obtain ⟨n', hn', hr⟩ := hrank'
        rcases hr with hr | ⟨hnr, hr⟩
        · exact h.lower hinst ⟨n', hn', hr⟩ le_rfl
        · have hl := hlater hnr
          rw [h.key] at hl ⊢
          rw [keyAt_eq (pl := ⟨i', f.2.2⟩) hinst hn']
          have := congrArg UScalar.val hr
          have := congrArg UScalar.val hown
          unfold Key.Below
          unfold keyOf at hl ⊢
          simp only at hl ⊢
          omega
      unfold evaluation.project_field
      have hfind2 := find_spec h.setting h.ok hfv
      step with hfind2 as ⟨o2, ho2⟩
      cases o2 with
      | none =>
        simp only [spec_ok]
        exact ⟨hfv, hfb, ho2, trivial, hst.symm⟩
      | some u2 =>
        obtain ⟨y, hy, hyp⟩ := ho2
        have hymem := List.mem_of_getElem? hy
        simp only
        have hix1 := index_entry hx
        step with hix1 as ⟨x'', hx''⟩
        subst hx''
        have hix2 := index_entry hy
        step with hix2 as ⟨y', hy'⟩
        subst hy'
        have hdep := dependent_spec _ h.ok.card x''.analysis y'.analysis (h.ok.wf _ hmem)
          (h.ok.wf _ hymem)
        step with hdep as ⟨r, hrw, hro, hrr⟩
        step as ⟨v1, hv1⟩
        have : v1.length < Usize.max := by simp [hv1]; scalar_tac
        step as ⟨v2, hv2⟩
        refine ⟨hrw, ?_, [(⟨place.frame, a⟩, true), (⟨i', f.2.2⟩, true)], ?_, fun α hα => ?_⟩
        · rw [hro]
          exact ((h.ok.typed y' hymem n (by rw [hyp]; exact hn)).subtype hnT).lift
            (fun _ hx => hx.trans (hyp ▸ hfb)) hsubT (.inl hrow)
        · have h2 := hread1.push hy true
          rw [hyp] at h2
          simpa [hv2, hv1] using h2
        · rw [ht]
          have hαx : α ⟨place.frame, a⟩ = reading x''.analysis := by
            rw [← hxp]; exact hα x'' hmem
          have hαy : α ⟨i', f.2.2⟩ = reading y'.analysis := by rw [← hyp]; exact hα y' hymem
          simp only [Rule, ProjectRule, hαx, hii]
          exact ⟨definition, f, definitionAt_of hinst hinstS hdef, hfo, by rw [hrr, hαy], rfl⟩

end Lemma.Proofs
