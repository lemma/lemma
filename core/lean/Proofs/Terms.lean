import Proofs.Measures
import Proofs.Stricts

/-! The rules of operators, choices, probes and projections. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table evaluation.walks evaluation.choices evaluation evaluation.steps evaluation.rules evaluation.parameters evaluation.elements evaluation.quantities evaluation.machine Specification

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner} {pending : List Place}
  {t : evaluation.table.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

/-! ## Strict operators and junctions -/

theorem walk_parts {term : Term} {mode : Mode} {terms : List Usize}
    (h : walkOf term = some (mode, terms)) : parts term = terms := by
  cases term with
  | Sized op es sizing =>
    cases sizing with
    | Keep j => simp [walkOf] at h; simp [parts, ← h.2]
    | Fresh family owner =>
      cases owner with
      | none => simp [walkOf] at h; simp [parts, ← h.2]
      | some e => simp [walkOf] at h
  | Primitive op es => simp [walkOf] at h; simp [parts, ← h.2]
  | Junction β es => simp [walkOf] at h; simp [parts, ← h.2]
  | _ => simp [walkOf] at h

/-- 7.4: what a strict operator is of the operands that a walk has read. -/
theorem strict_walk_spec (h : At plan request owners pending t place frame node scope)
    {es : List Usize} (hes : ∀ a ∈ es, a ∈ parts node.term) {w : Walk}
    (hw : WalkAt .Strict t.entries.val (es.map (⟨place.frame, ·⟩)) w)
    (hend : w.reads.val.length = es.length ∨ w.stopped = true) (strictly : evaluation.steps.Strictly)
    {f : List Val → Out}
    (hvalue : ∀ vs : Slice Value, List.Forall₂ (fun e v => ∃ n,
        plan.program.terms.val[e.val]? = some n ∧ ValueIs plan.program t.frames.val
          (keyAt plan.program t.frames.val place) v n.ty) es vs.val →
      evaluation.steps.strict_value strictly vs ⦃ o => WfOutcome (placesOf plan.program t.frames.val) o ∧
        OutcomeIs plan.program t.frames.val (keyAt plan.program t.frames.val place) o node.ty ∧
        out o = f (vs.val.map val) ⦄)
    (hrule : ∀ α, Agree t.entries.val α →
      Rule plan.program request t.frames.val α place
        (strict ((es.map (⟨place.frame, ·⟩ : Usize → Place)).map α) f)
        (primitiveReads α (es.map (⟨place.frame, ·⟩))) node.term) :
    (do
      let s ← evaluation.analyses.strict_all (alloc.vec.Vec.deref t.entries) (alloc.vec.Vec.deref w.reads)
      evaluation.steps.strict_analysis s strictly) ⦃ a =>
      Wf (placesOf plan.program t.frames.val) a ∧
      OutcomeIs plan.program t.frames.val (keyAt plan.program t.frames.val place)
        a.outcome node.ty ∧
      Ruled plan.program request t.frames.val t.entries.val place (reading a) w.reads.val
        node.term ⦄ := by
  have hin := hw.inRange
  have hend' : w.reads.val.length =
      (es.map (⟨place.frame, ·⟩ : Usize → Place)).length ∨ w.stopped = true := by
    simpa using hend
  obtain ⟨places, hplaces, hended⟩ := hw.ended hend'
  have hread := hw.readUntil
  have hrs := analysesOf_reading hin
  have hall := strict_all_spec _ h.ok.card (alloc.vec.Vec.deref t.entries)
    (alloc.vec.Vec.deref w.reads) (by simpa using hin) (by simpa using h.ok.wf)
  step with hall as ⟨s, hst⟩
  rw [deref_val, deref_val] at hst
  have hsa := strict_analysis_spec strictly hst (f := f)
    (Q := fun o => OutcomeIs plan.program t.frames.val
      (keyAt plan.program t.frames.val place) o node.ty) (fun _ => OutcomeIs.veto)
    (fun hvs => by
      have hv := hvalue (alloc.vec.Vec.deref s.values)
        (by rw [deref_val]; exact h.operands hes (hst.entries hw hend' hvs))
      rwa [deref_val] at hv)
    (by rw [hrs]; exact hread)
  step with hsa as ⟨a, haw, haT, har⟩
  refine ⟨haw, haT, places, hplaces, fun α hα => ?_⟩
  obtain ⟨h1, h2⟩ := hended α hα
  have hr := hrule α hα
  unfold primitiveReads at hr
  simp only [StopsAt, EndsAt] at h1 h2 hread
  rw [h2, strict, h1] at hr
  rw [har, strict, hrs, hread]
  exact hr

theorem conclude_spec (h : At plan request owners pending t place frame node scope) {mode : Mode}
    {terms : List Usize} (hwalk : walkOf node.term = some (mode, terms)) {w : Walk}
    (hw : WalkAt mode t.entries.val (terms.map (⟨place.frame, ·⟩)) w)
    (hend : w.reads.val.length = terms.length ∨ w.stopped = true) :
    evaluation.steps.conclude t node.term (alloc.vec.Vec.deref w.reads) ⦃ a =>
      Wf (placesOf plan.program t.frames.val) a ∧
      OutcomeIs plan.program t.frames.val (keyAt plan.program t.frames.val place)
        a.outcome node.ty ∧
      Ruled plan.program request t.frames.val t.entries.val place (reading a) w.reads.val
        node.term ⦄ := by
  unfold evaluation.steps.conclude
  have hty := h.typed
  have hparts := walk_parts hwalk
  unfold Typed at hty
  cases hterm : node.term with
  | Primitive op es =>
    rw [hterm] at hwalk hparts hty
    simp only [walkOf, Option.some.injEq, Prod.mk.injEq] at hwalk
    obtain ⟨rfl, rfl⟩ := hwalk
    have hpart : ∀ a ∈ es.val, a ∈ parts node.term := fun a ha => by rw [hterm, hparts]; exact ha
    have hs := strict_walk_spec h hpart hw hend (.Apply op)
      (fun vs hvs => primitive_outcome _ hty (fun a ha => h.lengths (hpart a ha))
        (fun _ _ _ _ hn hx => rangeLast_of h.setting.premises hn hx) vs hvs)
      fun α _ => by rw [hterm]; exact ⟨rfl, rfl⟩
    rw [hterm] at hs
    exact hs
  | Sized op es sizing =>
    rw [hterm] at hwalk hparts hty
    have hfresh : ∀ family e, sizing = .Fresh family e → e = none := by
      rintro family e rfl
      cases e with
      | none => rfl
      | some e => simp [walkOf] at hwalk
    have hwalk' : mode = .Strict ∧ terms = es.val := by
      cases sizing with
      | Keep j => simpa [walkOf, eq_comm] using hwalk
      | Fresh family e =>
        obtain rfl := hfresh family e rfl
        simpa [walkOf, eq_comm] using hwalk
    obtain ⟨rfl, rfl⟩ := hwalk'
    have hpart : ∀ a ∈ es.val, a ∈ parts node.term := fun a ha => by rw [hterm, hparts]; exact ha
    have hnone : ∀ family e m, sizing = .Fresh family e → IsMeasure node.ty m →
        OwnerIs plan.program t.frames.val m none := by
      intro family e m hs hm
      obtain rfl := hfresh family e hs
      obtain ⟨m', hm', hT⟩ := hty
      obtain rfl : m' = m := by simpa using hm'.2.symm.trans hm.2
      rw [hs] at hT
      rcases MadeTyped.cases hT.2 with (⟨ho, -⟩ | ⟨-, -, ho⟩) | ⟨-, -, ho⟩
      · exact .unowned (.inr ho)
      · exact .unowned ho
      · exact .unowned ho
    have hs := strict_walk_spec h hpart hw hend (.Sized op sizing none)
      (fun vs hvs => apply_sized_spec _ hty none hnone vs hvs) fun α _ => by
        rw [hterm]
        cases sizing with
        | Keep j => rfl
        | Fresh family e =>
          obtain rfl := hfresh family e rfl
          rfl
    rw [hterm] at hs
    exact hs
  | Junction β es =>
    rw [hterm] at hwalk hty
    simp only [walkOf, Option.some.injEq, Prod.mk.injEq] at hwalk
    obtain ⟨rfl, rfl⟩ := hwalk
    have hread := hw.readUntil
    obtain ⟨places, hplaces, hended⟩ := hw.ended (by simpa using hend)
    have hja := junction_analysis_spec _ h.ok.card β
      (alloc.vec.Vec.deref t.entries) (alloc.vec.Vec.deref w.reads)
      (by simpa using hw.inRange) (by simpa using h.ok.wf)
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
  | _ => rw [hterm] at hwalk; simp [walkOf] at hwalk

/-- A term that is a walk reads what the walk does. -/
theorem walk_needs {mode : Mode} {terms : List Usize} (hwalk : walkOf node.term = some (mode, terms))
    {pl : Place} (hn : WalkNeeds mode t.entries.val (terms.map (⟨place.frame, ·⟩)) pl) :
    Needs plan request t place node.term pl := by
  intro more α a reads _ hα hrule
  cases hterm : node.term with
  | Primitive op es =>
    rw [hterm] at hwalk hrule
    simp only [walkOf, Option.some.injEq, Prod.mk.injEq] at hwalk
    obtain ⟨rfl, rfl⟩ := hwalk
    obtain ⟨-, rfl⟩ := hrule
    exact hn α hα
  | Sized op es sizing =>
    rw [hterm] at hwalk hrule
    cases sizing with
    | Keep j =>
      simp only [walkOf, Option.some.injEq, Prod.mk.injEq] at hwalk
      obtain ⟨rfl, rfl⟩ := hwalk
      simp only [Rule, SizedRule, Prod.mk.injEq] at hrule
      rw [hrule.2]
      exact hn α hα
    | Fresh family e =>
      cases e with
      | some e => simp [walkOf] at hwalk
      | none =>
        simp only [walkOf, Option.some.injEq, Prod.mk.injEq] at hwalk
        obtain ⟨rfl, rfl⟩ := hwalk
        simp only [Rule, SizedRule, Prod.mk.injEq] at hrule
        rw [hrule.2]
        exact hn α hα
  | Junction β es =>
    rw [hterm] at hwalk hrule
    simp only [walkOf, Option.some.injEq, Prod.mk.injEq] at hwalk
    obtain ⟨rfl, rfl⟩ := hwalk
    obtain ⟨-, rfl⟩ := hrule
    exact hn α hα
  | _ => rw [hterm] at hwalk; simp [walkOf] at hwalk

theorem operands_spec (h : At plan request owners pending t place frame node scope) {mode : Mode}
    (terms : alloc.vec.Vec Usize) (hwalk : walkOf node.term = some (mode, terms.val)) (w : Walk)
    (hw : WalkAt mode t.entries.val (terms.val.map (⟨place.frame, ·⟩)) w)
    (hst : hasFrames state = false) :
    evaluation.steps.operands plan.layout t node.term mode place.frame (alloc.vec.Vec.deref terms) w ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.steps.operands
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
    obtain ⟨hm, hsl, hnd⟩ := hn
    rw [List.mem_map] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    simp only [spec_ok]
    obtain ⟨hv, hbelow, -⟩ := h.part (hparts ▸ ha)
    exact ⟨hv, hbelow, hsl, ⟨mode, terms.val, hwalk, hr⟩, hst.symm, walk_needs hwalk hnd⟩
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
    evaluation.rules.choose plan.layout t place.frame d (alloc.vec.Vec.deref bs) c ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.rules.choose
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
    obtain ⟨h1, h2, h3, h4⟩ := hn
    simp only [spec_ok]
    have hpl : Valid plan.program t.frames.val pl ∧ (keyAt plan.program t.frames.val pl).Below
        (keyAt plan.program t.frames.val place) := by
      rcases h3 with h3 | ⟨b, hbm, rfl | rfl⟩
      · injection h3 with h3
        exact h3 ▸ ⟨hd.valid, hd.below⟩
      · exact (hplaces b hbm).1
      · exact ⟨(hplaces b hbm).2.valid, (hplaces b hbm).2.below⟩
    refine ⟨hpl.1, hpl.2, h2, ⟨d, bs, ht, h1, hc'⟩, hst.symm, fun more α a reads _ hα hrule => ?_⟩
    rw [ht] at hrule
    obtain ⟨-, rfl⟩ := hrule
    exact h4 α hα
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
    evaluation.rules.probing plan.layout t ⟨place.frame, a⟩ ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.rules.probing
  obtain ⟨hv, hbelow, -⟩ := h.part (a := a) (by rw [ht]; simp [parts])
  have hty := h.typed
  simp only [Typed, ht] at hty
  have hfind := find_spec h.setting h.ok hv
  step with hfind as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨hv, hbelow, ho, trivial, hst.symm, fun more α a reads _ _ hrule => ?_⟩
    rw [ht] at hrule
    obtain ⟨-, rfl⟩ := hrule
    exact ⟨true, List.mem_cons_self⟩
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

theorem label_place_spec (hs : Setting plan request owners) {φ : Usize} {inst : Frame} {d label : Usize}
    {definition : Definition} {f : Usize × Ty × Usize} (h1 : t.frames.val[φ.val]? = some inst)
    (h2 : scopeAt plan.program inst = some (.Definition d))
    (h3 : plan.program.definitions.val[d.val]? = some definition)
    (h4 : fieldOf definition label = some f) :
    evaluation.rules.label_place plan.program t φ label ⦃ r => r = ⟨φ, f.2.2⟩ ⦄ := by
  unfold evaluation.rules.label_place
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

/-- 6.3: the values of a type of a definition are values of the type it is lifted to. -/
theorem lift_within {p : Program} {e : Usize} {definition : Definition} {T T' : Ty}
    (h : LiftFits p e definition T T') :
    ListFits T.list T'.list ∧ BaseWithin T.base T'.base ∧ Rowless T' := by
  have howned : ∀ a b, LiftOwned p e definition a b → OwnedWithin a b := by
    intro a b ho
    unfold LiftOwned at ho
    split at ho
    · rcases ho with ho | ⟨path', before, after, ho, hd, -⟩
      · rw [ho]
        exact .several
      · rw [ho]
        exact .by' hd
    · exact ownedFits_within ho
  unfold LiftFits at h
  split at h
  · next m hm =>
    obtain ⟨hl, m', hm', hu, ho⟩ := h
    refine ⟨hl, ?_, fun d hd => by rw [hm'] at hd; cases hd⟩
    rw [hm, hm']
    exact .measure hu (howned _ _ ho)
  · next m hm =>
    obtain ⟨hl, m', hm', hu, ho⟩ := h
    refine ⟨hl, ?_, fun d hd => by rw [hm'] at hd; cases hd⟩
    rw [hm, hm']
    exact .range hu (howned _ _ ho)
  · exact ⟨h.1.1, .fits h.1.2, h.2⟩

/-- The instance frame of the instance of a frame is not deeper. -/
theorem At.ownDepth (h : At plan request owners pending t place frame node scope) :
    ∃ own, t.frames.val[frame.instance.val]? = some own ∧ own.depth.val ≤ frame.depth.val := by
  cases hd : definitionOf scope with
  | some d =>
    obtain ⟨own, definition, h1, -, -, -, -, h2⟩ := h.frameOk.instance' d hd
    exact ⟨own, h1, h2⟩
  | none =>
    have hr : scope = .Root := by cases scope <;> simp [definitionOf] at hd ⊢
    have hi := h.frameOk.deep.first hr
    obtain ⟨definition, k, f1, g1, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, -⟩ :=
      h.ok.made.root.instance'.exists'
    have hat : scopeAt plan.program g1 = some (.Definition plan.program.root) := by
      unfold scopeAt
      rw [q6]
      exact (premises_definition h.setting.premises q1).1.1
    obtain ⟨s, hfo⟩ := h.ok.made.each _ _ q4
    have hs : s = .Definition plan.program.root := by
      have := hfo.atScope
      rw [hat] at this
      exact (Option.some.inj this).symm
    have h0 := hfo.deep.root _ hs q10
    refine ⟨g1, ?_, by omega⟩
    rw [hi]
    simpa using q4

/-- 6.2, pass-through: the instance that an implicit gives, where its bindings are all
applications, is less deep than the provider terms that read it. -/
theorem At.passed (h : At plan request owners pending t place frame node scope) {a : Usize}
    {operand : Node} (hop : plan.program.terms.val[a.val]? = some operand)
    (hpass : Passed plan.program (rankingOf plan.program) node operand) {x : Entry} (hx : x ∈ t.entries.val)
    (hxp : x.place = ⟨place.frame, a⟩) {i : Usize}
    (hi : instanceOf (reading x.analysis) = some i) {inst : Frame}
    (hinst : t.frames.val[i.val]? = some inst) : inst.depth.val < frame.depth.val := by
  obtain ⟨⟨d, hprov⟩, g, im, hog, hg, happ⟩ := hpass
  rw [h.scopeIs] at hprov
  obtain rfl := Option.some.inj hprov
  have hdep := h.frameOk.deep.provider d rfl
  -- the rule of the implicit
  obtain ⟨n, hn, places, -, hrule⟩ := h.ok.ruled x hx
  rw [hxp, hop] at hn
  obtain rfl := Option.some.inj hn
  have hr := hrule _ h.ok.agree
  simp only [hog, Rule] at hr
  obtain ⟨f, b, hf, hb, hr⟩ := hr
  rw [hxp, h.frameAt] at hf
  obtain rfl := Option.some.inj hf
  -- an application that gives the instance is in an earlier frame
  have key : ∀ pl : Place, IsApply plan.program pl.term → pl.frame.val < place.frame.val →
      reading x.analysis = analysisAt t.entries.val pl → inst.depth.val < frame.depth.val := by
    intro pl happly hlt heq
    obtain ⟨y, hy, hyp⟩ : ∃ y ∈ t.entries.val, y.place = pl := by
      unfold analysisAt at heq
      cases hfy : t.entries.val.find? (fun e => e.place = pl) with
      | none =>
        rw [hfy] at heq
        rw [heq] at hi
        simp [instanceOf, fixed] at hi
      | some y => exact ⟨y, List.mem_of_find?_eq_some hfy, by simpa using List.find?_some hfy⟩
    have hyr := h.ok.agree y hy
    rw [hyp, ← heq] at hyr
    obtain ⟨n, application, hna, hta⟩ := happly
    obtain ⟨n', hn', places', -, hrule'⟩ := h.ok.ruled y hy
    rw [hyp, hna] at hn'
    obtain rfl := Option.some.inj hn'
    have hr' := hrule' _ h.ok.agree
    simp only [hta, Rule, ApplyRule] at hr'
    obtain ⟨_, i', -, hval, -, hisi⟩ := hr'
    have hii : i' = i := by
      rw [hyr, hval] at hi
      simpa [instanceOf, settledValue] using hi
    subst hii
    obtain ⟨definition, k, f1, g1, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, -⟩ := hisi.exists'
    rw [hinst] at q4
    obtain rfl := Option.some.inj q4
    have hat : scopeAt plan.program inst = some (.Definition application.definition) := by
      unfold scopeAt
      rw [q6]
      exact (premises_definition h.setting.premises q1).1.1
    obtain ⟨s, hfo⟩ := h.ok.made.each _ _ hinst
    have hs : s = .Definition application.definition := by
      have := hfo.atScope
      rw [hat] at this
      exact (Option.some.inj this).symm
    have := hfo.deep.application _ y.place hs (by rw [q10])
    rw [hyp] at this
    omega
  cases b with
  | Root =>
    obtain ⟨im', hg', hfol⟩ := hr
    obtain ⟨-, ⟨ir, hir, -, hap⟩, -⟩ := premises_implicit h.setting.premises hg'
    rw [hg] at hir
    obtain rfl := Option.some.inj hir
    refine key ⟨0#usize, im'.root⟩ (hap happ) ?_ hfol.1
    by_contra hz
    obtain ⟨f0, hf0, hfs, -⟩ := h.ok.made.root.root
    have hz' : place.frame.val = 0 := by
      have : (0#usize).val = 0 := by simp
      simp only [this] at hz
      omega
    have hff := h.frameAt
    rw [hz', hf0] at hff
    obtain rfl := Option.some.inj hff
    have h0 := (premises_root h.setting.premises).1.1
    have hat := h.frameOk.atScope
    rw [scopeAt, hfs] at hat
    simp only [show (0#usize).val = 0 by simp] at hat
    rw [h0] at hat
    simp at hat
  | Place pl =>
    obtain ⟨-, -, -, -, -, u, hu, ir, hir, -, hap⟩ := h.frameOk.bindings.bound g.val pl hb
    rw [hu, hg] at hir
    obtain rfl := Option.some.inj hir
    exact key pl (hap happ) (h.frameOk.deep.bindings g.val pl hb) hr.1

theorem project_spec (h : At plan request owners pending t place frame node scope) {a label : Usize}
    {ds : alloc.vec.Vec Usize} (ht : node.term = .Project a label ds)
    (hst : hasFrames state = false) :
    evaluation.rules.project plan.program plan.layout t ⟨place.frame, a⟩ label ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.rules.project
  obtain ⟨hv, hbelow, hinst'⟩ := h.part (a := a) (by rw [ht]; simp [parts])
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨⟨operand, hop, hlists, hbase⟩, hfields⟩ := hty
  have hrk := h.ranked.2
  simp only [ht] at hrk
  have hfind := find_spec h.setting h.ok hv
  step with hfind as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨hv, hbelow, ho, trivial, hst.symm, fun more α a reads _ _ hrule => ?_⟩
    rw [ht] at hrule
    simp only [Rule, ProjectRule] at hrule
    split at hrule
    · obtain ⟨-, rfl⟩ := hrule
      exact ⟨true, List.mem_cons_self⟩
    · obtain ⟨-, -, -, -, -, rfl⟩ := hrule
      exact ⟨true, List.mem_cons_self⟩
  | some u =>
    obtain ⟨x, hx, hxp⟩ := ho
    have hmem := List.mem_of_getElem? hx
    simp only
    unfold evaluation.rules.project_instance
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
      obtain ⟨definition, f, hdef, hfo, hlift⟩ := hfields d hd
      obtain ⟨hlist, hwithin, hrow⟩ := lift_within hlift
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
        rcases hr with hr | ⟨⟨operand', hop', hnr⟩, hr⟩
        · exact h.lower hinst ⟨n', hn', hr⟩ le_rfl
        · rw [hop] at hop'
          obtain rfl := Option.some.inj hop'
          have hl : (keyOf plan.program place.term frame).inst < i'.val ∧ inst.depth.val ≤ frame.depth.val ∨
              inst.depth.val < frame.depth.val := by
            rcases hnr with hnr | hnr
            · obtain ⟨pl, j, horigin, hpl⟩ := hlater hnr
              have hmade := h.ok.made.tree.atDefinition hinst hinstS
              rw [horigin] at hmade
              obtain ⟨-, -, -, -, -, -, -, -, hl, -⟩ := hmade
              obtain ⟨caller, hc, hd'⟩ := hfo'.deep.row d pl j rfl horigin
              obtain ⟨own, g1, g2⟩ := h.ownDepth
              rw [h.key] at hpl
              simp only [keyOf] at hpl
              rw [hpl, g1] at hc
              obtain rfl := Option.some.inj hc
              exact .inl ⟨by simp only [keyOf]; omega, hd' ▸ g2⟩
            · exact .inr (h.passed hop hnr hmem hxp hii hinst)
          rw [h.key]
          rw [keyAt_eq (pl := ⟨i', f.2.2⟩) hinst]
          have hln := levelAt_eq hn'
          have := congrArg UScalar.val hr
          have := congrArg UScalar.val hown
          unfold Key.Below
          unfold keyOf at hl ⊢
          simp only [hln] at hl ⊢
          omega
      unfold evaluation.steps.project_field
      have hfind2 := find_spec h.setting h.ok hfv
      step with hfind2 as ⟨o2, ho2⟩
      cases o2 with
      | none =>
        simp only [spec_ok]
        refine ⟨hfv, hfb, ho2, trivial, hst.symm, fun more α r reads _ hα hrule => ?_⟩
        rw [ht] at hrule
        have hαx : α ⟨place.frame, a⟩ = reading x'.analysis := by
          rw [← hxp]; exact hα x' hmem
        simp only [Rule, ProjectRule, hαx, hii] at hrule
        obtain ⟨definition', f', r1, r2, -, rfl⟩ := hrule
        obtain rfl := Option.some.inj
          (r1.symm.trans (definitionAt_extend more (definitionAt_of hinst hinstS hdef)))
        obtain rfl := Option.some.inj (r2.symm.trans hfo)
        exact ⟨true, by simp⟩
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
          exact fun v hv => ((h.ok.typed y' hymem n (by rw [hyp]; exact hn)).subtype hnT v hv).within
            (fun _ hx => hx.trans (hyp ▸ hfb)) hlist hwithin (.inl hrow)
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
