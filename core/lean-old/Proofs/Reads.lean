import Proofs.Measures
import Proofs.Steps

/-! The rules of literals and of reads. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table evaluation.walks evaluation.choices evaluation evaluation.steps evaluation.rules evaluation.parameters evaluation.elements evaluation.quantities evaluation.machine Specification

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner} {pending : List Place}
  {t : evaluation.table.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

theorem alone_spec {a : Outcome} (hw : Wf (needsOf plan.program t.frames.val) a)
    (hT : OutcomeIs plan.program t.frames.val (keyAt plan.program t.frames.val place) a node.ty)
    (hr : ∀ α, Rule plan.program request t.frames.val α place (out a) [] node.term) :
    evaluation.steps.alone a ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.steps.alone
  simp only [spec_ok]
  exact ⟨hw, hT, [], by simpa using Reads.nil _, fun α _ => hr α⟩

theorem literal_spec (v : Value) (hv : ValueIs plan.program t.frames.val
      (keyAt plan.program t.frames.val place) v node.ty)
    (hr : ∀ α, Rule plan.program request t.frames.val α place (.value (val v)) [] node.term) :
    evaluation.steps.alone (.Value v) ⦃ r => StepOk plan request t place node state r ⦄ := by
  refine alone_spec (wf_value _ _) (fun v' hv' => ?_) hr
  injection hv' with hv'
  exact hv' ▸ hv

theorem item_spec (i : Item) (hv : ValueIs plan.program t.frames.val
      (keyAt plan.program t.frames.val place) (.Item i) node.ty)
    (hr : ∀ α, Rule plan.program request t.frames.val α place (.value (item i)) [] node.term) :
    (do let a ← evaluation.outcomes.item_outcome i
        evaluation.steps.alone a) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hi : evaluation.outcomes.item_outcome i = ok (.Value (.Item i)) := rfl
  rw [hi]
  simp only [Std.bind_ok]
  exact literal_spec _ hv hr

theorem subtype_trans {a b c : Ty} (h1 : Specification.Subtype a b) (h2 : Specification.Subtype b c) :
    Specification.Subtype a c := by
  refine ⟨?_, baseFits_trans h1.2 h2.2⟩
  have a1 := h1.1
  have a2 := h2.1
  unfold ListFits at *
  cases ha : a.list <;> cases hb : b.list <;> cases hc : c.list <;> simp_all
  omega

theorem read_spec (h : At plan request owners pending t place frame node scope) {l : Usize}
    (ht : node.term = .Read l) (hst : hasFrames state = false) :
    (do let p ← evaluation.rules.field_place plan.program t frame.instance l
        evaluation.steps.following plan.layout t p) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨definition, f, hsd, hf, hsub⟩ := hty
  have hrk := h.ranked.2
  simp only [ht] at hrk
  obtain ⟨definition', f', hsd', hf', hbelow⟩ := hrk
  rw [hsd] at hsd'
  obtain rfl := Option.some.inj hsd'
  rw [hf] at hf'
  obtain rfl := Option.some.inj hf'
  -- the definition of the scope
  unfold scopeDefinition at hsd
  rw [h.scopeIs] at hsd
  simp only [Option.bind_eq_bind, Option.bind_some] at hsd
  cases hdo : definitionOf scope with
  | none => rw [hdo] at hsd; simp at hsd
  | some d =>
    rw [hdo] at hsd
    simp only [Option.bind_some] at hsd
    obtain ⟨inst, definition', hinst, hdef, hscope, hat⟩ := h.instance' hdo
    rw [hsd] at hdef
    obtain rfl := Option.some.inj hdef
    have hfp := field_place_spec (plan := plan) hinst hat hsd hf
    step with hfp as ⟨pl, hpl⟩
    subst hpl
    obtain ⟨hv, hT⟩ := field_valid h.setting hinst hscope hsd (List.mem_of_getElem? hf)
    obtain ⟨n, hn, hns⟩ := hT
    obtain ⟨inst', -, e1, e2, -, -, -, e3⟩ := h.frameOk.instance' d hdo
    rw [hinst] at e1
    obtain rfl := Option.some.inj e1
    obtain ⟨hb, hi⟩ := h.below hinst e2 e3 hbelow
    refine following_spec h hv hb (hasType_values ⟨n, hn, subtype_trans hns hsub⟩) (.inr hi) hst ?_ ?_
    · intro α a reads hfol
      rw [ht]
      exact ⟨frame, definition, f, h.frameAt, definitionAt_of hinst hat hsd, hf, hfol⟩
    · intro more α a reads _ _ hrule
      rw [ht] at hrule
      obtain ⟨frame', definition', f', r1, r2, r3, -, rfl⟩ := hrule
      obtain rfl := Option.some.inj (r1.symm.trans (get_extend more h.frameAt))
      obtain rfl := Option.some.inj
        (r2.symm.trans (definitionAt_extend more (definitionAt_of hinst hat hsd)))
      obtain rfl := Option.some.inj (r3.symm.trans hf)
      exact List.mem_cons_self

theorem implicit_spec (h : At plan request owners pending t place frame node scope) {g : Usize}
    (ht : node.term = .Implicit g) (hst : hasFrames state = false) :
    (do let p ← evaluation.rules.binding_place plan.program frame g
        evaluation.steps.following plan.layout t p) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨i, hi, hsub⟩ := hty
  have hrk := h.ranked.2
  simp only [ht] at hrk
  obtain ⟨ir, hir, hrank⟩ := hrk
  obtain ⟨hil, hie⟩ := List.getElem?_eq_some_iff.mp hi
  have hgl : g.val < frame.implicits.val.length := by rw [h.frameOk.bindings.count]; exact hil
  obtain ⟨hroot1, ⟨ir', hir', hroot2, -⟩, hfree, -, hroot4⟩ := premises_implicit h.setting.premises hi
  rw [hir] at hir'
  obtain rfl := Option.some.inj hir'
  have hrow : Rowless node.ty := rowless_subtype hsub hfree.1
  have hbp : evaluation.rules.binding_place plan.program frame g ⦃ pl =>
      Valid plan.program t.frames.val pl ∧ (keyAt plan.program t.frames.val pl).Below
        (keyAt plan.program t.frames.val place) ∧
      HasType plan.program pl.term i.declared ∧ (∀ α a reads, Follows α pl a reads →
        Rule plan.program request t.frames.val α place a reads node.term) ∧
      TermNeeds plan request t place node.term pl ⦄ := by
    unfold evaluation.rules.binding_place
    step as ⟨b, hb⟩
    have hb' : frame.implicits.val[g.val]? = some b := by rw [List.getElem?_eq_getElem hgl, hb]
    cases b with
    | Root =>
      simp only
      step as ⟨i', hi'⟩
      rw [hie] at hi'
      subst hi'
      obtain ⟨n, hn, hns⟩ := hroot1
      obtain ⟨f0, hf0, hfs, -⟩ := h.ok.made.root.root
      have hf0' : t.frames.val[(0#usize).val]? = some f0 := by simpa using hf0
      refine ⟨⟨f0, n, hf0', hn, hfs.trans hns.1.symm⟩, h.lower hf0' hroot2 (by omega), hroot4,
        ?_, ?_⟩
      · intro α a reads hfol
        rw [ht]
        exact ⟨frame, .Root, h.frameAt, hb', i', hi, hfol⟩
      · intro more α a reads _ _ hrule
        rw [ht] at hrule
        obtain ⟨frame', b, r1, r2, r3⟩ := hrule
        obtain rfl := Option.some.inj (r1.symm.trans (get_extend more h.frameAt))
        obtain rfl := Option.some.inj (r2.symm.trans hb')
        obtain ⟨j, hj, -, rfl⟩ := r3
        obtain rfl := Option.some.inj (hj.symm.trans hi)
        exact List.mem_cons_self
    | Place pl =>
      simp only [spec_ok]
      obtain ⟨i', hi', hv, hT, -, u, hu, ir', hir', hr, -⟩ := h.frameOk.bindings.bound g.val pl hb'
      rw [hi] at hi'
      obtain rfl := Option.some.inj hi'
      rw [hu, hir] at hir'
      obtain rfl := Option.some.inj hir'
      obtain ⟨f, n, hf, hn⟩ := hv
      refine ⟨⟨f, n, hf, hn⟩, h.lower hf hr (by omega), hT, ?_, ?_⟩
      · intro α a reads hfol
        rw [ht]
        exact ⟨frame, .Place pl, h.frameAt, hb', hfol⟩
      · intro more α a reads _ _ hrule
        rw [ht] at hrule
        obtain ⟨frame', b, r1, r2, r3⟩ := hrule
        obtain rfl := Option.some.inj (r1.symm.trans (get_extend more h.frameAt))
        obtain rfl := Option.some.inj (r2.symm.trans hb')
        obtain ⟨-, rfl⟩ := r3
        exact List.mem_cons_self
  step with hbp as ⟨pl, h1, h2, h3, h4, h5⟩
  obtain ⟨n, hn, hns⟩ := h3
  exact following_spec h h1 h2 (hasType_values ⟨n, hn, subtype_trans hns hsub⟩) (.inl hrow) hst h4
    h5

/-- 7.9: a variable. -/
theorem binder_spec (h : At plan request owners pending t place frame node scope) {k : Usize}
    (ht : node.term = .Binder k) (hst : hasFrames state = false) :
    (do let b ← alloc.vec.Vec.index_usize frame.variables k
        evaluation.rules.variable plan.layout t b) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨v, hv, hsub⟩ := hty
  have hrk := h.ranked.2
  simp only [ht] at hrk
  obtain ⟨l, hl, hlevel⟩ := hrk
  have hbounds := h.frameOk.bounds
  rw [h.same] at hbounds
  have hkl : k.val < frame.variables.val.length := by
    rw [hbounds.count]; exact (List.getElem?_eq_some_iff.mp hv).1
  step as ⟨b, hb⟩
  have hb' : frame.variables.val[k.val]? = some b := by rw [List.getElem?_eq_getElem hkl, hb]
  have hbd := hbounds.bound k.val b v l hb' hv hl
  have hatMost : (⟨l.rank.val, frame.depth.val, l.layer.val, frame.instance.val⟩ : Key).AtMost
      (keyAt plan.program t.frames.val place) := by
    rw [h.key]
    exact ⟨rfl, le_refl _, hlevel⟩
  unfold evaluation.rules.variable
  cases hbd with
  | @ready w T hw =>
    simp only
    step as ⟨w', hw'⟩
    subst hw'
    refine literal_spec w' (hw.lift (fun x hx => hx.atMost hatMost) hsub (.inr hatMost.1))
      fun α => ?_
    rw [ht]
    exact ⟨frame, .Ready w', h.frameAt, hb', rfl⟩
  | @place pl T hl hpl =>
    simp only
    obtain ⟨n, hn, hnl, hnb⟩ := hpl.typed
    have hlist := (listFits_none hsub.1).mp hl
    refine following_spec h hpl.valid (hpl.below.atMost hatMost)
      ⟨n, hn, by rw [hnl, hlist]; trivial, baseWithin_trans hnb (.fits hsub.2)⟩ ?_ hst ?_ ?_
    · by_cases hr : Rowless node.ty
      · exact .inl hr
      · right
        unfold Rowless at hr
        push Not at hr
        obtain ⟨d, hd⟩ := hr
        have hb2 := hsub.2
        rw [hd] at hb2
        have hvd : v.declared.base = .Row d := by
          generalize v.declared.base = b at hb2
          cases hb2
          rfl
        rw [hpl.row d hvd]
        exact hatMost.1
    · intro α a reads hfol
      rw [ht]
      refine ⟨frame, .Place pl, h.frameAt, hb', ?_⟩
      obtain ⟨rfl, rfl⟩ := hfol
      rfl
    · intro more α a reads _ _ hrule
      rw [ht] at hrule
      obtain ⟨frame', b, r1, r2, r3⟩ := hrule
      obtain rfl := Option.some.inj (r1.symm.trans (get_extend more h.frameAt))
      obtain rfl := Option.some.inj (r2.symm.trans hb')
      simp only [Specification.bound, Specification.force, Prod.mk.injEq] at r3
      exact r3.2 ▸ List.mem_cons_self

/-- 7.9: the instance of the frame. -/
theorem own_spec (h : At plan request owners pending t place frame node scope)
    (ht : node.term = .Own) :
    (do let a ← evaluation.outcomes.item_outcome (.Instance frame.instance)
        evaluation.steps.alone a) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨d, hd, hl, ds, hb, hmem⟩ := hty
  unfold definitionIn at hd
  rw [h.scopeIs] at hd
  simp only [Option.bind_eq_bind, Option.bind_some] at hd
  cases hdo : definitionOf scope with
  | none => rw [hdo] at hd; simp at hd
  | some d' =>
    rw [hdo] at hd
    simp only [Option.bind_some] at hd
    split_ifs at hd with hlt
    obtain rfl := Option.some.inj hd
    obtain ⟨inst, definition, hinst, -, -, hat⟩ := h.instance' hdo
    refine item_spec _ (.item hl ?_) fun α => ?_
    · rw [hb]
      exact .instance' hinst hat hmem
    · rw [ht]
      exact ⟨frame, h.frameAt, rfl, rfl⟩

/-- 3.4: the offset of the request. -/
theorem request_offset_spec (hs : Setting plan request owners) :
    math.calendar.offset_of request.instant ⦃ r => r = offsetOf request.instant ∧
      Calendar.ValidOffset r.val ⦄ := by
  have hi := hs.instant.offset
  unfold math.calendar.offset_of
  cases hd : request.instant with
  | Day day o =>
    rw [hd] at hi
    simp only [spec_ok]
    exact ⟨rfl, hi⟩
  | Instant micros o =>
    rw [hd] at hi
    simp only [spec_ok]
    exact ⟨rfl, hi⟩

theorem kind_list {T : Ty} {k : Specification.Kind} (h : kindOfType T = some k) :
    T.list = none ∧ baseKind T.base = some k := by
  unfold kindOfType at h
  split_ifs at h with hl
  exact ⟨hl, h⟩

/-- 7.9: a text literal. -/
theorem text_spec (h : At plan request owners pending t place frame node scope)
    {text : alloc.vec.Vec U32} (ht : node.term = .Text text) :
    (do let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 text
        let a ← evaluation.outcomes.item_outcome (.Text v)
        evaluation.steps.alone a) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨hl, hk⟩ := kind_list hty.1
  simp only [text_clone, Std.bind_ok]
  exact item_spec _ (.item hl (.text hk hty.2)) fun α => by rw [ht]; exact ⟨rfl, rfl⟩

/-- 7.9: a date literal. -/
theorem date_spec (h : At plan request owners pending t place frame node scope)
    {d : WrittenDate} (ht : node.term = .Date d) :
    (do let o ← math.calendar.offset_of request.instant
        let d1 ← evaluation.dates.placed_date d o
        let a ← evaluation.outcomes.item_outcome (.Date d1)
        evaluation.steps.alone a) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨hl, hk⟩ := kind_list hty.1
  have hr := request_offset_spec h.setting
  step with hr as ⟨o, ho, hov⟩
  step with placed_date_spec d o hty.2 hov as ⟨d1, hd1, hdv⟩
  exact item_spec _ (.item hl (.date hk hdv)) fun α => by
    rw [ht, hd1, ho]; exact ⟨rfl, rfl⟩

/-- 7.9: a time literal. -/
theorem time_spec (h : At plan request owners pending t place frame node scope)
    {w : WrittenTime} (ht : node.term = .Time w) :
    (do let o ← math.calendar.offset_of request.instant
        let t1 ← evaluation.dates.placed_time w o
        let a ← evaluation.outcomes.item_outcome (.Time t1)
        evaluation.steps.alone a) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨hl, hk⟩ := kind_list hty.1
  have hr := request_offset_spec h.setting
  step with hr as ⟨o, ho, hov⟩
  step with placed_time_spec w o hty.2 hov as ⟨t1, ht1, htv⟩
  exact item_spec _ (.item hl (.time hk htv)) fun α => by
    rw [ht, ht1, ho]; exact ⟨rfl, rfl⟩

/-- 7.9: the instant of the request. -/
theorem instant_spec (h : At plan request owners pending t place frame node scope)
    (ht : node.term = .Instant) :
    (do let a ← evaluation.outcomes.item_outcome (.Date request.instant)
        evaluation.steps.alone a) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨hl, hk⟩ := kind_list hty
  exact item_spec _ (.item hl (.date hk h.setting.instant)) fun α => by
    rw [ht]; exact ⟨rfl, rfl⟩

end Lemma.Proofs
