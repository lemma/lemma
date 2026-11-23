import LemmaVerified.Steps

/-! The rules of literals and of reads. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables walks choices evaluation Rules

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

theorem alone_spec {a : Analysis} (hw : Wf (placesOf plan.program t.frames.val) a)
    (hT : OutcomeIs plan.program t.frames.val (keyAt plan.program t.frames.val place) a.outcome
      node.ty)
    (hr : ∀ α, Rule plan.program request t.frames.val α place (reading a) [] node.term) :
    evaluation.alone a ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.alone
  simp only [spec_ok]
  exact ⟨hw, hT, [], by simpa using Reads.nil _, fun α _ => hr α⟩

theorem literal_spec (v : Value) (hv : ValueIs plan.program t.frames.val
      (keyAt plan.program t.frames.val place) v node.ty)
    (hr : ∀ α, Rule plan.program request t.frames.val α place (settledValue (val v)) [] node.term) :
    (do let a ← analyses.settled v
        evaluation.alone a) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hu := settled_spec (placesOf plan.program t.frames.val) v
  step with hu as ⟨a, ha, haw, hao⟩
  refine alone_spec haw (fun v' hv' => ?_) (fun α => ha ▸ hr α)
  rw [hao] at hv'
  injection hv' with hv'
  exact hv' ▸ hv

theorem subtype_trans {a b c : Ty} (h1 : Rules.Subtype a b) (h2 : Rules.Subtype b c) :
    Rules.Subtype a c := by
  refine ⟨?_, baseFits_trans h1.2 h2.2⟩
  have a1 := h1.1
  have a2 := h2.1
  unfold ListFits at *
  cases ha : a.list <;> cases hb : b.list <;> cases hc : c.list <;> simp_all
  omega

theorem read_spec (h : At plan request owners pending t place frame node scope) {l : Usize}
    (ht : node.term = .Read l) (hst : hasFrames state = false) :
    (do let p ← evaluation.field_place plan.program t frame.instance l
        evaluation.following plan.layout t p) ⦃ r => StepOk plan request t place node state r ⦄ := by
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
    obtain ⟨inst', -, e1, e2, -⟩ := h.frameOk.instance' d hdo
    rw [hinst] at e1
    obtain rfl := Option.some.inj e1
    obtain ⟨hb, hi⟩ := h.below hinst e2 hbelow
    refine following_spec h hv hb (hasType_values ⟨n, hn, subtype_trans hns hsub⟩) (.inr hi) hst ?_
    intro α a reads hfol
    rw [ht]
    exact ⟨frame, definition, f, h.frameAt, definitionAt_of hinst hat hsd, hf, hfol⟩

theorem implicit_spec (h : At plan request owners pending t place frame node scope) {g : Usize}
    (ht : node.term = .Implicit g) (hst : hasFrames state = false) :
    (do let p ← evaluation.binding_place plan.program frame g
        evaluation.following plan.layout t p) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨i, hi, hsub⟩ := hty
  have hrk := h.ranked.2
  simp only [ht] at hrk
  obtain ⟨i', hi', hrank⟩ := hrk
  rw [hi] at hi'
  obtain rfl := Option.some.inj hi'
  obtain ⟨hil, hie⟩ := List.getElem?_eq_some_iff.mp hi
  have hgl : g.val < frame.implicits.val.length := by rw [h.frameOk.bindings.count]; exact hil
  obtain ⟨hroot1, hroot2, hfree, -, hroot4⟩ := premises_implicit h.setting.premises hi
  have hrow : Rowless node.ty := rowless_subtype hsub hfree.1
  have hbp : evaluation.binding_place plan.program frame g ⦃ pl =>
      Valid plan.program t.frames.val pl ∧ (keyAt plan.program t.frames.val pl).Below
        (keyAt plan.program t.frames.val place) ∧
      HasType plan.program pl.term i.declared ∧ ∀ α a reads, Follows α pl a reads →
        Rule plan.program request t.frames.val α place a reads node.term ⦄ := by
    unfold evaluation.binding_place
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
      refine ⟨⟨f0, n, hf0', hn, hfs.trans hns.symm⟩, h.lower hf0' hroot2 (by omega), hroot4, ?_⟩
      intro α a reads hfol
      rw [ht]
      exact ⟨frame, .Root, h.frameAt, hb', i', hi, hfol⟩
    | Place pl =>
      simp only [spec_ok]
      obtain ⟨i', hi', hv, hT, hr⟩ := h.frameOk.bindings.bound g.val pl hb'
      rw [hi] at hi'
      obtain rfl := Option.some.inj hi'
      obtain ⟨f, n, hf, hn⟩ := hv
      refine ⟨⟨f, n, hf, hn⟩, h.lower hf hr (by omega), hT, ?_⟩
      intro α a reads hfol
      rw [ht]
      exact ⟨frame, .Place pl, h.frameAt, hb', hfol⟩
  step with hbp as ⟨pl, h1, h2, h3, h4⟩
  obtain ⟨n, hn, hns⟩ := h3
  exact following_spec h h1 h2 (hasType_values ⟨n, hn, subtype_trans hns hsub⟩) (.inl hrow) hst h4

/-- 7.9: a variable. -/
theorem binder_spec (h : At plan request owners pending t place frame node scope) {k : Usize}
    (ht : node.term = .Binder k) (hst : hasFrames state = false) :
    (do let b ← alloc.vec.Vec.index_usize frame.variables k
        evaluation.variable plan.layout t b) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨v, hv, hsub⟩ := hty
  have hrk := h.ranked.2
  simp only [ht] at hrk
  obtain ⟨v', hv', hlevel⟩ := hrk
  rw [hv] at hv'
  obtain rfl := Option.some.inj hv'
  have hbounds := h.frameOk.bounds
  rw [h.same] at hbounds
  have hkl : k.val < frame.variables.val.length := by
    rw [hbounds.count]; exact (List.getElem?_eq_some_iff.mp hv).1
  step as ⟨b, hb⟩
  have hb' : frame.variables.val[k.val]? = some b := by rw [List.getElem?_eq_getElem hkl, hb]
  have hbd := hbounds.bound k.val b v hb' hv
  have hatMost : (⟨v.rank.val, v.layer.val, frame.instance.val⟩ : Key).AtMost
      (keyAt plan.program t.frames.val place) := by
    rw [h.key]
    exact ⟨rfl, hlevel⟩
  unfold evaluation.variable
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
      ⟨n, hn, by rw [hnl, hlist]; trivial, baseWithin_trans hnb (.fits hsub.2)⟩ ?_ hst ?_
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

/-- 7.9: the instance of the frame. -/
theorem own_spec (h : At plan request owners pending t place frame node scope)
    (ht : node.term = .Own) :
    (do let a ← analyses.settled (.Item (.Instance frame.instance))
        evaluation.alone a) ⦃ r => StepOk plan request t place node state r ⦄ := by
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
    refine literal_spec _ (.item hl ?_) fun α => ?_
    · rw [hb]
      exact .instance' hinst hat hmem
    · rw [ht]
      exact ⟨frame, h.frameAt, rfl, rfl⟩

end Lemma.Proofs
