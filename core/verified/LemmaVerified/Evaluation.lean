import LemmaVerified.Refining

/-! Evaluation (`core/src/evaluation.rs`): the rule of every place, and the machine. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables walks choices evaluation Rules

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

/-! ## The rule of every place -/

theorem alone_spec {a : Analysis} (hw : Wf (placesOf plan.program t.frames.val) a)
    (hT : OutcomeIs plan.program t.frames.val a.outcome node.ty)
    (hr : ∀ α, Rule plan.program request t.frames.val α place (reading a) [] node.term) :
    evaluation.alone a ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.alone
  simp only [spec_ok]
  exact ⟨hw, hT, [], by simpa using Reads.nil _, fun α _ => hr α⟩

theorem literal_spec (v : Value) (hv : ValueIs plan.program t.frames.val v node.ty)
    (hr : ∀ α, Rule plan.program request t.frames.val α place (settledValue (val v)) [] node.term) :
    (do let a ← analyses.settled v
        evaluation.alone a) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hu := settled_spec (placesOf plan.program t.frames.val) v
  step with hu as ⟨a, ha, haw, hao⟩
  refine alone_spec haw (fun v' hv' => ?_) (fun α => ha ▸ hr α)
  rw [hao] at hv'
  injection hv' with hv'
  exact hv' ▸ hv

theorem not_refining (hst : StateOk plan.program request t.frames.val t.entries.val place node state)
    (hp : ∀ x, node.term ≠ .Parameter x) : isRefining state = false := by
  cases state with
  | Refining r => obtain ⟨x, hx, -⟩ := hst; exact absurd hx (hp x)
  | _ => rfl

theorem read_spec (h : At plan request owners pending t place frame node scope) {l : Usize}
    (ht : node.term = .Read l) (hst : isRefining state = false) :
    (do let p ← evaluation.field_place plan.program t frame.instance l
        evaluation.following plan.layout t p) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨definition, f, hsd, hf, hsub⟩ := hty
  have hrk := h.ranked.2
  simp only [ht] at hrk
  obtain ⟨definition', f', hsd', hf', hrank⟩ := hrk
  rw [hsd] at hsd'
  have e1 := Option.some.inj hsd'
  subst e1
  rw [hf] at hf'
  have e2 := Option.some.inj hf'
  subst e2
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
    have e3 := Option.some.inj hdef
    subst e3
    have hfp := field_place_spec (plan := plan) hinst hat hsd hf
    step with hfp as ⟨pl, hpl⟩
    subst hpl
    obtain ⟨hv, hT⟩ := field_valid h.setting hinst hscope hsd (List.mem_of_getElem? hf)
    obtain ⟨n, hn, hns⟩ := hT
    refine following_spec h hv (rank_lt hrank) ⟨n, hn, ⟨hns.1.trans hsub.1, ?_⟩⟩ hst ?_
    · have a1 := hns.2
      have a2 := hsub.2
      revert a1 a2
      generalize n.ty.base = b1
      generalize f.2.1.base = b2
      generalize node.ty.base = b3
      intro a1 a2
      cases a1 <;> cases a2
      · exact .boolean
      · exact .number
      · exact .ratio
      · rename_i h1 _ h2
        exact .instance' fun d hd => h2 d (h1 d hd)
    · intro α a reads hfol
      rw [ht]
      exact ⟨frame, definition, f, h.frameAt, definitionAt_of hinst hat hsd, hf, hfol⟩

theorem subtype_trans {a b c : Ty} (h1 : Rules.Subtype a b) (h2 : Rules.Subtype b c) :
    Rules.Subtype a c := by
  refine ⟨h1.1.trans h2.1, ?_⟩
  have a1 := h1.2
  have a2 := h2.2
  revert a1 a2
  generalize a.base = b1
  generalize b.base = b2
  generalize c.base = b3
  intro a1 a2
  cases a1 <;> cases a2
  · exact .boolean
  · exact .number
  · exact .ratio
  · rename_i h1 _ h2
    exact .instance' fun d hd => h2 d (h1 d hd)

theorem implicit_spec (h : At plan request owners pending t place frame node scope) {g : Usize}
    (ht : node.term = .Implicit g) (hst : isRefining state = false) :
    (do let p ← evaluation.binding_place plan.program frame g
        evaluation.following plan.layout t p) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨i, hi, hsub⟩ := hty
  have hrk := h.ranked.2
  simp only [ht] at hrk
  obtain ⟨i', hi', hrank⟩ := hrk
  rw [hi] at hi'
  have e1 := Option.some.inj hi'
  subst e1
  obtain ⟨hil, hie⟩ := List.getElem?_eq_some_iff.mp hi
  have hgl : g.val < frame.implicits.val.length := by rw [h.frameOk.count]; exact hil
  have hbp : evaluation.binding_place plan.program frame g ⦃ pl =>
      Valid plan.program t.frames.val pl ∧ rankOf plan.program pl.term < node.rank.val ∧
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
      obtain ⟨⟨n, hn, hns⟩, hr, -, hT⟩ := premises_implicit h.setting.premises hi
      obtain ⟨f0, hf0, hfs, -⟩ := h.ok.made.root.root
      refine ⟨⟨f0, n, by simpa using hf0, hn, hfs.trans hns.symm⟩,
        lt_trans (rank_lt hr) hrank, hT, ?_⟩
      intro α a reads hfol
      rw [ht]
      exact ⟨frame, .Root, h.frameAt, hb', i', hi, hfol⟩
    | Place pl =>
      simp only [spec_ok]
      obtain ⟨i', hi', hv, hT, hr⟩ := h.frameOk.implicits g.val pl hb'
      rw [hi] at hi'
      have e2 := Option.some.inj hi'
      subst e2
      refine ⟨hv, lt_trans (rank_lt hr) hrank, hT, ?_⟩
      intro α a reads hfol
      rw [ht]
      exact ⟨frame, .Place pl, h.frameAt, hb', hfol⟩
  step with hbp as ⟨pl, h1, h2, h3, h4⟩
  obtain ⟨n, hn, hns⟩ := h3
  exact following_spec h h1 h2 ⟨n, hn, subtype_trans hns hsub⟩ hst h4

theorem binder_spec (h : At plan request owners pending t place frame node scope)
    (ht : node.term = .Binder) :
    (do let v ← evaluation.binder_value frame
        let a ← analyses.settled v
        evaluation.alone a) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨s, parameter, hs, hbp, hsub⟩ := hty
  have e1 : s = scope := by
    have := h.scopeIs
    rw [hs] at this
    exact Option.some.inj this
  subst e1
  cases s with
  | Predicate d x =>
    obtain ⟨w, definition, parameter', hw, hd, hx, hv⟩ := h.frameOk.binder d x rfl
    simp only [binderParameter, hd, Option.bind_eq_bind, Option.bind_some] at hbp
    rw [hx] at hbp
    have e2 := Option.some.inj hbp
    subst e2
    have hbv : evaluation.binder_value frame ⦃ v => v = w ⦄ := by
      unfold evaluation.binder_value
      rw [hw]
      simp only
      step as ⟨v, hv'⟩
      exact hv'
    step with hbv as ⟨v, hv'⟩
    subst hv'
    refine literal_spec v (hv.subtype hsub) fun α => ?_
    rw [ht]
    exact ⟨frame, v, h.frameAt, hw, rfl, rfl⟩
  | Root => simp [binderParameter] at hbp
  | Definition _ => simp [binderParameter] at hbp
  | Provider _ => simp [binderParameter] at hbp

theorem step_spec (h : At plan request owners pending t place frame node scope)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.step plan request t place state ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.step
  obtain ⟨hnl, hne⟩ := List.getElem?_eq_some_iff.mp h.nodeAt
  obtain ⟨hfl, hfe⟩ := List.getElem?_eq_some_iff.mp h.frameAt
  step as ⟨node', hnode'⟩
  rw [hne] at hnode'
  subst hnode'
  have hty := h.typed
  have hwalk : ∀ mode terms, walkOf node'.term = some (mode, terms) →
      evaluation.walk_of state ⦃ w =>
        WalkAt mode t.entries.val (terms.map (⟨place.frame, ·⟩)) w ⦄ := by
    intro mode terms hw
    unfold evaluation.walk_of
    cases state with
    | Start => exact no_operands_spec mode _ _
    | Walk w =>
      obtain ⟨mode', terms', hw', hat⟩ := hst
      rw [hw] at hw'
      simp only [Option.some.injEq, Prod.mk.injEq] at hw'
      obtain ⟨rfl, rfl⟩ := hw'
      simpa using hat
    | Choice c =>
      obtain ⟨d, bs, hc, -⟩ := hst
      rw [hc] at hw
      simp [walkOf] at hw
    | Refining r =>
      obtain ⟨x, hx, -⟩ := hst
      rw [hx] at hw
      simp [walkOf] at hw
  cases ht : node'.term with
  | Boolean b =>
    simp only [Typed, ht] at hty
    simp only
    exact literal_spec (.Boolean b) (.boolean hty) fun α => by rw [ht]; exact ⟨rfl, rfl⟩
  | Number q =>
    simp only [Typed, ht] at hty
    simp only
    step as ⟨q', hq'⟩
    subst hq'
    exact literal_spec (.Number q') (.number hty.1 hty.2) fun α => by rw [ht]; exact ⟨rfl, rfl⟩
  | Ratio q =>
    simp only [Typed, ht] at hty
    simp only
    step as ⟨q', hq'⟩
    subst hq'
    exact literal_spec (.Ratio q') (.ratio hty.1 hty.2) fun α => by rw [ht]; exact ⟨rfl, rfl⟩
  | Parameter x =>
    simp only
    refine parameter_spec h ht ?_ hst
    cases state with
    | Start => trivial
    | Refining r => trivial
    | Walk w =>
      obtain ⟨mode, terms, hw, -⟩ := hst
      rw [ht] at hw
      simp [walkOf] at hw
    | Choice c =>
      obtain ⟨d, bs, hc, -⟩ := hst
      rw [ht] at hc
      simp at hc
  | Read l =>
    have hnr := not_refining hst (by simp [ht])
    simp only
    step as ⟨f, hf⟩
    rw [hfe] at hf
    subst hf
    exact read_spec h ht hnr
  | Binder =>
    simp only
    step as ⟨f, hf⟩
    rw [hfe] at hf
    subst hf
    exact binder_spec h ht
  | Implicit g =>
    have hnr := not_refining hst (by simp [ht])
    simp only
    step as ⟨f, hf⟩
    rw [hfe] at hf
    subst hf
    exact implicit_spec h ht hnr
  | Project a label ds =>
    have hnr := not_refining hst (by simp [ht])
    exact project_spec h ht hnr
  | Apply application =>
    simp only [spec_ok]
    exact ⟨application, ht⟩
  | Primitive op terms =>
    have hnr := not_refining hst (by simp [ht])
    have hwo : walkOf node'.term = some (.Strict, terms.val) := by rw [ht]; rfl
    have hw := hwalk _ _ hwo
    simp only
    step with hw as ⟨w, hwa⟩
    rw [← ht]
    exact operands_spec h terms hwo w hwa hnr
  | Junction β terms =>
    have hnr := not_refining hst (by simp [ht])
    have hwo : walkOf node'.term = some (.Junction β, terms.val) := by rw [ht]; rfl
    have hw := hwalk _ _ hwo
    simp only
    step with hw as ⟨w, hwa⟩
    rw [← ht]
    exact operands_spec h terms hwo w hwa hnr
  | Choose d bs =>
    have hnr := not_refining hst (by simp [ht])
    simp only
    have hc : evaluation.choice_of state ⦃ c => c.«end» = none ∧
        ChoiceAt plan.program t.frames.val node'.ty t.entries.val
          (branchPlaces place.frame bs.val) ⟨place.frame, d⟩ c ⦄ := by
      unfold evaluation.choice_of
      cases state with
      | Start =>
        simp only
        have hu := no_branches_spec plan.program t.frames.val node'.ty t.entries.val
          (branchPlaces place.frame bs.val) ⟨place.frame, d⟩
        step with hu as ⟨c, hc, hce⟩
        exact ⟨hce, hc⟩
      | Walk w =>
        obtain ⟨mode, terms, hw, -⟩ := hst
        rw [ht] at hw
        simp [walkOf] at hw
      | Choice c =>
        obtain ⟨d', bs', heq, hce, hc⟩ := hst
        rw [ht] at heq
        injection heq with h1 h2
        subst h1 h2
        simpa using ⟨hce, hc⟩
      | Refining r =>
        obtain ⟨x, hx, -⟩ := hst
        rw [ht] at hx
        simp at hx
    step with hc as ⟨c, hce, hca⟩
    exact choose_spec h ht c hca hce hnr
  | Veto k m =>
    simp only
    have hv : evaluation.veto k m ⦃ a => Wf (placesOf plan.program t.frames.val) a ∧
        (∃ w, a.outcome = .Veto w) ∧ reading a = Rules.veto k m ⦄ := by
      unfold evaluation.veto
      cases k with
      | User =>
        simp only
        have hu := fixed_spec (placesOf plan.program t.frames.val) (.User m)
          (by intro ks hk; simp at hk)
        step with hu as ⟨a, ha, haw, hao⟩
        exact ⟨haw, ⟨_, hao⟩, ha⟩
      | Computation =>
        simp only
        have hu := fixed_spec (placesOf plan.program t.frames.val) (.Computation (.Program m))
          (by intro ks hk; simp at hk)
        step with hu as ⟨a, ha, haw, hao⟩
        exact ⟨haw, ⟨_, hao⟩, ha⟩
    step with hv as ⟨a, haw, w, haw', ha⟩
    refine alone_spec haw ?_ fun α => by rw [ht]; exact ⟨ha, rfl⟩
    rw [haw']; exact OutcomeIs.veto
  | Probe a =>
    have hnr := not_refining hst (by simp [ht])
    exact probing_spec h ht hnr

end Lemma.Proofs
