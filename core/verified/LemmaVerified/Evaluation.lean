import LemmaVerified.Elements
import LemmaVerified.Givens
import LemmaVerified.Refining
import LemmaVerified.Terms

/-! Evaluation (`core/src/evaluation.rs`): the rule of every place. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables walks choices evaluation Rules

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

theorem not_framed (hst : StateOk plan.program request t.frames.val t.entries.val place node state)
    (hp : ∀ x, node.term ≠ .Parameter x) (he : ∀ e, node.term ≠ .Each e) :
    hasFrames state = false := by
  cases state with
  | Refining r => obtain ⟨x, hx, -⟩ := hst; exact absurd hx (hp x)
  | Elements s => obtain ⟨e, _, _, hx, -⟩ := hst; exact absurd hx (he e)
  | _ => rfl

theorem kind_list {T : Ty} {k : Rules.Kind} (h : kindOfType T = some k) :
    T.list = none ∧ baseKind T.base = some k := by
  unfold kindOfType at h
  split_ifs at h with hl
  exact ⟨hl, h⟩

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
    | Elements s =>
      obtain ⟨e, _, _, hx, -⟩ := hst
      rw [hx] at hw
      simp [walkOf] at hw
  cases ht : node'.term with
  | Boolean b =>
    simp only [Typed, ht] at hty
    simp only
    obtain ⟨hl, hk⟩ := kind_list hty
    exact literal_spec (.Item (.Boolean b)) (.item hl (.boolean hk)) fun α => by
      rw [ht]; exact ⟨rfl, rfl⟩
  | Number q =>
    simp only [Typed, ht] at hty
    simp only
    step as ⟨q', hq'⟩
    subst hq'
    obtain ⟨hl, hk⟩ := kind_list hty.1
    exact literal_spec (.Item (.Number q')) (.item hl (.number hk hty.2)) fun α => by
      rw [ht]; exact ⟨rfl, rfl⟩
  | Ratio q =>
    simp only [Typed, ht] at hty
    simp only
    step as ⟨q', hq'⟩
    subst hq'
    obtain ⟨hl, hk⟩ := kind_list hty.1
    exact literal_spec (.Item (.Ratio q')) (.item hl (.ratio hk hty.2)) fun α => by
      rw [ht]; exact ⟨rfl, rfl⟩
  | Parameter x => exact parameter_spec h ht hst
  | Given x => exact given_spec h ht
  | Read l =>
    have hnr := not_framed hst (by simp [ht]) (by simp [ht])
    simp only
    step as ⟨f, hf⟩
    rw [hfe] at hf
    subst hf
    exact read_spec h ht hnr
  | Binder k =>
    have hnr := not_framed hst (by simp [ht]) (by simp [ht])
    simp only
    step as ⟨f, hf⟩
    rw [hfe] at hf
    subst hf
    exact binder_spec h ht hnr
  | Implicit g =>
    have hnr := not_framed hst (by simp [ht]) (by simp [ht])
    simp only
    step as ⟨f, hf⟩
    rw [hfe] at hf
    subst hf
    exact implicit_spec h ht hnr
  | Project a label ds =>
    have hnr := not_framed hst (by simp [ht]) (by simp [ht])
    exact project_spec h ht hnr
  | Apply application =>
    simp only [spec_ok]
    exact ⟨application, ht⟩
  | Primitive op terms =>
    have hnr := not_framed hst (by simp [ht]) (by simp [ht])
    have hwo : walkOf node'.term = some (.Strict, terms.val) := by rw [ht]; rfl
    have hw := hwalk _ _ hwo
    simp only
    step with hw as ⟨w, hwa⟩
    rw [← ht]
    exact operands_spec h terms hwo w hwa hnr
  | Junction β terms =>
    have hnr := not_framed hst (by simp [ht]) (by simp [ht])
    have hwo : walkOf node'.term = some (.Junction β, terms.val) := by rw [ht]; rfl
    have hw := hwalk _ _ hwo
    simp only
    step with hw as ⟨w, hwa⟩
    rw [← ht]
    exact operands_spec h terms hwo w hwa hnr
  | Choose d bs =>
    have hnr := not_framed hst (by simp [ht]) (by simp [ht])
    simp only
    have hc : evaluation.choice_of state ⦃ c => c.«end» = none ∧
        ChoiceAt plan.program t.frames.val (keyAt plan.program t.frames.val place) node'.ty
          t.entries.val (branchPlaces place.frame bs.val) (some ⟨place.frame, d⟩) c ⦄ := by
      unfold evaluation.choice_of
      cases state with
      | Start =>
        simp only
        have hu := no_branches_spec plan.program t.frames.val (keyAt plan.program t.frames.val place)
          node'.ty t.entries.val (branchPlaces place.frame bs.val) (some ⟨place.frame, d⟩)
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
      | Elements s =>
        obtain ⟨e, _, _, hx, -⟩ := hst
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
    have hnr := not_framed hst (by simp [ht]) (by simp [ht])
    exact probing_spec h ht hnr
  | List es => exact list_literal_spec h ht
  | Each each => exact each_list_spec h ht hst
  | End last list =>
    have hnr := not_framed hst (by simp [ht]) (by simp [ht])
    exact end_spec h ht hnr

end Lemma.Proofs
