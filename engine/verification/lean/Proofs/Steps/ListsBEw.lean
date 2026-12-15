module
public import Proofs.Steps.ListsBTail
public import Proofs.Steps.ListsStepGen

/-! Package S3 part B: facts about `EWRule` that the rule of `filter`, `sort`, `sum` and `product`
uses, and the small loops of `step_elementwise`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

/-- In an extension of the memo that has the list as a value, the rule reads the places of its
elements. -/
theorem ew_inv_val {M M' : Memo} {Φ : Frame} {e l body : Expr}
    {F : List Thunk → List Value → Option Outcome} {rs' : List Place} {o' : Outcome} {x : Value}
    {ts' : List Thunk} (hext : ∀ x v, M x = some v → M' x = some v)
    (hm : M ⟨Φ, l⟩ = some (.val x)) (hts : x.asList? = some ts')
    (h : EWRule M' Φ e l body F rs' o') :
    ∃ os, Gets M' (elementPlaces e Φ ts' body) os ∧ strict os (F ts') = some o' ∧
      rs' = ⟨Φ, l⟩ :: elementPlaces e Φ ts' body := by
  have hm' := hext _ _ hm
  rcases h with ⟨ts, os, v, hl, hv, hg, ho, hrs⟩ | ⟨o'', hl, hn, ho, hrs⟩
  · rw [hm'] at hl
    have hvx : v = x := Outcome.val.inj (Option.some.inj hl).symm
    subst hvx
    rw [hts] at hv
    have := Option.some.inj hv
    subst this
    exact ⟨os, hg, ho, hrs⟩
  · rw [hm'] at hl
    exact absurd (Option.some.inj hl).symm (hn x)

/-- In an extension of the memo that has the list as no value, the rule passes it on. -/
theorem ew_inv_viol {M M' : Memo} {Φ : Frame} {e l body : Expr}
    {F : List Thunk → List Value → Option Outcome} {rs' : List Place} {o' o0 : Outcome}
    (hext : ∀ x v, M x = some v → M' x = some v) (hm : M ⟨Φ, l⟩ = some o0) (hn : o0.NoValue)
    (h : EWRule M' Φ e l body F rs' o') : rs' = [⟨Φ, l⟩] ∧ o' = o0 := by
  have hm' := hext _ _ hm
  rcases h with ⟨ts, os, v, hl, hv, hg, ho, hrs⟩ | ⟨o'', hl, hn', ho, hrs⟩
  · rw [hm'] at hl
    exact absurd (Option.some.inj hl) (hn v)
  · rw [hm'] at hl
    have := Option.some.inj hl
    subst this
    exact ⟨hrs, ho⟩

/-- Whatever the rule is, it reads the list first. -/
theorem ew_inv_first {M : Memo} {Φ : Frame} {e l body : Expr}
    {F : List Thunk → List Value → Option Outcome} {rs' : List Place} {o' : Outcome}
    (h : EWRule M Φ e l body F rs' o') : ∃ post, rs' = ⟨Φ, l⟩ :: post := by
  rcases h with ⟨ts, os, v, hl, hv, hg, ho, hrs⟩ | ⟨o'', hl, hn, ho, hrs⟩
  · exact ⟨_, hrs⟩
  · exact ⟨[], hrs⟩

theorem lb_gets_of_ext {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v) {ps : List Place}
    {os : List Outcome} (h : Gets M' ps os) (hall : ∀ r ∈ ps, M r ≠ none) : Gets M ps os := by
  induction h with
  | nil => exact .nil
  | cons hm hr ih =>
    rename_i π ps o os
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hall π (by simp))
    have h1 := hext π v hv
    rw [hm] at h1
    have := Option.some.inj h1
    subst this
    exact .cons hv (ih (fun r hr' => hall r (by simp [hr'])))

theorem lb_one_read (p : eval.outcome.Place) :
    eval.steps_lists.one_read p ⦃ r => r.val = [p] ⦄ := by
  unfold eval.steps_lists.one_read eval.copies.one_place alloc.vec.Vec.with_capacity
  step*

theorem lb_mapM_value_length : ∀ {os : List Outcome} {xs : List Value},
    os.mapM Outcome.value? = some xs → xs.length = os.length
  | [], xs, h => by simp at h; subst h; rfl
  | o :: os, xs, h => by
    cases o with
    | val v =>
      simp only [List.mapM_cons, Outcome.value?, Option.bind_eq_bind, Option.bind_some] at h
      cases h' : os.mapM Outcome.value? with
      | none => simp [h'] at h
      | some ys =>
        rw [h'] at h
        simp [Option.bind] at h
        subst h
        simp [lb_mapM_value_length h']
    | violation ss hs => simp [List.mapM_cons, Outcome.value?] at h

theorem lb_mapM_value_all {os : List Outcome} {xs : List Value}
    (h : os.mapM Outcome.value? = some xs) : os.all Outcome.IsVal = true := by
  induction os generalizing xs with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | val v =>
      simp only [List.mapM_cons, Outcome.value?, Option.bind_eq_bind, Option.bind_some] at h
      cases h' : os.mapM Outcome.value? with
      | none => simp [h'] at h
      | some ys => simp [List.all_cons, Outcome.IsVal, ih h']
    | violation ss hs => simp [List.mapM_cons, Outcome.value?] at h

theorem lb_strict_values {os : List Outcome} {xs : List Value}
    (h : os.mapM Outcome.value? = some xs) (f : List Value → Option Outcome) :
    strict os f = f xs := by
  unfold strict
  simp only [lb_mapM_value_all h, ↓reduceIte, h]
  rfl

theorem lb_strict_needed {os : List Outcome} (h : ¬ os.all Outcome.IsVal = true)
    (f : List Value → Option Outcome) : strict os f = Outcome.combined os := by
  unfold strict
  simp only [h, Bool.false_eq_true, ↓reduceIte]

end Lemma.Link.Lists
