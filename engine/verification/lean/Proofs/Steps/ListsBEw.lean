module
public import Proofs.Steps.ListsBTail
public import Proofs.Steps.ListsStepGen
public import Proofs.CommonRust
public import Proofs.Steps.ListsStepGather

/-! Facts about `EWRule` that the rule of `filter`, `sort`, `sum` and `product`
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

/-- Whatever the rule is, it reads the list first. -/
theorem ew_inv_first {M : Memo} {Φ : Frame} {e l body : Expr}
    {F : List Thunk → List Value → Option Outcome} {rs' : List Place} {o' : Outcome}
    (h : EWRule M Φ e l body F rs' o') : ∃ post, rs' = ⟨Φ, l⟩ :: post := by
  rcases h with ⟨ts, os, v, hl, hv, hg, ho, hrs⟩ | ⟨o'', hl, hn, ho, hrs⟩
  · exact ⟨_, hrs⟩
  · exact ⟨[], hrs⟩

end Lemma.Link.Lists
