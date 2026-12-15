module

public import Proofs.Query.RustAStepSpec
public import Proofs.QueryRecordElems

/-! Part C9b of goal 5: **what the result of `abstract_step` gives to `Record.Hyp`.** Both cases of
`AStepSets` (C7c) give the fields `st`, `S1`, `S2`, `sr`, `srAll` of `Record.Hyp` (B6) with the
reads of the result as `sr`: the general case directly; the case `TopPick` (`first`/`last` over a
list place that may be present) with `S` the outcomes of the abstract step with a `present` source,
the other outcomes of the abstract step being `PickOut` and its other reads the places of pending
elements of the list (`end_top_pick`), which `pick_rules` of `compute` gives; the case `TopLookup`
(`lookup` in a table place that may be present) with the same `S`, the other outcomes of the
abstract step being `PickOut` of the table (`FamilyUnobserved.lookup`) and its reads those of
`AStepOwn`; the case `TopKeys` (`unique`/`index` of a list place that may be present) with `S` the
outcomes of the abstract step, its reads other than the list being `KeyElemRead` (`fam_keys`), which
`key_rules` of `compute` gives. -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.QueryAStep Lemma.Link.QueryLists Lemma.Link.QuerySearch
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

/-- The fields of `Record.Hyp` that the abstract step gives, for some `S`. -/
def StepHyp (w : World) (π : Place) (C : ARep) (sr : List Place) : Prop :=
  ∃ S : Outcome → Prop, Exact (Clo S) C ∧ (∀ o, S o → MayOut w π o) ∧
    (∀ o, StepOut w π o → S o ∨ GivenOut w π o ∨ RecordJoin.PickOut w π o) ∧
    (∀ M rs o ρ, AStepOwn w M π rs o → Valid w M rs → ρ ∈ rs →
      ρ ∈ sr ∨ PickElemRead w π ρ ∨ KeyElemRead w π ρ) ∧
    (∀ ρ ∈ sr, ∃ M rs o, AStepOwn w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs)

/-- **Both cases of `AStepSets` give the fields of `Record.Hyp`** that come from the abstract
step, in a world whose families are unobserved. -/
theorem stepHyp_of_sets {w : World} {A : Annotations} (F : FamilyUnobserved w A) {π : Place}
    {C : ARep} {rds : List Place} (h : AStepSets w π C rds) : StepHyp w π C rds := by
  rcases h with ⟨S, hC, hS1, hS2, hr⟩ | ⟨l, ⟨⟨first, hx⟩, hm⟩, hC, hr⟩ |
    ⟨tb, ⟨⟨ks, hx⟩, hm⟩, hC, hr⟩ | ⟨l, ⟨hx, hm⟩, hC, hr⟩
  · refine ⟨S, hC, hS1, fun o ho => ?_, fun M rs o ρ hA hV hρ => Or.inl ((hr ρ).mpr
      ⟨M, rs, o, hA, hV, hρ⟩), fun ρ hρ => (hr ρ).mp hρ⟩
    rcases hS2 o ho with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨Φ, x⟩ := π
    dsimp only at hx hm hr ⊢
    subst hx
    refine ⟨fun o => StepOut w ⟨Φ, endX first l⟩ o ∧ o.HasPresent, hC,
      fun o ho => stepOut_mayOut ho.1, fun o ho => ?_, fun M rs o ρ hA hV hρ => ?_,
      fun ρ hρ => ?_⟩
    · by_cases hp : o.HasPresent
      · exact Or.inl ⟨ho, hp⟩
      · obtain ⟨M, rs, hA, hV⟩ := ho
        exact Or.inr (Or.inr (end_top_pick F hm hA hV).1)
    · rcases (end_top_pick F hm (aStepOwn_aStep hA) hV).2 ρ hρ with rfl | ⟨e, Ψ, rfl, he⟩
      · exact Or.inl ((hr _).mpr rfl)
      · exact Or.inr (Or.inl ⟨l, e, Ψ, endX_picks first l, hm, rfl, he⟩)
    · rw [hr ρ] at hρ
      subst hρ
      obtain ⟨M, o, hA, hV, -, -⟩ := end_top (w := w) (Φ := Φ) (x := endX first l) (l := l)
        (by cases first <;> simp [endX]) hm
      refine ⟨M, _, o, aStepOwn_of_notGiven (fun l' fb => ?_) hA, hV, List.mem_singleton_self _⟩
      cases first <;> simp [endX]
  · obtain ⟨Φ, x⟩ := π
    dsimp only at hx hm hr ⊢
    subst hx
    refine ⟨fun o => StepOut w ⟨Φ, .lookup tb ks⟩ o ∧ o.HasPresent, hC,
      fun o ho => stepOut_mayOut ho.1, fun o ho => ?_, fun M rs o ρ hA hV hρ =>
        Or.inl ((hr ρ).mpr ⟨M, rs, o, hA, hV, hρ⟩), fun ρ hρ => (hr ρ).mp hρ⟩
    by_cases hp : o.HasPresent
    · exact Or.inl ⟨ho, hp⟩
    · obtain ⟨M, rs, hA, hV⟩ := ho
      refine Or.inr (Or.inr ⟨tb, rfl, hm, ?_⟩)
      rcases (F.lookup Φ tb ks hm M rs o hA hV).1 with ⟨t, ht, hf⟩ | hv
      · exact Or.inr ⟨t, ht, hf⟩
      · exact Or.inl hv
  · obtain ⟨Φ, x⟩ := π
    dsimp only at hx hm hr ⊢
    have hkl : keyList? x = some l := by rcases hx with rfl | rfl <;> rfl
    refine ⟨StepOut w ⟨Φ, x⟩, hC, fun o ho => stepOut_mayOut ho, fun o ho => Or.inl ho,
      fun M rs o ρ hA hV hρ => ?_, fun ρ hρ => ?_⟩
    · have hk := (fam_keys hx hm (aStepOwn_aStep hA) hV).2.1 ρ hρ
      by_cases hne : ρ = ⟨Φ, l⟩
      · exact Or.inl ((hr ρ).mpr hne)
      · exact Or.inr (Or.inr ⟨l, hkl, hm, hk, hne⟩)
    · rw [hr ρ] at hρ
      subst hρ
      obtain ⟨M, o, hA, hV, -, -⟩ := (keys_top F hx hm).1
      refine ⟨M, _, o, aStepOwn_of_notGiven (fun l' fb => ?_) hA, hV, List.mem_singleton_self _⟩
      rcases hx with rfl | rfl <;> simp

end Lemma.Link.QueryWorld
