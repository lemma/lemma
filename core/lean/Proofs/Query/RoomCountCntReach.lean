module
public import Proofs.Query.RoomCountCntOccW

/-! Layer 9 of the room (route B), CNT: **what `CntOK`'s family bounds say of the places `FamStep`
reaches**, and **the lists of a place with no `present` source**.

`CntOK.fa` bounds the families of a record of `π` for every relation of records whose families come
by one `FamStep` (`FamsAt`). The relation "every family is reached from the place by `FamStep`s" is
one (`famsAt_reach`: a family other than the place is reached through a first step), so a count of
`π` bounds every finite set of places `FamStep` reaches from `π` (`CntOK.reach`), and a count of the
places of the elements of `π` every such set from one of them (`CntOK.reachE`). A record of the run
whose families are so reached (`compute` adds only the families of the records of its `FamStep`
places, RD's `FamOk`) has at most `fa` families.

A good place with no `present` source has one outcome (`pinned`), so at most one list value; a
count of it has `1 ≤ v` when it has one (`CntOK.pos`): its lists are at most `v` (`CntOK.lists`). -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo

variable {w : World} {A : Annotations} {L : Limits}

/-- The records whose families are reached from their place by `FamStep`s. -/
def ReachRec (w : World) (ρ : Place) (b : ARec) : Prop :=
  ∀ σ ∈ b.families, Relation.ReflTransGen (FamStep w) ρ σ

/-- **The records of reached families have their families by one `FamStep`.** -/
theorem famsAt_reach : FamsAt w (ReachRec w) := by
  intro τ a ha
  refine ⟨fun ρ => ⟨a.rep, a.elems,
    a.families.filter (fun σ => decide (Relation.ReflTransGen (FamStep w) ρ σ)), a.reads,
    a.global⟩, fun σ hσ => ?_⟩
  rcases Relation.ReflTransGen.cases_head (ha σ hσ) with rfl | ⟨ρ, hst, hr⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨ρ, hst, fun σ' hσ' => ?_, List.mem_filter.mpr ⟨hσ, decide_eq_true hr⟩⟩
    exact of_decide_eq_true (List.mem_filter.mp hσ').2

/-- A record with the families of a finite set of places. -/
noncomputable def recOf (S : Finset Place) : ARec := ⟨ARep.empty, [], S.toList, [], false⟩

/-- **The places `FamStep` reaches from `π`**: every finite set of them is at most `fa`. -/
theorem CntOK.reach {π : Place} {k : Cnt} (h : CntOK w π k) (S : Finset Place)
    (hS : ∀ σ ∈ S, Relation.ReflTransGen (FamStep w) π σ) : S.card ≤ k.fa := by
  obtain ⟨s, hs, hc⟩ := h.fa (ReachRec w) famsAt_reach (recOf S)
    (fun σ hσ => hS σ (Finset.mem_toList.mp hσ))
  exact (Finset.card_le_card fun σ hσ => hs σ (Finset.mem_toList.mpr hσ)).trans hc

/-- **The places `FamStep` reaches from the place of a pending element of `π`**: every finite set
of them is at most `fe`. -/
theorem CntOK.reachE {π : Place} {k : Cnt} (h : CntOK w π k) {ρ : Place} (hρ : ρ ∈ ElemPl w π)
    (S : Finset Place) (hS : ∀ σ ∈ S, Relation.ReflTransGen (FamStep w) ρ σ) : S.card ≤ k.fe := by
  obtain ⟨s, hs, hc⟩ := h.fe (ReachRec w) famsAt_reach ρ hρ (recOf S)
    (fun σ hσ => hS σ (Finset.mem_toList.mp hσ))
  exact (Finset.card_le_card fun σ hσ => hs σ (Finset.mem_toList.mpr hσ)).trans hc

/-- **A record of `π` whose families `FamStep` reaches from `π`** has at most `fa` families. -/
theorem CntOK.fams {π : Place} {k : Cnt} (h : CntOK w π k) {a : ARec} (ha : ReachRec w π a) :
    AtMost (FamS a) k.fa :=
  h.fa (ReachRec w) famsAt_reach a ha

/-- **The lists of a good place with no `present` source** are at most `v`. -/
theorem CntOK.lists (F : FamWorld w A L) {π : Place} (hg : GoodP w A π)
    (hnp : ¬ MayBePresent w π) {k : Cnt} (h : CntOK w π k) :
    AtMost {v | MayOut w π (.val v) ∧ v.IsListLike} k.v := by
  by_cases hex : ∃ v, MayOut w π (.val v) ∧ v.IsListLike
  · obtain ⟨v, hv, hl⟩ := hex
    refine (AtMost.sub_one fun x hx y hy => ?_).mono (fun _ h => h) (h.pos v hv hl)
    have := pinned F hg hnp hx.1 hy.1
    simp only [Outcome.val.injEq] at this
    exact this
  · exact AtMost.none (fun v hv => hex ⟨v, hv⟩) _

end Lemma.Link.RoomCount.CntS
