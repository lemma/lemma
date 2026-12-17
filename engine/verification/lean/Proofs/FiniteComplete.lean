module
public import Proofs.FinitePlaces
public import Proofs.AnswerExtend
public import Proofs.FiniteRequest
public import Proofs.PlacedLaw
public import Specification.Ir.Execution

/-! A fixed assignment determines the actual list elements in every frame.
Their finite sets suffice for both closures, without a bound on the number
of rows, the length of a list or the number of evaluation steps. -/

@[expose] public section

namespace Lemma.Ir

open Classical BoundProof

variable {c : Ctx} {G : Memo} {A : Annotations} {Lower : Place → Place → Prop}

private theorem finite_cover_space (shape : Shaped c.prog A) (scope : Scoped c.prog A)
    (ann : c.ann = A) (intake : c.FiniteIntake) (G : Memo) (labels : Limits) :
    ∃ space : Finset Place, ∀ es : List Entry, IsAnswer c es →
      (∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) →
      (∀ e ∈ es, G e.place = some e.outcome) → ∀ e ∈ es, e.place ∈ space := by
  let I := instanceSpace intake A labels.rows G c.prog.definitions.length
  refine ⟨(rootPlaces c.prog A labels.rows G I ++ sizeOfPlaces c.prog I).toFinset,?_⟩
  intro es ok reachable consistent
  have facts : CoverFacts c A := ⟨shape,by
    unfold Ctx.evidence
    rw [ann]
    exact Evidence.ofPlan_agrees shape scope⟩
  have cv := answer_cv_of_shape (L := labels) facts ok reachable
  have agree : ∀ π o, Memo.ofEntries es π = some o → G π = some o :=
    fun _ _ h => G_ofEntries ok.1 consistent h
  have sub : ∀ d D, c.prog.definitions[d]? = some D → answerInstances es d ⊆ I d := by
    intro d D hd
    exact instanceSpace_covers intake scope agree (fun e he => (cv e he).2.1.made)
      (fun e he => (cv e he).1) _ d D hd (by omega)
  intro e he
  rw [List.mem_toFinset,List.mem_append]
  exact (cv e he).1.imp (fun h => rootPlaces_mono agree sub h) (fun h => sizeOfPlaces_mono sub h)

theorem WeakAssignment.complete (h : WeakAssignment c Lower G)
    (shape : Shaped c.prog A) (scope : Scoped c.prog A) (ann : c.ann = A)
    (intake : c.FiniteIntake) {R : List Entry → Place → Prop}
    (keep : ∀ es new π, R es π → R (es ++ new) π)
    (placed : ∀ es π, R es π → PlacedIn c es π)
    (defined : ∀ es, GoodAnsR c R G es → ∀ π, R es π → G π ≠ none) :
    ∃ es, GoodAnsR c R G es ∧ ∀ π, R es π → HasEntry es π := by
  -- The occurrence labels can be arbitrary. No inequality uses either component.
  obtain ⟨space,cover⟩ := finite_cover_space shape scope ann intake G ⟨0,0⟩
  let lengths := (Finset.range (space.card + 1)).filter fun n =>
    ∃ es, GoodAnsR c R G es ∧ es.length = n
  have member : ∀ es, GoodAnsR c R G es → es.length ∈ lengths := by
    intro es good
    have sub : (es.map (·.place)).toFinset ⊆ space := by
      intro π hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      exact cover es good.1 (fun i a ha => (good.2.1 i a ha).imp_left (placed es _))
        good.2.2 e he
    have card := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup good.1.1,List.length_map] at card
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),es,good,rfl⟩
  have empty : GoodAnsR c R G [] := ⟨⟨by simp,by simp⟩,by simp,by simp⟩
  obtain ⟨n,hn,largest⟩ := lengths.exists_max_image id ⟨_,member [] empty⟩
  obtain ⟨es,good,rfl⟩ := (Finset.mem_filter.mp hn).2
  refine ⟨es,good,?_⟩
  intro π hp
  by_contra missing
  obtain ⟨more,next,lt⟩ := extend_goodR keep h good hp (defined es good π hp) missing
  exact Nat.not_lt_of_ge (largest _ (member more next)) lt

theorem GoodAnsR.agree {R : List Entry → Place → Prop} {es : List Entry}
    (good : GoodAnsR c R G es) : G.Agree (Memo.ofEntries es) :=
  fun _ _ _ a b => Option.some.inj (a.symm.trans (G_ofEntries good.1.1 good.2.2 b))

theorem WeakAssignment.sweep_of_structure (h : WeakAssignment c Lower G)
    (shape : Shaped c.prog A) (scope : Scoped c.prog A) (ann : c.ann = A)
    (intake : c.FiniteIntake) : ∃ es, G.Agree (Memo.ofEntries es) ∧ Execution.Sweep c es := by
  obtain ⟨es,hg,hc⟩ := h.complete shape scope ann intake
    (R := fun es π => Swept c (Memo.ofEntries es) π)
    (fun _ _ _ hs => Swept.mono (fun _ _ sub => ofEntries_append_some sub) hs)
    (fun _ _ => swept_placedIn)
    (fun _ good π hs => h.swept π (hs.mono (fun _ _ ho => G_ofEntries good.1.1 good.2.2 ho)))
  exact ⟨es,hg.agree,hg.1,hc,hg.2.1⟩

theorem WeakAssignment.total_of_structure (h : WeakAssignment c Lower G)
    (shape : Shaped c.prog A) (scope : Scoped c.prog A) (ann : c.ann = A)
    (intake : c.FiniteIntake)
    (defined : ∀ es, GoodAnsR c (PlacedIn c) G es → ∀ π, PlacedIn c es π → G π ≠ none) :
    ∃ es, G.Agree (Memo.ofEntries es) ∧ Execution.Total c es := by
  obtain ⟨es,hg,hc⟩ := h.complete shape scope ann intake
    (fun _ _ _ hp => hp.append) (fun _ _ hp => hp) defined
  exact ⟨es,hg.agree,hg.1,fun π hp => hc π (hp.placedIn hc),placed_all hg.1 hg.2.1⟩

/-- Theorem 2, the answer exists, from an assignment of outcomes to places. -/
theorem answer_of_weak {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {Lower : Place → Place → Prop} {G : Memo} (h : WeakAssignment c Lower G) :
    ∃ es, SweepLaw c (c.prog.bound A L.rows) es := by
  obtain ⟨es,-,ok,covered,used⟩ := h.sweep_of_structure hS.planned.haccepted.hshaped
    hS.planned.haccepted.hscope hS.ann (finiteIntake_iff.mpr ⟨_,hS.intake⟩)
  exact ⟨es,ok,covered,answerWithinBound c A L hS es ok
    (fun i e he => (used i e he).imp_left swept_placedIn),used⟩

end Lemma.Ir
