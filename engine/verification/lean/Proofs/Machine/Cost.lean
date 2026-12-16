module
public import Proofs.Machine.CostReads
public import Proofs.Machine.CostList
public import Proofs.Machine.Run

/-! The cost of a rule, for the entries of a reference answer.

`CostOk` of `Run.lean` bounds the distinct places that a rule reads (`e.reads.length` would be false): the rule of
`unique` and of `index` reads the places of the key of an instance for every element that is that
instance, so `e.reads` repeats places, and a list of `n` elements that are one instance with `k` key
members has `1 + n * (1 + k)` reads. What is true, and what the heap can grow by (the Rust interns a
place that it already has), is the bound in the number of distinct places read. -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Classical

/-- Use the program's answer bound for distinct reads and its annotations for list outputs. -/
theorem stepCostWithin {c : Ctx} {A : Annotations} {L : Limits} {E : List Entry}
    (hS : Setup c A L) (hdet : Determinism c) (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    {limit : Nat} (roots : RootListsWithin c.prog A limit) :
    ∀ es : List Entry, IsAnswer c es → (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) → ∀ e ∈ es,
      max e.reads.dedup.length e.outcome.listLen ≤ max (c.prog.bound A L.rows) limit := by
  intro es hes hsub e he
  obtain ⟨e', he', hp⟩ := hsub e he
  obtain ⟨ho, hr⟩ := hdet es E hes hE e he e' he' hp.symm
  rw [hr, ho]
  exact max_le_max ((reads_dedup_le hE he').trans (answerWithinBound c A L hS E hE hall))
    (listLen_le_limit hS hE hall roots e' he')

/-- The cost of a rule is within the room, for a reference answer in which every entry is swept or
read by a later one (an answer of `eval` or of `sweep`). -/
theorem costOkDistinct {c : Ctx} {A : Annotations} {L : Limits} {E : List Entry}
    (hS : Setup c A L) (hdet : Determinism c) (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i) :
    CostOk c E := by
  intro es hes hsub e he
  have bound := stepCostWithin hS hdet hE hall (rootListsWithin_plan hS) es hes hsub e he
  have := hS.planned.hlimit
  omega

/-- The distinct places that a rule from the memo of an answer reads and the elements of what it
gives are within `longest`, for a place that a reference answer of the plan has an entry for: the
rule agrees with the entry of that answer (`StepSide.cost`). -/
theorem cost_of_step {c : Ctx} {L : Limits} {es E : List Entry} (hS : Setup c c.ann L)
    (hes : IsAnswer c es) (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    {π : Place} (hent : HasEntry E π) {rs : List Place} {o : Outcome}
    (hst : Step c (Memo.ofEntries es) π rs o) : rs.dedup.length ≤ longest ∧ o.listLen ≤ longest := by
  obtain ⟨e, he, rfl⟩ := hent
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hagree : (Memo.ofEntries es).Agree (Memo.ofEntries E) := by
    intro x o1 o2 h1 h2
    obtain ⟨a, ha, hax, hao⟩ := ofEntries_exists h1
    obtain ⟨b, hb, hbx, hbo⟩ := ofEntries_exists h2
    rw [← hao, ← hbo]
    exact (determinism c es E hes hE a ha b hb (hax.trans hbx.symm)).1
  obtain ⟨hr, ho⟩ := Step.det hagree hst (step_of_answer hE hi)
  refine ⟨?_, ?_⟩
  · rw [hr]
    exact (reads_dedup_le hE he).trans
      ((answerWithinBound c c.ann L hS E hE hall).trans hS.planned.hlimit)
  · rw [ho]
    exact listLen_le_longest hS hE hall e he

end Lemma.Machine
