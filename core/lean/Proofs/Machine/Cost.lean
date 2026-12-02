module
public import Proofs.Machine.CostReads
public import Proofs.Machine.CostList
public import Proofs.Machine.Run

/-! Package M1 (cost): the cost of a rule, for the entries of a reference answer.

`CostOk` of `Run.lean` bounds the distinct places that a rule reads (`e.reads.length` would be false): the rule of
`unique` and of `index` reads the places of the key of an instance for every element that is that
instance, so `e.reads` repeats places, and a list of `n` elements that are one instance with `k` key
members has `1 + n * (1 + k)` reads. What is true, and what the heap can grow by (the Rust interns a
place that it already has), is the bound in the number of distinct places read. -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Classical

/-- The cost of a rule is within the room, for a reference answer in which every entry is swept or
read by a later one (an answer of `eval` or of `sweep`). -/
theorem costOkDistinct {c : Ctx} {A : Annotations} {L : Limits} {E : List Entry}
    (hS : Setup c A L) (hdet : Determinism c) (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i) :
    CostOk c E := by
  intro es hes hsub e he
  obtain ⟨e', he', hp⟩ := hsub e he
  obtain ⟨ho, hr⟩ := hdet es E hes hE e he e' he' hp.symm
  have h1 : e.reads.dedup.length ≤ longest := by
    rw [hr]
    exact (reads_dedup_le hE he').trans
      ((answerWithinBound c A L hS E hE hall).trans hS.planned.hlimit)
  have h2 : e.outcome.listLen ≤ longest := by
    rw [ho]
    exact listLen_le_longest hS hE hall e' he'
  have h3 : max e.reads.dedup.length e.outcome.listLen ≤ longest := max_le h1 h2
  unfold longest at h3
  omega

end Lemma.Machine
