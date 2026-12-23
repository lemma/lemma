module
public import Proofs.Query.DecisionPasses
public import Proofs.Query.RustMustSet

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link

variable {c : Ctx} {A : Annotations} {π g : Place} {heap : eval.heap.Heap}
  {nodes : List ir.program.Node} {acc no yes : eval.query.machine.KeySet}

/-- Merge each independent decision pair into the running answer using
the extracted key-set operations. The initial result is the ordinary
mandatory set. The invariant records the completed guards, not their
combinations. -/
def Accumulated (c : Ctx) (A : Annotations) (π : Place) (done : List Place) : Set Key :=
  {k | Must c A π k ∨ ∃ guard ∈ done, ∀ result, SplitMust c A guard result π k}

theorem merge_pair (wf : WfHeap nodes heap)
    (room : 2 * heap.cells.val.length + 2 ≤ Usize.max) {done : List Place}
    (prior : KSet heap acc (Accumulated c A π done))
    (left : KSet heap no {k | SplitMust c A g (.decision false) π k})
    (right : KSet heap yes {k | SplitMust c A g (.decision true) π k}) :
    (do let both ← eval.query.machine.KeySet.inter no yes
        eval.query.machine.KeySet.union acc both)
      ⦃ next => KSet heap next (Accumulated c A π (done ++ [g])) ⦄ := by
  refine spec_bind (ks_inter_spec wf left right (by omega)) ?_
  intro both shared
  have eq : Accumulated c A π (done ++ [g]) = Accumulated c A π done ∪
      ({k | SplitMust c A g (.decision false) π k} ∩
       {k | SplitMust c A g (.decision true) π k}) := by
    ext k
    simp only [Accumulated, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
      Set.mem_union, SplitMust.both]
    constructor
    · rintro (base | ⟨guard,mem|rfl,h⟩)
      · exact .inl (.inl base)
      · exact .inl (.inr ⟨guard,mem,h⟩)
      · exact .inr h
    · rintro ((base | ⟨guard,mem,h⟩) | current)
      · exact .inl base
      · exact .inr ⟨guard,.inl mem,h⟩
      · exact .inr ⟨g,.inr rfl,current⟩
  rw [eq]
  exact ks_union_spec prior shared room

theorem merge_start (ordinary : KSet heap acc {k | Must c A π k}) :
    KSet heap acc (Accumulated c A π []) := by
  simpa [Accumulated] using ordinary

theorem merge_finish {guards : List Place}
    (result : KSet heap acc (Accumulated c A π (π :: guards))) :
    KSet heap acc {k | RefinedMust c A π {g | g ∈ guards} k} := by
  simpa [Accumulated,RefinedMust,QuerySplit.requires,splitQuery] using result

/-- At every merge boundary a finite accumulator uses at most one id
per heap cell. The other representation requires no key vector. -/
theorem merge_slots {S : Set Key} (set : KSet heap acc S) :
    match acc with
    | .All => S = Set.univ
    | .Keys ids => ids.items.val.length ≤ heap.cells.val.length := by
  cases acc with
  | All => exact set
  | Keys ids =>
    obtain ⟨xs,rep,paths,_⟩ := set
    have size := ids_length_le rep.2.1 paths
    simpa [← rep.1] using size

end Lemma.Link.QueryMust
