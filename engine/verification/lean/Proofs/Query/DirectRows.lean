module
public import Proofs.Steps.ListsElement
public import Proofs.Steps.ListsFrame

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.Lists

theorem direct_row (h : eval.heap.Heap) (v k : Usize) :
    eval.cells.try_element directRows h v k () = (do
      let answer ← eval.cells.element h v k
      ok (.Ok answer.1,answer.2,())) := by
  rw [element_eq]
  simp only [eval.cells.try_element,Std.bind_assoc]
  congr 1
  funext cell
  cases cell <;> try exact (bind_fail ..).symm
  · simp only [Std.bind_assoc,bind_ok]
  · simp only [plan.occurrences.Direct.Insts.Lemma_irEvalCellsRowBuffer.table_element,
      Std.bind_assoc,uncurry,bind_ok]

theorem direct_frame {h out : eval.heap.Heap} {p q : eval.outcome.Place} {t i e : Usize}
    (call : eval.reads.element_place h p.expr p.frame t i e = ok (q,out)) :
    plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsMapBuffer.bind () h p t i =
      ok (.Ok q.frame,(),out) ∧ q.expr = e := by
  unfold eval.reads.element_place at call
  obtain ⟨⟨idx,dst⟩,run,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
  cases ok_injective eq
  simp [plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsMapBuffer.bind,run,uncurry]

end Lemma.Link.Lists
