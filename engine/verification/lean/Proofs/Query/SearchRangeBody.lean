module
public import Proofs.Query.SearchRangeArithmetic

/-! Thunks and extended frames retained when a search suspends on a list element. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes Lemma.eval.steps_lists

namespace Lemma.Link.QuerySearch.RangeWrites

open HeapSpec

variable {h hv : eval.heap.Heap}

theorem bodyFrame {p v e i j t q} (trace : ElementAt h p v e i j t q hv) :
    RangeWrites h hv := by
  obtain ⟨_, elt, _, _, write, _⟩ := trace
  exact (element elt).trans (frame write)

theorem missing {m p l e out} (trace : MissingScan h m p l e out hv) :
    RangeWrites h hv := by
  refine history Prod.fst Prod.snd trace ?_
  rintro ⟨heap,i⟩ r ⟨_,step⟩
  rcases r with ⟨heap',j⟩ | ⟨(_ | ⟨a,k⟩),heap'⟩
  · obtain ⟨_, _, _, _, _, made⟩ := step
    exact bodyFrame made
  · obtain ⟨_, rfl⟩ := step
    exact same _
  · obtain ⟨_, _, _, _, made⟩ := step
    exact bodyFrame made

theorem bodyNeed {m p l e q k} (work : ElementNeed h m p l e q k hv) :
    RangeWrites h hv := by
  rcases work with ⟨pass,_⟩ | ⟨_,_,_,heap,read,_,scan⟩
  · have eq := (list_operand_heap pass).1
    subst hv; exact same _
  · have eq := (list_operand_heap read).1
    subst heap; exact missing scan

end Lemma.Link.QuerySearch.RangeWrites
