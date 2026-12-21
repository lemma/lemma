module
public import Specification.Ir.SuccessorStorage
public import Proofs.Plan.FactLayouts
public import Proofs.Plan.AcyclicBuild

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

theorem successor_count {rp ra P A} (prog : ProgramRep rp P)
    {apps : List plan.occurrences.Application}
    (rel : List.Forall₂ (ApplicationRep rp ra) apps (P.applications A)) (d : Nat) :
    (acSucc apps rp.definitions.val.length d).length = successorCount P A d := by
  simp only [acSucc, List.length_map, successorCount, prog.1.length_eq]
  generalize P.applications A = ls at rel ⊢
  induction rel with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.filter_cons,h.1.1,h.2.1.1]
    split <;> simp only [List.length_cons,ih]

theorem successor_row_layout {P : Program} {A : Annotations} (fit : P.Fits)
    (ann : Annotations.Fits P A) {word : Nat} (ws : word ≤ 8) (d : Nat) :
    successorCount P A d * word < 2 ^ (Usize.numBits - 1) := by
  have apps := apps_total_le P A
  have trees := ann.2.1
  have limit := nodeLimit_room.1
  have space := fit.1
  rw [wordLimit_usize] at space
  unfold Program.size at space
  have count : successorCount P A d ≤ (P.applications A).length := List.length_filter_le ..
  exact layout_of_room (by omega) (by omega)

theorem successor_layout {P : Program} {A : Annotations} (fit : P.Fits)
    (ann : Annotations.Fits P A) {header word : Nat}
    (hs : header ≤ 24) (ws : word ≤ 8) :
    Addressable Usize.numBits (successorEvents P A header word) := by
  have space := fit.1
  rw [wordLimit_usize] at space
  unfold Program.size at space
  rw [successorEvents,List.append_assoc]
  refine Addressable.append ?_ ?_
  · have hdr : P.definitions.length * header < 2 ^ (Usize.numBits - 1) :=
      layout_of_room (by omega) (by omega)
    unfold freshEvents
    split <;> simp [Addressable,hdr]
  · have queue : (List.range P.definitions.length).length * word < 2 ^ (Usize.numBits - 1) := by
      rw [List.length_range]
      exact layout_of_room (by omega) (by omega)
    simpa only [tableEvents,List.length_range] using
      (table_layout (length := successorCount P A) queue
        (fun d _ => successor_row_layout fit ann ws d))

theorem seal_layout {P : Program} {A : Annotations} (fit : P.Fits)
    (ann : Annotations.Fits P A) {header word : Nat}
    (hs : header ≤ 24) (ws : word ≤ 8) :
    Addressable Usize.numBits (sealEvents P A header word) := by
  have space := fit.1
  rw [wordLimit_usize] at space
  unfold Program.size at space
  have room : P.definitions.length * 1 < 2 ^ (Usize.numBits - 1) :=
    layout_of_room (by omega) (by decide)
  have flags : Addressable Usize.numBits (freshEvents P.definitions.length 1) := by
    unfold freshEvents
    split <;> simp [Addressable]; omega
  exact (((successor_layout fit ann hs ws).append flags).append flags).append flags

end Lemma.Link.PlanRoom
