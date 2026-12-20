module
public import Specification.Ir.SuccessorStorage
public import Proofs.Plan.FactLayouts
public import Proofs.Plan.AcyclicBuild

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

theorem successor_writes_layout (g : Growth) {bits n word limit : Nat}
    (room : limit * word < 2 ^ (bits - 1))
    (apps : List (Nat × Nat × List (Nat × Expr) × Bool × Ann))
    (counts : Nat → Nat) (bound : ∀ i, counts i + apps.length ≤ limit) :
    Addressable bits (g.successorWrites n word counts apps) := by
  induction apps generalizing counts with
  | nil => simp [Growth.successorWrites,Addressable]
  | cons a rest ih =>
    simp only [List.length_cons] at bound
    rw [Growth.successorWrites]
    split
    · have h := bound a.1
      refine Addressable.append (g.push_layout (lt_of_le_of_lt
        (Nat.mul_le_mul_right _ (by omega)) room)) (ih _ ?_)
      intro i
      have := bound i
      split <;> omega
    · apply ih
      intro i
      have := bound i
      omega

theorem successor_layout {P : Program} {A : Annotations} (fit : P.Fits)
    (ann : Annotations.Fits P A) (g : Growth) {header word : Nat}
    (hs : header ≤ 24) (ws : word ≤ 8) :
    Addressable Usize.numBits (successorEvents P A g header word) := by
  have apps := apps_total_le P A
  have trees := ann.2.1
  have limit := nodeLimit_room.1
  have space := fit.1
  rw [wordLimit_usize] at space
  unfold Program.size at space
  have bytes : (P.applications A).length * word < 2 ^ (Usize.numBits - 1) :=
    layout_of_room (by omega) (by omega)
  refine Addressable.append ?_ (successor_writes_layout g bytes _ _ (by simp))
  have hdr : P.definitions.length * header < 2 ^ (Usize.numBits - 1) :=
    layout_of_room (by omega) (by omega)
  unfold freshEvents
  split <;> simp [Addressable,hdr]

/-- The prior length is that of the source row in the actual graph.
An unresolvable target leaves every row untouched. -/
theorem successor_step {rp ra a x} (rep : ApplicationRep rp ra a x)
    (g : Growth) (n word : Nat) (done : List plan.occurrences.Application)
    (rest : List (Nat × Nat × List (Nat × Expr) × Bool × Ann)) :
    g.successorWrites n word (fun i => (acSucc done n i).length) (x :: rest) =
      (if a.applied.val < n then g.push word (acSucc done n a.definition.val).length else []) ++
        g.successorWrites n word (fun i => (acSucc (done ++ [a]) n i).length) rest := by
  rw [Growth.successorWrites,← rep.2.1.1,← rep.1.1]
  split <;> rename_i condition
  · congr 2
    funext i
    rw [acSucc_snoc,List.length_append]
    by_cases h : i = a.definition.val <;> simp [condition,h,eq_comm]
  · rw [List.nil_append]
    congr 1
    funext i
    simp [acSucc_snoc,condition]

theorem seal_layout {P : Program} {A : Annotations} (fit : P.Fits)
    (ann : Annotations.Fits P A) (g : Growth) {header word : Nat}
    (hs : header ≤ 24) (ws : word ≤ 8) :
    Addressable Usize.numBits (sealEvents P A g header word) := by
  have space := fit.1
  rw [wordLimit_usize] at space
  unfold Program.size at space
  have room : P.definitions.length * 1 < 2 ^ (Usize.numBits - 1) :=
    layout_of_room (by omega) (by decide)
  have flags : Addressable Usize.numBits (freshEvents P.definitions.length 1) := by
    unfold freshEvents
    split <;> simp [Addressable]; omega
  have queue : Addressable Usize.numBits (freshEvents P.definitions.length word) := by
    have bytes : P.definitions.length * word < 2 ^ (Usize.numBits - 1) :=
      layout_of_room (by omega) (by omega)
    unfold freshEvents
    split <;> simp [Addressable]; omega
  exact ((((successor_layout fit ann g hs ws).append flags).append flags).append flags).append queue

end Lemma.Link.PlanRoom
