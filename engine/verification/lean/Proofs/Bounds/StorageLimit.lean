module
public import Proofs.Bounds.WorkLimit
public import Proofs.Query.HostSpaceQuery
public import Proofs.Query.HostSpaceRequired

/-! Individual allocation bounds for evaluation and dependency traversal.
The caller supplies only the machine layout and the number of cells it
retains across calls. -/

@[expose] public section

namespace Lemma.Ir.Execution

open Lemma.Machine Lemma.Link

variable {c : Ctx} {es : List Entry} {b b' : Nat}

private theorem byteLimit_mono {p p' w w' : Nat} (payload : p ≤ p') (width : w ≤ w')
    (work : b ≤ b') : byteLimit p w b ≤ byteLimit p' w' b' := by
  unfold byteLimit
  omega

private theorem program_mono (P : Program) (h : b ≤ b') :
    programStepBytes P b ≤ programStepBytes P b' :=
  byteLimit_mono le_rfl (max_le_max h le_rfl) h

/-- Count only initial cells beyond the request already paid for. -/
noncomputable def initialBound (c : Ctx) (cells : Nat) : Nat :=
  machineBound c + (cells - (c.requestCost + c.requestPaths))

private theorem subset_bytes {E : List Entry} (setup : Setup c c.ann) (law : TotalLaw c E)
    (sub : es ⊆ E) (cost : machineWork c es ≤ machineBound c) (cells : Nat) :
    stepBytes es (workFromCells c es cells) ≤ programStepBytes c.prog (initialBound c cells) := by
  have work : machineWork c E ≤ initialBound c cells :=
    (total_bound setup law).trans (Nat.le_add_right _ _)
  refine le_trans ?_ (programStepBytes_sufficient setup law work)
  exact byteLimit_mono
    (max_le_of_entries fun _ he => le_maxOf_map (sub he))
    (max_le_of_entries fun _ he => le_maxOf_map (sub he)) (workFromCells_le cost cells)

theorem eval_storage_bound (setup : Setup c c.ann) (law : EvalLaw c es) (cells : Nat) :
    stepBytes es (workFromCells c es cells) ≤ programStepBytes c.prog (initialBound c cells) := by
  obtain ⟨_,total⟩ := setup.structural.total
  exact subset_bytes setup total (law.subset total.1 fun π root => total.2.1 π (.root root))
    (eval_bound setup law) cells

theorem sweep_storage_bound (setup : Setup c c.ann) (law : SweepLaw c es) (cells : Nat) :
    stepBytes es (workFromCells c es cells) ≤ programStepBytes c.prog (initialBound c cells) := by
  obtain ⟨_,total⟩ := setup.structural.total
  exact subset_bytes setup total (law.in_total total) (sweep_bound setup law) cells

theorem total_storage_bound (setup : Setup c c.ann) (law : TotalLaw c es) (cells : Nat) :
    stepBytes es (workFromCells c es cells) ≤ programStepBytes c.prog (initialBound c cells) :=
  subset_bytes setup law (List.Subset.refl _) (total_bound setup law) cells

variable {w : World} {A : Annotations} {S : Start}

private theorem slots_mono (h : b ≤ b') :
    dependencySlots w A S b ≤ dependencySlots w A S b' :=
  max_le_max h le_rfl

theorem dependencyBytes_mono (a : DependencyAbi) (h : b ≤ b') :
    dependencyBytes a w A S b ≤ dependencyBytes a w A S b' := by
  have units : dispatchUnits w A S b ≤ dispatchUnits w A S b' := by
    unfold dispatchUnits dependencyUnits
    exact max_le_max le_rfl (max_le_max le_rfl (max_le_max le_rfl (max_le_max le_rfl (by omega))))
  refine max_le_max (Nat.mul_le_mul_right _ ?_) (max_le_max (program_mono _ h) (program_mono _ units))
  unfold dependencyScratch
  omega

/-- The wider of the search and graph buffers determines the limit. -/
noncomputable def queryBytesBound (a : DependencyAbi) (g : GraphAbi) (c : Ctx) (π : Place)
    (retained : Nat := 0) : Nat :=
  let w := c.widening c.ann
  let S := π.frame.start
  let bound := dependencySlots w c.ann S (querySlotsBound c π retained)
  max (dependencyBytes a w c.ann S bound) (graphBytes g bound)

noncomputable def requiredBytesBound (a : DependencyAbi) (c : Ctx) (π : Place)
    (retained : Nat := 0) : Nat :=
  let w := c.possible c.ann
  let S := π.frame.start
  dependencyBytes a w c.ann S (dependencySlots w c.ann S (requiredSlotsBound c π retained))

theorem query_storage_bound (setup : Setup c c.ann) (a : DependencyAbi) (g : GraphAbi)
    (π : Place) (retained : Nat) :
    queryStorageBytes a g c π retained ≤ queryBytesBound a g c π retained := by
  have slots := slots_mono (w := c.widening c.ann) (A := c.ann) (S := π.frame.start)
    (query_slots_bound setup π retained)
  exact max_le_max (dependencyBytes_mono a slots) (Nat.mul_le_mul_right _ (Nat.add_le_add_right slots _))

theorem required_storage_bound (setup : Setup c c.ann) (a : DependencyAbi) (π : Place) (retained : Nat) :
    requiredStorageBytes a c π retained ≤ requiredBytesBound a c π retained :=
  dependencyBytes_mono a (slots_mono (required_slots_bound setup π retained))

/-- For a program whose arity fits in its work allowance the append
buffer determines the 64-bit cutoff after checking the payload. -/
theorem programStepBytes_fits64 {P : Program} (parts : P.mostParts ≤ b) :
    programStepBytes P b < 2 ^ 63 ↔
      programPayload P < 2 ^ 63 ∧ b ≤ 19215358410114115 := by
  unfold programStepBytes byteLimit
  rw [max_eq_left parts]
  omega

/-- A necessary test for the sufficient vector bound. Failure of this
test says nothing about whether a particular execution will fit. -/
private theorem dependency_capacity64 {a : DependencyAbi} {cost : Nat}
    (slots : 18 * (cost + 1) + 1 ≤ b)
    (room : dependencyBytes a w A S (dependencySlots w A S b) < 2 ^ 63) :
    cost ≤ 1067519911673005 := by
  have work := (max_lt_iff.mp (max_lt_iff.mp room).2).1
  have le : b ≤ dependencySlots w A S b := le_max_left _ _
  unfold programStepBytes byteLimit at work
  omega

theorem query_capacity64 {a : DependencyAbi} {g : GraphAbi} {π : Place} {retained : Nat}
    (room : queryBytesBound a g c π retained < 2 ^ 63) :
    answerBound c + retained + Lemma.Size.queryCost c π + queryReserve c π ≤ 1067519911673005 :=
  dependency_capacity64 (le_max_of_le_right (le_max_right _ _)) (max_lt_iff.mp room).1

theorem required_capacity64 {a : DependencyAbi} {π : Place} {retained : Nat}
    (room : requiredBytesBound a c π retained < 2 ^ 63) :
    answerBound c + retained + Lemma.Size.requiredCost c π ≤ 1067519911673005 :=
  dependency_capacity64 le_rfl room

end Lemma.Ir.Execution
