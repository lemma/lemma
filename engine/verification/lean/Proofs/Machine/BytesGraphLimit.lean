module
public import Proofs.Machine.Bytes
public import Proofs.Machine.BytesCapacity

/-! Common allocation arithmetic for the graph and evaluator dimension builders. -/

@[expose] public section

open Lemma.Link

namespace Lemma.Machine

/-- Leaves room for doubling even the 40-byte returned edge vector. -/
def graphLimit : Nat := 2 ^ 61 / 21

theorem graphFit {n width} (count : n ≤ graphLimit) (small : width ≤ 40) : VecFits n width :=
  VecFits.mono (show VecFits graphLimit 40 by unfold VecFits; decide) count small

theorem graphRoomOf {n width} (le : n ≤ graphLimit) (small : width ≤ 40) : GraphRoom n width :=
  graphRoom (graphFit le small) small

end Lemma.Machine
