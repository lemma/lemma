module
public import Proofs.Query.RoomLedgerWorld

/-! The three private indices survive non-index updates. Every change during
a read comes from an actual recall, including recalls during a wild walk. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Room Lemma.eval.table

namespace Lemma.Link.QueryWorld

/-- The lookup is shared by the hit, pending and inverse-copy branches. -/
def RecallRun (P : Program) (A : Annotations) (N : Nat) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (p : eval.outcome.Place)
    (q : core.result.Result eval.query.table.Record eval.outcome.Place × eval.query.world.World × eval.heap.Heap) : Prop :=
  ∃ (i : Usize) (V : eval.query.world.World), W.id p = ok (i,V) ∧
    ((V.finished.val[i.val]? = some true ∧ q.2 = (V,heap)) ∨
     (V.finished.val[i.val]? = some false ∧ q = (.Err p,V,heap)) ∨
     ∃ c : Usize, V.finished.val[i.val]? = some false ∧ V.canon.val[i.val]? = some (some c) ∧
       V.finished.val[c.val]? = some true ∧ V.materialize heap i c = ok q.2 ∧
       MaterialRun P A N (Pid P A N) V heap i c q.2)

abbrev CanonIndices := KeyTable × KeyTable × KeyTable

def indices (W : eval.query.world.World) : CanonIndices :=
  (W.classes,W.reached,W.renamer.memo)

inductive RecallChain (P : Program) (A : Annotations) (N : Nat) : CanonIndices → CanonIndices → Prop
  | refl {a} : RecallChain P A N a a
  | read {W : eval.query.world.World} {h p q} : W.recall h p = ok q → RecallRun P A N W h p q →
      RecallChain P A N (indices W) (indices q.2.1)
  | trans {a b c} : RecallChain P A N a b → RecallChain P A N b c → RecallChain P A N a c

def FundedReads (a b : CanonIndices) : Prop :=
  ∃ P : Program, ∃ A N, P.queryRoom A N ≤ roomCap ∧ RecallChain P A N a b

end Lemma.Link.QueryWorld
