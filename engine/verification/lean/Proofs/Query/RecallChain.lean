module
public import Proofs.Query.RoomLedgerWorld
public import Proofs.Query.RoomCountS

/-! Keep the record vector alongside the three private indices. Reads carry
their actual source before a caller discards any part of the copy. -/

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

open Lemma.Link Lemma.Link.RoomLedger Lemma.eval.query.table

def ChildRecord (V : eval.query.world.World) (h : eval.heap.Heap) (r : Record) : Prop :=
  h.cells.val.length ≤ 2^55 ∧ ∃ nodes ps a, List.length ps ≤ 2^55 ∧
    RecordRep nodes h ps r a ∧ ∃ π, StoredCopy nodes V h ps π r a

def SmallRecord (h : eval.heap.Heap) (r : Record) : Prop :=
  h.cells.val.length ≤ 2^55 ∧ ∃ nodes ps a, List.length ps ≤ 2^55 ∧ RecordRep nodes h ps r a

theorem recordCounts {P : Program} {A N cells slots} (plan : P.queryRoom A N ≤ roomCap)
    (heap : cells ≤ Hcells P A N) (places : slots ≤ Pid P A N) :
    cells ≤ 2^55 ∧ slots ≤ 2^55 := by
  have hc := (RoomCount.queryRoom_terms P A N).1.trans plan
  have hp := (RoomCount.queryRoom_terms P A N).2.2.1.trans plan
  unfold bCell roomCap at hc
  unfold bRecord roomCap at hp
  constructor <;> omega

abbrev CanonIndices := KeyTable × KeyTable × KeyTable × List Record

def indices (W : eval.query.world.World) : CanonIndices :=
  (W.classes,W.reached,W.renamer.memo,W.table.records.val)

inductive RecallChain (P : Program) (A : Annotations) (N : Nat) : CanonIndices → CanonIndices → Prop
  | refl {a} : RecallChain P A N a a
  | lookup {W : eval.query.world.World} {p i V} : W.id p = ok (i,V) →
      RecallChain P A N (indices W) (indices V)
  | read {W : eval.query.world.World} {h p q} : W.recall h p = ok q → RecallRun P A N W h p q →
      (P.queryRoom A N ≤ roomCap → ∀ r, q.1 = .Ok r → ChildRecord q.2.1 q.2.2 r) →
      RecallChain P A N (indices W) (indices q.2.1)
  | trans {a b c} : RecallChain P A N a b → RecallChain P A N b c → RecallChain P A N a c

def FundedReads (a b : CanonIndices) : Prop :=
  ∃ P : Program, ∃ A N, P.queryRoom A N ≤ roomCap ∧ RecallChain P A N a b

end Lemma.Link.QueryWorld
