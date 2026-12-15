module
public import Proofs.Machine.BytesKeyPrefix
public import Proofs.Machine.BytesSearch

/-! KeyRun in the abstract unique and index operators. A Choice owns its
own vector of key places. The pool is charged by visits, including repeats. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Lemma.Link Lemma.Ir Lemma.Ir.Room Lemma.Ir.AbsStep
open Lemma.Link.QueryLists Lemma.Link.QueryAStep Lemma.Link.QueryWorld Lemma.Link.RoomLedger
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Demand

namespace Lemma.Machine

/-- All complete element prefixes of keys_of_list. Include the sentinel
pushed after the scan, even if it ended early. The outer span and
flattened key-value arrays use the list and key arities. -/
def KeyedCalls (P : Program) (A : Annotations) (N : Nat) (w : World) : Prop :=
  ∀ {LL ctx heap depths limit rr gs R U base Dr wid T rs W ps Φ x l v ts},
    AStepEnv w A LL ctx heap depths limit rr gs R →
    WL ctx.program.exprs.nodes.val P A N U base w wid T (rs ++ [(⟨Φ,x⟩, 0)]) W heap ps →
    UnivFits P A N U Dr base → (x = .unique l ∨ x = .index l) → GoodP w A ⟨Φ,x⟩ →
    (∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) → v.asList? = some ts →
    keyedCost w ⟨Φ,x⟩ ≤ U.dr ⟨Φ,x⟩ →
    VecFits ts.length chunkBytes ∧ VecFits (ts.length * 2 ^ 20) chunkBytes ∧
    VecFits (ts.length * (1 + 2 ^ 20)) idBytes ∧
    ∀ i h run, KeyRunRep ctx.program.exprs.nodes.val h run
      (KR.empty.elems w.ctx.prog (repOf (hideR gs R)) (ts.take i)) → KeyRunBytes run

theorem keyedCalls {P A N} (plan : Program.queryRoom P A N ≤ roomCap) (w : World) :
    KeyedCalls P A N w := by
  intro LL ctx heap depths limit rr gs R U base Dr wid T rs W ps Φ x l v ts E run fits
    op good pin hv charge
  have funds := wl_room_cellsG run E.hw fits (show 0 + U.dr ⟨Φ,x⟩ ≤ U.dr ⟨Φ,x⟩ by omega)
    (univObjs_nodup U T) fun _ => mem_univObjs.mp
  have room := (RoomCount.queryRoom_terms P A N).1.trans plan
  unfold bCell roomCap at room
  have paid : pinnedBill w ⟨Φ,l⟩ ≤ U.dr ⟨Φ,x⟩ := by rcases op with rfl | rfl <;> exact charge
  have prem := keyedPrem_of_rooms (heap := heap) E.H op good E.hA E.hg (usizeMax_of E.hR)
    fun hk v ts pv hv => keyed_local_rooms hk (cells := heap.cells.val.length)
      (R := repOf (hideR gs R)) (ts := ts) (by
        have := (keyed_local_le E ts).trans ((le_pinnedBill pv hv).trans paid)
        omega)
  obtain ⟨length,-⟩ := prem.2.2 v ts pin hv
  refine ⟨?_,?_,?_,?_⟩
  · unfold VecFits chunkBytes isizeMax; omega
  · unfold VecFits chunkBytes isizeMax; omega
  · unfold VecFits idBytes isizeMax; omega
  exact fun _ _ _ rep => (keyRunBytesOf prem pin hv rep).1

end Lemma.Machine
