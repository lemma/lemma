module
public import Proofs.Query.RustMustGetL

/-! Route B, layer 8 (rd-run-21): **the ledger at the world that `World::new` makes**.

`World::new` (world.rs 458) makes a world with no place, no root met, an empty memo of the renamer
and an empty table `reached`, on the heap the run starts with. On that heap, taken as the base heap
of the ledger (`Λ.heapB`), the ledger holds with no run and no object made (`lg_new`): the cells are
those of the base heap, every table of the ledger is empty, and the ghost of the runs is empty. The
only fact of the universe it reads is that the objects of the request are objects of the universe
(`LedgOk.reqSub`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.QueryWorld Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {w : World} {wid : Bool}

/-- **The ledger at the new world**: a world that stands for `w` with no place and no root met
(`WorldRep .. [] []`), an empty memo of the renamer and an empty table `reached`, on the base heap of
the ledger, has the ledger of the run (`LG`) with no run, no object made and no run charged. -/
theorem lg_new {W0 : eval.query.world.World} {heap : eval.heap.Heap}
    (hW0 : WorldRep nodes heap W0 w wid [] []) (hmemo : W0.renamer.memo.entries.val = [])
    (hreach : W0.reached.entries.val = []) (hB : Λ.heapB = heap) (hok : LedgOk Λ)
    (hR0 : (Λ.U.robj []).card ≤ objectRoom Λ.P Λ.A Λ.N)
    (hRr0 : (Λ.U.reached []).card ≤ Λ.U.rmax) :
    LG nodes Λ w wid W0 heap [] [] := by
  subst hB
  have hcanon : W0.canon.val = [] := by
    have := hW0.canonLen
    simpa using this
  refine ⟨[], [], fun _ => [], ⟨hW0, ?_, ?_, famInv_nil W0 Λ.heapB⟩, ?_⟩
  · refine
      { cells := by simp [runCells, hmemo]
        reqSub := hok.reqSub
        obj := by simp
        robj := hR0
        objNodup := List.nodup_nil
        objHeld := by simp
        runs := by simp
        runCount := by simp
        memo := by simp [tableKeys, hmemo]
        memoNodup := by simp [tableKeys, hmemo]
        places := by simp
        psNodup := List.nodup_nil
        roots := by simp
        reached := by simp [tableKeys, hreach]
        reachedNodup := by simp [tableKeys, hreach]
        reachedCard := hRr0 }
  · intro i c hi
    simp [hcanon] at hi
  · refine ⟨fun i π v hi => by simp at hi, fun _ => List.nodup_nil, fun _ x hx => by simp at hx,
      fun π _ => ⟨by simp [cnt], rfl⟩, fun i π hi => by simp at hi⟩

end Lemma.Link.QueryMust
