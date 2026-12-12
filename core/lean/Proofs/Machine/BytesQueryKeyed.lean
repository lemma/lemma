module
public import Proofs.Machine.BytesSearch

/-! KeyRun in the abstract unique and index operators. A Choice owns its
own vector of key places. The pool is charged by visits, including repeats. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Lemma.Link Lemma.Ir Lemma.Ir.Room Lemma.Ir.AbsStep
open Lemma.Link.QueryLists Lemma.Link.QueryAStep Lemma.Link.QueryWorld Lemma.Link.RoomLedger
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Demand

namespace Lemma.Machine

structure KeyRunBytes (run : eval.query.astep.lists.KeyRun) : Prop where
  reads : VecFits run.reads.val.length placeBytes
  starts : VecFits (run.starts.val.length + 1) idBytes
  pool : VecFits run.pool.val.length 40
  keys : ∀ choice ∈ run.pool.val, VecFits choice.keys.val.length placeBytes
  span : VecFits run.pool.val.length idBytes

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
  obtain ⟨length,-,-,-,reads,pool⟩ := prem.2.2 v ts pin hv
  refine ⟨?_,?_,?_,?_⟩
  · unfold VecFits chunkBytes isizeMax; omega
  · unfold VecFits chunkBytes isizeMax; omega
  · unfold VecFits idBytes isizeMax; omega
  intro i h keyRun rep
  let rp := repOf (hideR gs R)
  obtain ⟨r,p,s⟩ := elems_len w.ctx.prog rp (ts.take i)
  rw [List.map_take] at r p
  have rlen := rep.1.length_eq.le.trans (r.trans ((QueryLists.sum_take_le _ _).trans reads))
  have choices := rep.2.2.2.2.2
  have plen := choices.length_eq.le.trans (p.trans ((QueryLists.sum_take_le _ _).trans pool))
  have slen : keyRun.starts.val.length = (ts.take i).length := by
    rw [← List.length_map (f := fun u : Usize => u.val),rep.2.2.2.2.1]
    exact s
  rw [List.length_take] at slen
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold VecFits placeBytes isizeMax; omega
  · unfold VecFits idBytes isizeMax; omega
  · unfold VecFits isizeMax; omega
  · intro choice mem
    obtain ⟨z,hz,rel⟩ := QuerySearch.forall₂_mem_left choices mem
    rw [(elems_fields ..).2.2.2.2.1] at hz
    obtain ⟨t,-,ht⟩ := List.mem_flatMap.mp hz
    obtain ⟨u,-,hu⟩ := List.mem_filterMap.mp ht
    obtain ⟨j,qs,-,keys,-,eq⟩ := choiceE_some hu
    have := prem.2.1 j qs keys
    rw [rel.2.1.length_eq,eq]
    unfold VecFits placeBytes isizeMax
    omega
  · unfold VecFits idBytes isizeMax; omega

end Lemma.Machine
