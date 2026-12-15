module
public import Proofs.Query.RoomLedgerFams
public import Proofs.QueryDemandRunLoop

/-! Layer 9 of the room (route B), CNT: **the families of the records of a world at the canonical
places** (`famsRec_finRec`): RD's families invariant (`FamInv`, a field of the world ledger) gives
`FamsRec` over the records of the finished places (`FinRec`) for the run's choice of representatives.

A finished place `τ` at the id `i` has its canonical place decided (`WorldRep.finCanon`), at an id
`j` whose place is the end of canonicalizing `τ` (`WorldRep.canon`, `Done`); that end is the
canonical place of `τ` in the model (`done_canon`), so when `τ` is its own canonical place
(`Canon w ch 0 τ τ`) it is `τ` (`canon_unique`), and `j = i` as the places of the table are distinct.
Then `famsRec_canon` (rd-run-17) applies. -/

@[expose] public section

namespace Lemma.Link.QueryWorld

open Classical
open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.RoomCount

variable {nodes : List ir.program.Node} {w : World} {A : Annotations} {L : Limits}
  {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
  {wid : Bool}

/-- **The records of the finished places of a world have the families of `FamsRec`** at the
places of a region that are their own canonical places, for the run's choice of representatives. -/
theorem famsRec_finRec (hW : WorldRep nodes heap W w wid ps T) (hfi : FamInv nodes w W heap ps)
    (E : Env w A L) (hG : GoodMet w T) :
    FamsRec w (firstMet w T) (FinRec nodes W heap ps) := by
  have hch := firstMet_choice E (goodMet_roots hG)
  have hnd : ps.Nodup := hW.table.2.1
  intro τ a ha hreg hc
  obtain ⟨i, r, hi, hfi', hri, hra⟩ := ha
  obtain ⟨j, hj⟩ := hW.finCanon i hfi'
  obtain ⟨π, π', v, ks, hπ, hπ', -, -, -, -, -, hdone⟩ := hW.canon i j hj
  rw [hi] at hπ
  cases hπ
  have hcan := done_canon E hG hch hreg hdone
  have e1 : τ = π' := canon_unique hcan hc
  subst e1
  have hl : j.val < ps.length := (List.getElem?_eq_some_iff.mp hπ').1
  have e2 : j.val = i := (List.Nodup.getElem?_inj hl hnd).mp (hπ'.trans hi.symm)
  exact famsRec_canon hfi hnd ⟨i, r, hi, hfi', hri, hra⟩ ⟨i, j, hi, hj, e2⟩

end Lemma.Link.QueryWorld
