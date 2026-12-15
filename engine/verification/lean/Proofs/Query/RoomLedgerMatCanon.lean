module
public import Proofs.Query.RoomCountCntRunFams

/-! Part of goal 5 (route B), rd-run-27: **LCN's `MatCanon` from the world ledger's `FamInv`**.
`MatOf` (RoomLedgerFams) carries the canonical index of the record a decided place copies
(world.rs `materialize` copies the record of `canon[id]`, and `canonicalize` decided that id as
its own canonical place), so `MatOf` is LCN's `MatOfC` and `MatCanon` follows from `FamInv` on
places without duplicates (`famInv_matOf`). -/

@[expose] public section

open Classical
open Aeneas Aeneas.Std

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Link.RoomCount

variable {nodes : List ir.program.Node} {w : World} {W : eval.query.world.World}
  {heap : eval.heap.Heap} {ps : List Place}

/-- **`MatCanon` from `FamInv`**: every finished decided place's record is `materialize`d from
the record of a finished place at a canonical index. -/
theorem matCanon_of (h : FamInv nodes w W heap ps) (hnd : ps.Nodup) :
    MatCanon nodes w W heap ps :=
  fun _ _ _ hi hf hc hne _ ha => famInv_matOf h hnd hi hf hc hne ha

end Lemma.Link.QueryWorld
