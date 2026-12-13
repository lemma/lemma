module
public import Proofs.Query.RoomLedgerGiven
public import Proofs.Query.RoomLedgerClassWalk

/-! The walk of a unit in the ledger with the flags (rd-run-26): `WalkWildF` from the Rust walk
(`walk_W`, `wild`). The walk keeps `FinMat` and `NoDec` (`WS`), so the compute chain does not need
the premise that `compute` finishes no place. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room Lemma.Link.Lists

section Ledger

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {T : List Key}

/-- **`WalkWildF` holds** (rd-run-26): the walk of a unit in the ledger, from the Rust walk
(`walk_W`, `wild`), with the records kept and the flags of `WS` (`FinMat`, `NoDec`). Premises as
`walkWildL_holds`. -/
theorem walkWildF_holds {A' : Annotations} {L : Limits} {Dr : Place → Nat}
    {ctx : eval.context.Ctx} {Wu : Key → Prop}
    (E : Demand.Env w A' L) (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    (hwe : WfExprs nodes) (hc : WCtx nodes ctx w) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (hcov : ∀ R, Wu R → WalkObjects U w true R) :
    WalkWildF nodes P A N U heapB ctx w wid T (FundedUnit U w Wu) := by
  intro W heap ps rs root R hctx hreq hw hcs hwl hp hz hWu
  subst hctx
  let B : WalkBudget := ⟨U,none,some (fun src => Sited w R → WalkDem w (ToUnit R) src)⟩
  have cov := hcov R hWu.1
  have tracked : WalkCover B w true R := by
    refine ⟨cov.1,fun i I hi atI => ?_⟩
    obtain ⟨apps,rows⟩ := cov.2 i I hi atI
    obtain ⟨k,reads,matchesPath,reached⟩ := atI
    constructor
    · intro n next t l e found
      obtain ⟨frame,key⟩ := apps n next t l e found
      have demand := WalkDem.app (K := ToUnit R) reached (wto_of (wild := true)
        (wmatch_app.mpr ⟨k,rfl,matchesPath⟩)
        (by simpa [List.take_add_one,next] using List.take_prefix (i+1) R)) found
      exact ⟨frame,⟨hWu.2.2 _ demand,fun _ => demand⟩,key⟩
    · intro l next t
      obtain ⟨key,members⟩ := rows l next t
      refine ⟨key,fun D m hd hm hr => ?_⟩
      have frame := members D m hd hm hr
      obtain ⟨j,pos⟩ := classWalk_position_of_walkable hWu.2.1
        ((walkable_matches _ _ matchesPath).symm.trans (ainst_walkable reached)) next
      have positive : j ≠ 0 := fun eq => hz (eq ▸ List.mem_of_getElem? pos)
      have demand := WalkDem.list (K := ToUnit R) (j := j) reached (wto_of (wild := true)
        ((wmatch_row (fun _ => positive)).mpr ⟨k,j,rfl,matchesPath,.inl rfl⟩)
        (by simpa [List.take_add_one,next,pos,List.append_assoc] using List.take_prefix (i+1+1) R)) hd hm hr
      exact ⟨frame,hWu.2.2 _ demand,fun _ => demand⟩
  refine spec_mono (walk_W (U := B) E h64 hf hwe hc hreq hw hcs ⟨hwl,trivial⟩ hp (wild := true)
    (fun _ => hz) hroom tracked) ?_
  rintro ⟨r, W', heap'⟩ ⟨walk, ps', hS, hm⟩
  refine ⟨walk,hS.small, ps', ⟨⟨hS.stp, hS.stp.keeps.2.1, hS.fin, hS.dec⟩,hS.reads⟩, hS.wl.1,
    fun site => hS.allocations.reads.map (fun _ slot => slot.2 site), ?_⟩
  cases r with
  | Ok x => exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
  | Err q => exact hm

end Ledger

end Lemma.Link.QueryWorld
