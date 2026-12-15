module
public import Proofs.Query.RoomCountRenGlobSwap
public import Proofs.Query.RoomLedgerWalkGlobKids

/-! Memo coverage for general renaming of a reached row root along a single table history. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Lemma.Ir Lemma.Ir.Demand Lemma.Link.RoomLedger Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits}

/-- The regional memo covers both subobjects of a row-root swap. -/
theorem globSwapMemo_of_memoU (E : Demand.Env w A L) {U : Univ} {X : Finset Key} {ch : Key → Key}
    {Fr : Key → Finset Place} {Rs : Key → Finset ARec}
    (hU : memoU X ch (renObWithGlobals w Fr Rs) ⊆ U.memo)
    {d l : Nat} {G : List Key → Prop}
    (hX : ∀ T R, G T → GlobalRootAt w d l T R → R ∈ X)
    (hch : ∀ T R, G T → GlobalRootAt w d l T R → ch R = firstMet w (ins w T R) R) :
    GlobSwapMemo U w d l G := by
  intro T I rs hG hi hs hR hne o ho
  obtain ⟨dd, hI, hsite⟩ := walk_root_instance E hi hs hR
  rw [← hch T I.path hG hR]
  exact hU (mem_memoU (hX T I.path hG hR)
    (globSwapObjs_subset_renObWithGlobals Fr Rs hR (subStar_root_swapObjs hsite (hI ▸ ho))))

/-- On a run ending at `Tf`, each swap root belongs to `walkXr Tf` and its representative
agrees with the one kept by `Tf`. -/
theorem globSwapMemo_of_walk_prefix (E : Demand.Env w A L)
    {r : Key → Option ReqVal} (hreq : ReqRowsIn r L.rows)
    (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    {U : Univ} {Tf : List Key} {Fr : Key → Finset Place} {Rs : Key → Finset ARec}
    (hU : memoU (walkXr w A r L.rows Tf) (firstMet w Tf)
      (renObWithGlobals w Fr Rs) ⊆ U.memo)
    {d l : Nat} {G : List Key → Prop}
    (hpost : ∀ T R, G T → GlobalRootAt w d l T R → ins w T R <+: Tf) :
    GlobSwapMemo U w d l G := by
  refine globSwapMemo_of_memoU E hU ?_ ?_
  · intro T R hT hR
    exact walkXr_mono E hreq L.rows _ _ ((ins_prefix w T R).trans (hpost T R hT hR))
      (globalRoot_mem_walkXr E hreq hrq hR)
  · intro T R hT hR
    exact firstMet_pre (hpost T R hT hR) (inT_ins_self T R)

end Lemma.Link.RoomCount
