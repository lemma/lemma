module
public import Proofs.Query.RoomLedgerElemsC

/-! The room of `compute`, route B, layer 4 (rd-run-13): **`end_elements` in the ledger**
(`end_elements_L`). At `first l` or `last l`, over the lists of the record of the list place, the
end element of each list that is not empty is taken (`element`: none for a list, the value and the
ready thunk of the instance of the row for a table, `elemCost`), charged to the open run, then
recalled when pending (`recall_L`). So one run charges exactly `endS` of the lists of the record:
`elemCost` of each list that is not empty (`EndDrLe` for the bound by the exact records). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.RoomLedger Lemma.Ir.Room

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {rs : Runs}

/-! ## The count -/

/-- **The cells `end_elements` makes at a list**: the cells of `element` at its end element when it
is not empty, none for an empty list. -/
def endCost (v : Value) : Nat := if valEls v = [] then 0 else elemCost v

/-- The cells of `end_elements` over the lists `vs`. -/
def endS (vs : List Value) : Nat := (vs.map endCost).sum

theorem endS_take_succ {vs : List Value} {k : Nat} (hk : k < vs.length) :
    endS (vs.take (k + 1)) = endS (vs.take k) + endCost vs[k] := by
  unfold endS
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append,
    List.sum_append]
  simp

theorem endS_take_le {vs : List Value} (k : Nat) : endS (vs.take k) ≤ endS vs := by
  unfold endS
  conv => rhs; rw [← List.take_append_drop k vs]
  rw [List.map_append, List.sum_append]
  omega

/-- **The bound of the charge of `end_elements` at `π`** by the exact records of the list place:
`endS` of its lists, `D` at most. -/
def EndDrLe (w : World) (π : Place) (D : Nat) : Prop :=
  ∀ l first a, endKind π.expr = some (l, first) → ARec.Rep w ⟨π.frame, l⟩ a →
    (listsOf a.rep).Nodup → endS (listsOf a.rep) ≤ D

/-- **The places `end_elements` recalls at `π`**: the list place, and the pending end elements of
the lists of every exact record of it. -/
def EndTouch (w : World) (π σ : Place) : Prop :=
  ∃ l first, endKind π.expr = some (l, first) ∧ (σ = ⟨π.frame, l⟩ ∨
    ∃ a, ARec.Rep w ⟨π.frame, l⟩ a ∧ σ ∈ endPends first (listsOf a.rep))

/-! ## The loop -/

/-- The invariant of the loop of `end_elements` in the ledger after `k` lists: the open run at `π0`
has made `u0 + endS` of the first `k` lists. -/
def EndInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (π0 : Place) (u0 : Nat)
    (c : EndCtx) (ps : List Place) (Wk : eval.query.world.World) (hk : eval.heap.Heap)
    (ek : eval.query.world.Elems) (k : Nat) : Prop :=
  ReadStep P A N nodes w wid c.T c.W1 c.heap1 c.ps1 Wk hk ps ∧ k ≤ c.vs.length ∧ CellsSmall hk ∧
    WL nodes P A N U heapB w wid c.T (rs ++ [(π0, u0 + endS (c.vs.take k))]) Wk hk ps ∧
    FinRec nodes Wk hk ps c.lp c.a ∧
    ReadSlots nodes c.W1.ctx w wid c.T (· ∈ endPends c.first c.vs) c.ps1 ps ∧
    (∀ ρ ∈ (c.vs.take k).filterMap (endPend c.first), ∃ b, FinRec nodes Wk hk ps ρ b) ∧
    ThunksOf nodes hk ek.elems (fun t => c.E0 t ∨ ∃ ρ,
      EndSrc (recOf nodes Wk hk ps) c.first (c.vs.take k) ρ ∧ t ∈ (recOf nodes Wk hk ps ρ).elems) ∧
    PlacesOf ps ek.families (fun σ => c.F0 σ ∨ ∃ ρ,
      EndSrc (recOf nodes Wk hk ps) c.first (c.vs.take k) ρ ∧
        σ ∈ (recOf nodes Wk hk ps ρ).families)

/-- The post of the loop of `end_elements` in the ledger. -/
def EndPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (π0 : Place) (u0 : Nat)
    (c : EndCtx)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems) : Prop :=
  CellsSmall q.2.2.1 ∧ ∃ ps' u', u' ≤ u0 + endS c.vs ∧
    ReadStep P A N nodes w wid c.T c.W1 c.heap1 c.ps1 q.2.1 q.2.2.1 ps' ∧
    WL nodes P A N U heapB w wid c.T (rs ++ [(π0, u')]) q.2.1 q.2.2.1 ps' ∧
    FinRec nodes q.2.1 q.2.2.1 ps' c.lp c.a ∧
    ReadSlots nodes c.W1.ctx w wid c.T (· ∈ endPends c.first c.vs) c.ps1 ps' ∧
    (q.1 = .Ok () →
      (∀ σ ∈ endPends c.first c.vs, ∃ b, FinRec nodes q.2.1 q.2.2.1 ps' σ b) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.elems (fun t => c.E0 t ∨ ∃ ρ,
        EndSrc (recOf nodes q.2.1 q.2.2.1 ps') c.first c.vs ρ ∧
          t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.families (fun σ => c.F0 σ ∨ ∃ ρ,
        EndSrc (recOf nodes q.2.1 q.2.2.1 ps') c.first c.vs ρ ∧
          σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e →
      (∃ E F, ThunksOf nodes q.2.2.1 q.2.2.2.elems E ∧ PlacesOf ps' q.2.2.2.families F) ∧
      ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      σ ∈ endPends c.first c.vs)

/-- The post of a turn of the loop of `end_elements` in the ledger from `k` lists. -/
def EndTurnL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (π0 : Place) (u0 : Nat)
    (c : EndCtx) (k : Nat) (r : ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) : Prop :=
  match r with
  | .done y => EndPostL nodes P A N U heapB w wid rs π0 u0 c y
  | .cont x' => (∃ ps, EndInvL nodes P A N U heapB w wid rs π0 u0 c ps x'.1 x'.2.1 x'.2.2.1
      x'.2.2.2.val) ∧ c.vs.length - x'.2.2.2.val < c.vs.length - k

theorem endTurnL_cont_of {π0 : Place} {u0 : Nat} {c : EndCtx} {k : Nat}
    {W : eval.query.world.World} {h : eval.heap.Heap} {e : eval.query.world.Elems} {k' : Usize}
    (hk' : k'.val = k + 1) (hlt : k + 1 ≤ c.vs.length)
    (hi : ∃ ps, EndInvL nodes P A N U heapB w wid rs π0 u0 c ps W h e (k + 1)) :
    EndTurnL nodes P A N U heapB w wid rs π0 u0 c k (.cont (W, h, e, k')) := by
  refine ⟨?_, ?_⟩
  · show ∃ ps, EndInvL nodes P A N U heapB w wid rs π0 u0 c ps W h e k'.val
    rw [hk']
    exact hi
  · show c.vs.length - k'.val < c.vs.length - k
    omega

/-- The invariant after `k` lists at a world after it, but the ledger. -/
theorem endInvL_stable {π0 : Place} {u0 : Nat} {c : EndCtx} {ps : List Place}
    {Wk : eval.query.world.World} {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : EndInvL nodes P A N U heapB w wid rs π0 u0 c ps Wk hk ek k) {W' : eval.query.world.World}
    {h' : eval.heap.Heap} {ps' : List Place} (hS : ReadStep P A N nodes w wid c.T Wk hk ps W' h' ps') :
    ReadStep P A N nodes w wid c.T c.W1 c.heap1 c.ps1 W' h' ps' ∧ FinRec nodes W' h' ps' c.lp c.a ∧
    (∀ ρ ∈ (c.vs.take k).filterMap (endPend c.first), ∃ b, FinRec nodes W' h' ps' ρ b) ∧
    ThunksOf nodes h' ek.elems (fun t => c.E0 t ∨ ∃ ρ,
      EndSrc (recOf nodes W' h' ps') c.first (c.vs.take k) ρ ∧
        t ∈ (recOf nodes W' h' ps' ρ).elems) ∧
    PlacesOf ps' ek.families (fun σ => c.F0 σ ∨ ∃ ρ,
      EndSrc (recOf nodes W' h' ps') c.first (c.vs.take k) ρ ∧
        σ ∈ (recOf nodes W' h' ps' ρ).families) := by
  obtain ⟨hSk, -, -, -, hFa, -, hFin, hEk, hFk⟩ := h
  have hrk := hSk.1.rep
  obtain ⟨hFin', hrec'⟩ := fin_stable hrk hS.toR
    (L := fun ρ => ρ ∈ (c.vs.take k).filterMap (endPend c.first)) hFin
  refine ⟨hSk.trans hS,
    (recOf_stable hS.keepsR hS.1.ext hS.1.pre hrk.table.2.1 hS.1.rep.table.2.1 hFa).1, hFin',
    ?_, ?_⟩
  · refine thunksOf_iff (thunksOf_mono hS.1.ext hEk) fun t => ?_
    exact or_congr Iff.rfl (endSrc_congr (R := recOf nodes Wk hk ps)
      (R' := recOf nodes W' h' ps') (P := fun x => t ∈ x.elems) hrec').symm
  · refine placesOf_iff (placesOf_mono hS.1.pre hFk) fun σ => ?_
    exact or_congr Iff.rfl (endSrc_congr (R := recOf nodes Wk hk ps)
      (R' := recOf nodes W' h' ps') (P := fun x => σ ∈ x.families) hrec').symm

/-- A turn that adds nothing: the end element not pending, or the list empty. -/
theorem end_skip_L {π0 : Place} {u0 : Nat} {c : EndCtx} {ps : List Place}
    {Wk : eval.query.world.World} {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : EndInvL nodes P A N U heapB w wid rs π0 u0 c ps Wk hk ek k) (hkl : k < c.vs.length)
    {heap' : eval.heap.Heap} (hS' : ReadStep P A N nodes w wid c.T Wk hk ps Wk heap' ps)
    (hcs : CellsSmall heap')
    (hl : WL nodes P A N U heapB w wid c.T (rs ++ [(π0, u0 + endS (c.vs.take (k + 1)))])
      Wk heap' ps)
    (hn : endPend c.first c.vs[k] = none) :
    EndInvL nodes P A N U heapB w wid rs π0 u0 c ps Wk heap' ek (k + 1) := by
  obtain ⟨hS2, hFa, hFin, hE, hF⟩ := endInvL_stable h hS'
  refine ⟨hS2, hkl, hcs, hl, hFa, h.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · rw [filterMap_take_succ c.first hkl, hn, Option.toList_none, List.append_nil]
    exact hFin
  · refine thunksOf_iff hE fun t => or_congr Iff.rfl ?_
    exact exists_congr fun ρ => and_congr (endSrc_take_succ_none _ c.first hkl hn ρ).symm Iff.rfl
  · refine placesOf_iff hF fun σ => or_congr Iff.rfl ?_
    exact exists_congr fun ρ => and_congr (endSrc_take_succ_none _ c.first hkl hn ρ).symm Iff.rfl

/-- A turn after the end element was recalled with the record `val`, in the ledger. -/
theorem end_add_L {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) {π0 : Place} {u0 : Nat}
    {c : EndCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Usize}
    (h : EndInvL nodes P A N U heapB w wid rs π0 u0 c ps Wk hk ek k.val) (hkl : k.val < c.vs.length)
    (hkm : k.val + 1 ≤ Usize.max) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    {W2 : eval.query.world.World} {h2 : eval.heap.Heap} {ps2 : List Place}
    (seen : ReadSlots nodes c.W1.ctx w wid c.T (· ∈ endPends c.first c.vs) c.ps1 ps2)
    (hS : ReadStep P A N nodes w wid c.T Wk hk ps W2 h2 ps2) (hcs : CellsSmall h2)
    (hl2 : WL nodes P A N U heapB w wid c.T (rs ++ [(π0, u0 + endS (c.vs.take (k.val + 1)))])
      W2 h2 ps2) {π : Place}
    (hπ : endPend c.first c.vs[k.val] = some π) {val : eval.query.table.Record} {a2 : ARec}
    (hra : RecordRep nodes h2 ps2 val a2) (hF2 : FinRec nodes W2 h2 ps2 π a2) :
    endAdd W2 h2 ek k val ⦃ EndTurnL nodes P A N U heapB w wid rs π0 u0 c k.val ⦄ := by
  obtain ⟨hS2, hFa2, hFin2, hE2, hFm2⟩ := endInvL_stable h hS
  have hR2 : recOf nodes W2 h2 ps2 π = a2 := recOf_eq hS.1.rep.table.2.1 hF2
  have hL2 := wl_load hl2 hS.1.wf hf
  unfold wlR at hL2
  have hfin' : ∀ ρ ∈ (c.vs.take (k.val + 1)).filterMap (endPend c.first),
      ∃ d, FinRec nodes W2 h2 ps2 ρ d := by
    intro ρ hρ'
    rw [filterMap_take_succ c.first hkl, hπ, List.mem_append, Option.toList_some,
      List.mem_singleton] at hρ'
    rcases hρ' with hρ' | rfl
    · exact hFin2 ρ hρ'
    · exact ⟨a2, hF2⟩
  unfold endAdd
  step with QuerySearch.rep_isEmptyB_spec hra.1 as ⟨b, hb⟩
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte, bind_ok]
    step as ⟨k', hk'⟩
    have he2 : (recOf nodes W2 h2 ps2 π).rep.isEmptyB = true := by rw [hR2, ← hb]; exact hbt
    refine endTurnL_cont_of hk' hkl ⟨ps2, hS2, hkl, hcs, hl2, hFa2, seen, hfin', ?_, ?_⟩
    · refine thunksOf_iff hE2 fun t => or_congr Iff.rfl ?_
      exact (endSrc_step_empty hkl hπ he2 (fun x => t ∈ x.elems)).symm
    · refine placesOf_iff hFm2 fun σ => or_congr Iff.rfl ?_
      exact (endSrc_step_empty hkl hπ he2 (fun x => σ ∈ x.families)).symm
  · have hbf : b = false := by simpa using hbt
    have he2 : (recOf nodes W2 h2 ps2 π).rep.isEmptyB = false := by rw [hR2, ← hb]; exact hbf
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    step with elems_add_spec hE2 hFm2 hra (by omega) (by omega) as ⟨el2, hE3, hF3⟩
    step as ⟨k', hk'⟩
    refine endTurnL_cont_of hk' hkl ⟨ps2, hS2, hkl, hcs, hl2, hFa2, seen, hfin', ?_, ?_⟩
    · refine thunksOf_iff hE3 fun t => ?_
      exact or_assoc.trans
        (or_congr Iff.rfl (endSrc_step_add hkl hπ he2 hR2 (fun x => t ∈ x.elems)).symm)
    · refine placesOf_iff hF3 fun σ => ?_
      exact or_assoc.trans
        (or_congr Iff.rfl (endSrc_step_add hkl hπ he2 hR2 (fun x => σ ∈ x.families)).symm)

/-- A turn whose end element is pending at the place `p` of `π`: recalled, in the ledger. -/
theorem end_recall_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {π0 : Place} {u0 : Nat} {c : EndCtx}
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize}
    (h : EndInvL nodes P A N U heapB w wid rs π0 u0 c ps Wk hk ek k.val) (hkl : k.val < c.vs.length)
    (hkm : k.val + 1 ≤ Usize.max) (hroom : 4 * S P A N + 2 ≤ Usize.max) {hk1 : eval.heap.Heap}
    (hS1 : ReadStep P A N nodes w wid c.T Wk hk ps Wk hk1 ps) (hcs1 : CellsSmall hk1)
    (hl1 : WL nodes P A N U heapB w wid c.T (rs ++ [(π0, u0 + endS (c.vs.take (k.val + 1)))])
      Wk hk1 ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes hk1 p π)
    (hπ : endPend c.first c.vs[k.val] = some π) (hU : π ∈ U.places) :
    endRecall Wk hk1 ek k p ⦃ EndTurnL nodes P A N U heapB w wid rs π0 u0 c k.val ⦄ := by
  unfold endRecall
  step with recall_slots_L E h64 hf hwe hS1.1.wf hcs1 hl1 hp hU hroom
    as ⟨r, W2, h2, hcs2, ps2, slots, hS2, hm2, hl2, hok2, herr2, hfo2⟩
  have src : π ∈ endPends c.first c.vs := List.mem_filterMap.mpr ⟨_,List.getElem_mem hkl,hπ⟩
  have added := slots.readSlots (S := (· ∈ endPends c.first c.vs)) src hS2.ctx hS2.wf hl2.rep hl2.choose_spec.fams
  have seen := h.2.2.2.2.2.1.trans (h.1.ctx ▸ added)
  have hS12 := hS1.trans hS2
  cases r with
  | Err e =>
    obtain ⟨rfl, hu⟩ := herr2 _ rfl
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    have hS02 := h.1.trans hS12
    refine ⟨hcs2, ps2, _, ?_, hS02, hl2, (endInvL_stable h hS12).2.1, seen,
      fun hc => by simp at hc, fun e' he' => ?_⟩
    · have := endS_take_le (vs := c.vs) (k.val + 1)
      omega
    have he : e = e' := by simpa using he'
    subst he
    obtain ⟨-,-,-,hE2,hFm2⟩ := endInvL_stable h hS12
    exact ⟨⟨_,_,hE2,hFm2⟩,π, heapExtends_place hS2.1.ext hp, hu,
      List.mem_filterMap.mpr ⟨c.vs[k.val], List.getElem_mem hkl, hπ⟩⟩
  | Ok val =>
    obtain ⟨a2, hra2, -, hF2⟩ := hok2 val rfl
    rw [branch_ok', bind_ok]
    exact end_add_L hf h hkl hkm hroom seen hS12 hcs2 hl2 hπ hra2 hF2

/-- A turn of the loop of `end_elements` in the ledger. -/
theorem end_body_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {π0 : Place} {u0 : Nat} {c : EndCtx} {ls : alloc.vec.Vec Usize}
    (hls : List.Forall₂ (fun (i : Usize) x => ValueRep nodes c.heap1 i.val x) ls.val c.vs)
    (hLL : ∀ v ∈ c.vs, v.IsListLike)
    (hU : ∀ σ ∈ endPends c.first c.vs, σ ∈ U.places)
    (hD : u0 + endS c.vs ≤ U.dr π0) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize}
    (h : EndInvL nodes P A N U heapB w wid rs π0 u0 c ps Wk hk ek k.val) :
    endBody c.first ls Wk hk ek k ⦃ fun r =>
      ElemBudget P A N (fun _ => EndSelection c.first ls (Wk,hk,ek,k)) ∧
      EndTurnL nodes P A N U heapB w wid rs π0 u0 c k.val r ⦄ := by
  have hlen : ls.val.length = c.vs.length := hls.length_eq
  have hSk := h.1
  have hkv := h.2.1
  have hcsk := h.2.2.1
  have hlk := h.2.2.2.1
  have hwk := hSk.1.wf
  have hrk := hSk.1.rep
  have hLk := wl_load hlk hwk hf
  unfold wlR at hLk
  unfold endBody
  dsimp only
  split_ifs with hlt
  · have hkl : k.val < c.vs.length := by scalar_tac
    have hil : k.val < ls.val.length := by omega
    have hkm : k.val + 1 ≤ Usize.max := by scalar_tac
    have hes := endS_take_succ (vs := c.vs) hkl
    have hel := endS_take_le (vs := c.vs) (k.val + 1)
    step as ⟨i1, hi1⟩
    have hx1 : ValueRep nodes c.heap1 i1.val c.vs[k.val] := by
      have := (List.forall₂_iff_get.mp hls).2 k.val hil hkl
      simpa [← hi1] using this
    have hxk : ValueRep nodes hk i1.val c.vs[k.val] := Lists.repMono hSk.1.ext hx1
    obtain ⟨ts, hts⟩ := hLL _ (List.getElem_mem hkl)
    have hve : valEls c.vs[k.val] = ts := by simp [valEls, hts]
    have slot : ls.val[k.val]? = some i1 := by rw [List.getElem?_eq_getElem hil,hi1]
    step with with_call (Lists.list_len_spec hk i1 c.vs[k.val] hxk) as ⟨o,len,ho⟩
    rw [hts] at ho
    cases o with
    | none => exact ho.elim
    | some n =>
      simp only [core.option.Option.expect, Result.ofOption, bind_ok]
      have hpend : endPend c.first c.vs[k.val] = (endOf c.first ts).bind pendingPlace := by
        simp [endPend, hts]
      split_ifs with hn0
      · have hnp : 0 < n.val := by scalar_tac
        have hec : endCost c.vs[k.val] = elemCost c.vs[k.val] := by
          have : ts ≠ [] := List.ne_nil_of_length_pos (by omega)
          simp [endCost, hve, this]
        step with with_call (endIdx_spec c.first hnp ho) as ⟨i2,idx,hi2l,hi2⟩
        have hck2 : hk.cells.val.length + 2 < Usize.max := by omega
        step with with_call (spec_and (Lists.element_spec hk i1 i2 c.vs[k.val] ts hwk hck2 hxk hts hi2l)
          (element_cells hwk hck2 hxk hts hi2l)) as ⟨t, hk1,elt, hg1, ht1, hc1⟩
        obtain ⟨hS1, hl1⟩ := wl_grow hlk hg1.1 hg1.2.1 hc1 (by omega)
        rw [Nat.add_assoc, ← hec, ← hes] at hl1
        have hcs1 : CellsSmall hk1 := hg1.2.2.2 hcsk
        have selected : ElemBudget P A N (fun _ => EndSelection c.first ls (Wk,hk,ek,k)) :=
          fun plan _ _ => .inr ⟨i1,n,slot,len,.inr ⟨i2,t,hk1,idx,
            (Machine.GlobalBytes.elementWrites elt).paid hwk h64
              (ledgerBytes hf hl1 hg1.2.1 hcs1 plan)⟩⟩
        have hτ : endOf c.first ts = some ts[i2.val] := by
          rw [← hi2, List.getElem?_eq_getElem hi2l]
        step with pending_place_spec ht1 as ⟨o1, ho1r, ho1p⟩
        cases hτv : ts[i2.val] with
        | ready v =>
          rw [hτv] at hτ
          rw [ho1r v hτv]
          dsimp only
          step as ⟨k', hk'⟩
          have hn : endPend c.first c.vs[k.val] = none := by rw [hpend, hτ]; rfl
          exact ⟨selected,endTurnL_cont_of hk' hkl ⟨ps, end_skip_L h hkl hS1 hcs1 hl1 hn⟩⟩
        | pending ex Ψ =>
          rw [hτv] at hτ
          obtain ⟨pp, rfl, hpp⟩ := ho1p ex Ψ hτv
          dsimp only
          have hρ : endPend c.first c.vs[k.val] = some ⟨Ψ, ex⟩ := by rw [hpend, hτ]; rfl
          exact spec_mono (end_recall_L E h64 hf hwe h hkl hkm hroom hS1 hcs1 hl1 hpp hρ
            (hU _ (List.mem_filterMap.mpr ⟨_, List.getElem_mem hkl, hρ⟩))) fun _ post => ⟨selected,post⟩
      · have hn0' : n.val = 0 := by scalar_tac
        step as ⟨k', hk'⟩
        have hts0 : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hn : endPend c.first c.vs[k.val] = none := by
          rw [hpend, hts0]; cases c.first <;> rfl
        have hec : endCost c.vs[k.val] = 0 := by simp [endCost, hve, hts0]
        refine ⟨fun _ _ _ => .inr ⟨i1,n,slot,len,.inl hn0'⟩,?_⟩
        exact endTurnL_cont_of hk' hkl ⟨ps, end_skip_L h hkl (ReadStep.refl hwk hrk) hcsk
          (by rw [hes, hec, Nat.add_zero]; exact hlk) hn⟩
  · simp only [spec_ok]
    have hke : k.val = c.vs.length := by scalar_tac
    obtain ⟨hSk, -, hcsk, hlk, hFa, seen, hFin, hEk, hFk⟩ := h
    rw [hke, List.take_length] at hFin hEk hFk hlk
    refine ⟨fun _ _ _ => .inl (by dsimp only; omega),?_⟩
    exact ⟨hcsk, ps, _, le_refl _, hSk, hlk, hFa, seen, fun _ => ⟨hFin, hEk, hFk⟩, fun e he => nomatch he⟩

/-- **The loop of `end_elements` in the ledger.** -/
theorem end_loop_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {π0 : Place} {u0 : Nat} {c : EndCtx} {ls : alloc.vec.Vec Usize}
    (hls : List.Forall₂ (fun (i : Usize) x => ValueRep nodes c.heap1 i.val x) ls.val c.vs)
    (hLL : ∀ v ∈ c.vs, v.IsListLike)
    (hU : ∀ σ ∈ endPends c.first c.vs, σ ∈ U.places)
    (hD : u0 + endS c.vs ≤ U.dr π0) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize)
    (hx : ∃ ps, EndInvL nodes P A N U heapB w wid rs π0 u0 c ps x.1 x.2.1 x.2.2.1 x.2.2.2.val) :
    loop (fun (s1, h1, e1, k1) => endBody c.first ls s1 h1 e1 k1) x ⦃
      fun q => ElemBudget P A N (fun _ => Machine.History (endStep c.first ls)
        (fun z _ => EndSelection c.first ls z) x q) ∧ EndPostL nodes P A N U heapB w wid rs π0 u0 c q ⦄ := by
  apply fundedLoop
    (measure := fun (q : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize) =>
      c.vs.length - q.2.2.2.val)
    (inv := fun q => ∃ ps, EndInvL nodes P A N U heapB w wid rs π0 u0 c ps q.1 q.2.1 q.2.2.1
      q.2.2.2.val)
  · rintro ⟨Wk, hk, ek, k⟩ ⟨ps, h⟩
    dsimp only
    refine spec_mono (end_body_L E h64 hf hwe hls hLL hU hD hroom h) ?_
    rintro (y | y) hr <;> exact hr
  · exact hx

/-! ## `end_elements` -/

/-- **`end_elements` in the ledger** (`end_elements_R` without a bound on the load): at `first l`
or `last l`, the elements and families of the records of `endSrc` added, the list place and the
pending end elements of its lists finished (`endFin`); on `Err`, one of these, not finished. The run
grows by at most `De` (`EndDrLe`). -/
theorem end_elements_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    (hwe : WfExprs nodes) {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hN : W.ctx.program.exprs.nodes.val = nodes) (hw : WfHeap nodes heap)
    (hcs : CellsSmall heap) {π0 : Place} {u : Nat}
    (h : WL nodes P A N U heapB w wid T (rs ++ [(π0, u)]) W heap ps) {p : eval.outcome.Place}
    {π : Place} (hp : PlaceRep nodes heap p π) {el : eval.query.world.Elems} {E0 : Thunk → Prop}
    {F0 : Place → Prop} (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hU : ∀ σ, EndTouch w π σ → σ ∈ U.places) {De : Nat} (hDe : EndDrLe w π De)
    (hu : u + De ≤ U.dr π0) (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.end_elements W heap p el ⦃ q =>
      ElemBudget P A N (fun C => EndBuffers C W heap p el q) ∧
      ElemsPostL nodes P A N U heapB w wid T rs
      π0 u De W heap ps (fun R => endFin R π) (fun R => endSrc R π) E0 F0
      (fun R σ => σ ∈ endFin R π) q ∧ ∀ out, WorldRep nodes q.2.2.1 q.2.1 w wid out T →
        ReadSlots nodes W.ctx w wid T (· ∈ endFin (recOf nodes q.2.1 q.2.2.1 out) π) ps out ⦄ := by
  obtain ⟨n, hn, hcase⟩ := endNode_of_expr hp.2
  rcases hcase with ⟨hk, hb⟩ | ⟨l, ul, first, hk, hb, hul⟩
  · rw [end_elements_none (hN ▸ hn) hb, spec_ok]
    refine ⟨fun _ _ _ => ⟨n,hN ▸ hn,by rw [hb]⟩,
      ⟨hcs, ps, u, by omega, ReadStep.refl hw h.rep, h, fun _ => ⟨?_, ?_, ?_⟩,
      fun e he => nomatch he⟩,fun out rep => ?_⟩
    · simp [endFin_of_none hk]
    · exact thunksOf_iff hE fun t => by simp [endSrc_of_none hk]
    · exact placesOf_iff hF fun σ => by simp [endSrc_of_none hk]
    · obtain rfl := forall₂_placeRep_fun h.rep.table.1 rep.table.1
      exact fun _ mem => .inl mem
  · rw [end_elements_some (hN ▸ hn) hb]
    unfold endCore
    have hp1 : PlaceRep nodes heap { p with expr := ul } ⟨π.frame, l⟩ := ⟨hp.1, hul⟩
    step with with_call (rep_source_L E h64 hf hwe hw hcs h hp1 (hU _ ⟨l, first, hk, Or.inl rfl⟩) hroom)
      as ⟨r, W1, heap1,call,source, hcs1, ps1, slots, hS1, hm1, hl1, hok1, herr1, _⟩
    have fromList {S : Place → Prop} (src : S ⟨π.frame,l⟩) :=
      slots.readSlots src hS1.ctx hS1.wf hl1.rep hl1.choose_spec.fams
    cases r with
    | Err e =>
      obtain ⟨rfl, hu1⟩ := herr1 _ rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨fun _ _ _ => ⟨n,hN ▸ hn,by rw [hb]; exact ⟨_,_,_,call,rfl⟩⟩,
        ⟨hcs1, ps1, u, by omega, hS1, hl1, fun hc => by simp at hc, fun e he => ?_⟩,?_⟩
      swap
      · intro out rep
        obtain rfl := forall₂_placeRep_fun hl1.rep.table.1 rep.table.1
        exact fromList (by simp [endFin,hk])
      have he' : { p with expr := ul } = e := by simpa using he
      subst he'
      refine ⟨⟨_,_,thunksOf_mono hS1.1.ext hE,placesOf_mono hS1.1.pre hF⟩,⟨π.frame, l⟩, heapExtends_place hS1.1.ext hp1, hu1, ?_⟩
      simp [endFin, hk]
    | Ok val =>
      obtain ⟨a, hra, hFa⟩ := hok1 val rfl
      rw [branch_ok', bind_ok]
      dsimp only
      rw [world_lists_of_eq]
      step with with_call (QueryLists.lists_of_spec hra) as ⟨ls,copy,hls⟩
      rw [← listsOf_eq_repLists] at hls
      have hw1 : WfHeap nodes heap1 := hS1.1.wf
      have hr1 : WorldRep nodes heap1 W1 w wid ps1 T := hS1.1.rep
      have hAR : ARec.Rep w ⟨π.frame, l⟩ a := finRec_exact hr1 hFa
      have hLL : ∀ v ∈ listsOf a.rep, v.IsListLike := fun v hv => by
        apply hAR.listsLike v
        cases hA : a.rep <;> simp_all [listsOf, ARep.parts]
      have hDe' := hDe l first a hk hAR (listsOf_nodup_of_repRep hw1 hra)
      refine spec_mono (with_call (end_loop_L (rs := rs) (π0 := π0) (u0 := u)
        (c := ⟨T, W1, heap1, ps1, 0, ⟨π.frame, l⟩, a, first, listsOf a.rep, E0, F0⟩)
        E h64 hf hwe hls hLL (fun σ hσ => hU σ ⟨l, first, hk, Or.inr ⟨a, hAR, hσ⟩⟩)
        (by dsimp only; omega) hroom
        (W1, heap1, el, 0#usize) ⟨ps1, ReadStep.refl hw1 hr1, Nat.zero_le _, hcs1,
          by simpa [endS] using hl1, hFa, (fun _ m => .inl m), by simp, ?_, ?_⟩)) ?_
      · refine thunksOf_iff (thunksOf_mono hS1.1.ext hE) fun t => ?_
        simp [EndSrc]
      · refine placesOf_iff (placesOf_mono hS1.1.pre hF) fun σ => ?_
        simp [EndSrc]
      · rintro q ⟨loopCall,history,hcs2, ps', u', hu', hS, hl', hFa', pending, hok, herr⟩
        dsimp only at hu' hFa' hok herr
        have hRa : recOf nodes q.2.1 q.2.2.1 ps' ⟨π.frame, l⟩ = a :=
          recOf_eq hS.1.rep.table.2.1 hFa'
        have hfin : endFin (recOf nodes q.2.1 q.2.2.1 ps') π =
            ⟨π.frame, l⟩ :: endPends first (listsOf a.rep) := by
          simp only [endFin, hk]
          rw [hRa]
        have hsrc : endSrc (recOf nodes q.2.1 q.2.2.1 ps') π =
            endAdded (recOf nodes q.2.1 q.2.2.1 ps') first (listsOf a.rep) := by
          rw [endSrc_of_kind hk, hRa]
        refine ⟨fun plan B fund => ⟨n,hN ▸ hn,by
          rw [hb]
          obtain ⟨rc,recallCall,eq,child⟩ := source val rfl
          have cap := (hls.length_eq.le.trans (listsOf_length_le hra)).trans (givenCounts hf hl1 hw1 plan).1
          exact ⟨_,_,_,call,⟨call,rc,recallCall,eq,fund.copy (child plan)⟩,_,copy,
            fund.vec cap (by decide),loopCall,history plan B fund⟩⟩,
          ⟨hcs2, ps', u', by omega, hS1.trans hS, hl', fun hq1 => ?_, fun e he => ?_⟩,?_⟩
        rotate_left 2
        · intro out rep
          obtain rfl := forall₂_placeRep_fun hl'.rep.table.1 rep.table.1
          exact (fromList (by rw [hfin]; exact List.mem_cons_self)).trans (hS1.ctx ▸ pending.map
            fun σ mem => hfin ▸ List.mem_cons_of_mem _ mem)
        · obtain ⟨hFin, hE', hF'⟩ := hok hq1
          beta_reduce
          rw [hfin, hsrc]
          refine ⟨fun σ hσ => ?_, thunksOf_iff hE' fun t => ?_, placesOf_iff hF' fun σ => ?_⟩
          · rcases List.mem_cons.mp hσ with rfl | hσ
            · exact ⟨a, hFa'⟩
            · exact hFin σ hσ
          · simp only [mem_endAdded]
          · simp only [mem_endAdded]
        · obtain ⟨buffers,σ, hp', hu'', hm⟩ := herr e he
          refine ⟨buffers,σ, hp', hu'', ?_⟩
          beta_reduce
          rw [hfin]
          exact List.mem_cons_of_mem _ hm

end Lemma.Link.QueryWorld
