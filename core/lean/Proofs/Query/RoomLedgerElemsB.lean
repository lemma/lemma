module
public import Proofs.Query.RoomLedgerElemsA

/-! The room of `compute`, route B, layer 4 (rd-run-13): **the parts of `elements` in the ledger**,
part B: `picked_elements` (`picked_elements_L`), which interns no cell of its own (it recalls the
list place and the places of its pending elements), and `member_elements` (`member_elements_L`),
which makes the place of the member of each instance of the operand that has the member
(`member_place`: one root frame, at most one cell, `gv_make_frame_small`), charged to the open run:
`memC w l Js` cells for the instances `Js` of the operand's record (exact: the instances with the
member, each once a turn). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.RoomLedger Lemma.Ir.Room

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {rs : Runs}

/-! ## `picked_elements` -/

/-- The invariant of the loop of `picked_elements` in the ledger after `k` elements. -/
def PickInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (c : PickCtx)
    (ps : List Place) (Wk : eval.query.world.World) (hk : eval.heap.Heap)
    (ek : eval.query.world.Elems) (k : Nat) : Prop :=
  ReadStep P A N nodes w wid c.T c.W1 c.heap1 c.ps1 Wk hk ps ∧ k ≤ c.a.elems.length ∧ CellsSmall hk ∧
    WL nodes P A N U heapB w wid c.T rs Wk hk ps ∧ FinRec nodes Wk hk ps c.lp c.a ∧
    ReadSlots nodes c.W1.ctx w wid c.T (· ∈ pendingPlaces c.a.elems) c.ps1 ps ∧
    (∀ ρ ∈ pendingPlaces (c.a.elems.take k), ∃ b, FinRec nodes Wk hk ps ρ b) ∧
    ThunksOf nodes hk ek.elems (fun t => c.E0 t ∨
      ∃ ρ ∈ pendingPlaces (c.a.elems.take k), t ∈ (recOf nodes Wk hk ps ρ).elems) ∧
    PlacesOf ps ek.families (fun σ => c.F0 σ ∨
      ∃ ρ ∈ pendingPlaces (c.a.elems.take k), σ ∈ (recOf nodes Wk hk ps ρ).families)

/-- The post of the loop of `picked_elements` in the ledger. -/
def PickPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (c : PickCtx)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems) : Prop :=
  CellsSmall q.2.2.1 ∧ ∃ ps', ReadStep P A N nodes w wid c.T c.W1 c.heap1 c.ps1 q.2.1 q.2.2.1 ps' ∧
    WL nodes P A N U heapB w wid c.T rs q.2.1 q.2.2.1 ps' ∧
    FinRec nodes q.2.1 q.2.2.1 ps' c.lp c.a ∧
    ReadSlots nodes c.W1.ctx w wid c.T (· ∈ pendingPlaces c.a.elems) c.ps1 ps' ∧
    (q.1 = .Ok () →
      (∀ σ ∈ pendingPlaces c.a.elems, ∃ b, FinRec nodes q.2.1 q.2.2.1 ps' σ b) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.elems (fun t => c.E0 t ∨
        ∃ ρ ∈ pendingPlaces c.a.elems, t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.families (fun σ => c.F0 σ ∨
        ∃ ρ ∈ pendingPlaces c.a.elems, σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e →
      (∃ E F, ThunksOf nodes q.2.2.1 q.2.2.2.elems E ∧ PlacesOf ps' q.2.2.2.families F) ∧
      ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      σ ∈ pendingPlaces c.a.elems)

/-- The post of a turn of the loop of `picked_elements` in the ledger from `k` elements. -/
def PickTurnL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (c : PickCtx)
    (k : Nat) (r : ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) : Prop :=
  match r with
  | .done y => PickPostL nodes P A N U heapB w wid rs c y
  | .cont x' => (∃ ps, PickInvL nodes P A N U heapB w wid rs c ps x'.1 x'.2.1 x'.2.2.1
      x'.2.2.2.val) ∧ c.a.elems.length - x'.2.2.2.val < c.a.elems.length - k

theorem pickTurnL_cont_of {c : PickCtx} {k : Nat} {W : eval.query.world.World}
    {h : eval.heap.Heap} {e : eval.query.world.Elems} {k' : Usize} (hk' : k'.val = k + 1)
    (hlt : k + 1 ≤ c.a.elems.length)
    (hi : ∃ ps, PickInvL nodes P A N U heapB w wid rs c ps W h e (k + 1)) :
    PickTurnL nodes P A N U heapB w wid rs c k (.cont (W, h, e, k')) := by
  refine ⟨?_, ?_⟩
  · show ∃ ps, PickInvL nodes P A N U heapB w wid rs c ps W h e k'.val
    rw [hk']
    exact hi
  · show c.a.elems.length - k'.val < c.a.elems.length - k
    omega

theorem pickInvL_stable {c : PickCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : PickInvL nodes P A N U heapB w wid rs c ps Wk hk ek k) {W' : eval.query.world.World}
    {h' : eval.heap.Heap} {ps' : List Place} (hS : ReadStep P A N nodes w wid c.T Wk hk ps W' h' ps') :
    ReadStep P A N nodes w wid c.T c.W1 c.heap1 c.ps1 W' h' ps' ∧ FinRec nodes W' h' ps' c.lp c.a ∧
    (∀ ρ ∈ pendingPlaces (c.a.elems.take k), ∃ b, FinRec nodes W' h' ps' ρ b) ∧
    ThunksOf nodes h' ek.elems (fun t => c.E0 t ∨
      ∃ ρ ∈ pendingPlaces (c.a.elems.take k), t ∈ (recOf nodes W' h' ps' ρ).elems) ∧
    PlacesOf ps' ek.families (fun σ => c.F0 σ ∨
      ∃ ρ ∈ pendingPlaces (c.a.elems.take k), σ ∈ (recOf nodes W' h' ps' ρ).families) := by
  obtain ⟨hSk, -, -, -, hFa, -, hFin, hEk, hFk⟩ := h
  have hrk := hSk.1.rep
  obtain ⟨hFin', hrec'⟩ := fin_stable hrk hS.toR
    (L := fun ρ => ρ ∈ pendingPlaces (c.a.elems.take k)) hFin
  refine ⟨hSk.trans hS,
    (recOf_stable hS.keepsR hS.1.ext hS.1.pre hrk.table.2.1 hS.1.rep.table.2.1 hFa).1, hFin',
    ?_, ?_⟩
  · refine thunksOf_iff (thunksOf_mono hS.1.ext hEk) fun t => ?_
    exact or_congr Iff.rfl (exists_mem_congr hrec' (fun x => t ∈ x.elems)).symm
  · refine placesOf_iff (placesOf_mono hS.1.pre hFk) fun σ => ?_
    exact or_congr Iff.rfl (exists_mem_congr hrec' (fun x => σ ∈ x.families)).symm

/-- A turn of the loop of `picked_elements` whose element is pending at the place `p` of `π`, in
the ledger. -/
theorem pick_recall_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {c : PickCtx} (hroom : 4 * S P A N + 2 ≤ Usize.max)
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize}
    (h : PickInvL nodes P A N U heapB w wid rs c ps Wk hk ek k.val) (hkl : k.val < c.a.elems.length)
    (hkm : k.val + 1 ≤ Usize.max) {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes hk p π)
    (hπ : pendingPlace c.a.elems[k.val] = some π) (hU : π ∈ U.places) :
    pickRecall Wk hk ek k p ⦃ PickTurnL nodes P A N U heapB w wid rs c k.val ⦄ := by
  have hwk := h.1.1.wf
  have hcsk := h.2.2.1
  have hlk := h.2.2.2.1
  unfold pickRecall
  step with recall_slots_L E h64 hf hwe hwk hcsk hlk hp hU hroom
    as ⟨r, W2, h2, hcs2, ps2,slots, hS2, hm2, hl2, hok2, herr2, hfo2⟩
  obtain ⟨hS02, hFa2, hFin2, hE2, hFm2⟩ := pickInvL_stable h hS2
  have src : π ∈ pendingPlaces c.a.elems := List.mem_filterMap.mpr ⟨_,List.getElem_mem hkl,hπ⟩
  have added := slots.readSlots (S := (· ∈ pendingPlaces c.a.elems)) src hS2.ctx hS2.wf hl2.rep hl2.choose_spec.fams
  have seen := h.2.2.2.2.2.1.trans (h.1.ctx ▸ added)
  cases r with
  | Err e =>
    obtain ⟨rfl, hu⟩ := herr2 _ rfl
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    refine ⟨hcs2, ps2, hS02, hl2, hFa2, seen, fun hc => by simp at hc, fun e' he' => ?_⟩
    have he : e = e' := by simpa using he'
    subst he
    exact ⟨⟨_,_,hE2,hFm2⟩,π, heapExtends_place hS2.1.ext hp, hu,
      List.mem_filterMap.mpr ⟨c.a.elems[k.val], List.getElem_mem hkl, hπ⟩⟩
  | Ok val =>
    obtain ⟨a2, hra2, -, hF2⟩ := hok2 val rfl
    rw [branch_ok', bind_ok]
    dsimp only
    have hR2 : recOf nodes W2 h2 ps2 π = a2 := recOf_eq hS2.1.rep.table.2.1 hF2
    have hL2 := wl_load hl2 hS2.1.wf hf
    unfold wlR at hL2
    step with elems_add_spec hE2 hFm2 hra2 (by omega) (by omega) as ⟨el2, hE3, hF3⟩
    step as ⟨k', hk'⟩
    have hpp : pendingPlaces (c.a.elems.take (k.val + 1)) =
        pendingPlaces (c.a.elems.take k.val) ++ [π] := by
      rw [pendingPlaces_take_succ hkl, hπ, Option.toList_some]
    have hsrc : ∀ (Q : ARec → Prop), (∃ ρ ∈ pendingPlaces (c.a.elems.take (k.val + 1)),
        Q (recOf nodes W2 h2 ps2 ρ)) ↔
        (∃ ρ ∈ pendingPlaces (c.a.elems.take k.val), Q (recOf nodes W2 h2 ps2 ρ)) ∨ Q a2 := by
      intro Q
      rw [hpp]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨ρ, hm | hm, hq⟩
        · exact Or.inl ⟨ρ, hm, hq⟩
        · subst hm
          rw [hR2] at hq
          exact Or.inr hq
      · rintro (⟨ρ, hm, hq⟩ | hq)
        · exact ⟨ρ, Or.inl hm, hq⟩
        · exact ⟨π, Or.inr rfl, by rw [hR2]; exact hq⟩
    refine pickTurnL_cont_of hk' hkl ⟨ps2, hS02, hkl, hcs2, hl2, hFa2, seen, ?_, ?_, ?_⟩
    · intro ρ hρ
      rw [hpp, List.mem_append, List.mem_singleton] at hρ
      rcases hρ with hρ | rfl
      · exact hFin2 ρ hρ
      · exact ⟨a2, hF2⟩
    · refine thunksOf_iff hE3 fun t => ?_
      exact or_assoc.trans (or_congr Iff.rfl (hsrc (fun x => t ∈ x.elems)).symm)
    · refine placesOf_iff hF3 fun σ => ?_
      exact or_assoc.trans (or_congr Iff.rfl (hsrc (fun x => σ ∈ x.families)).symm)

/-- A turn of the loop of `picked_elements` in the ledger. -/
theorem pick_body_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {c : PickCtx} {is : eval.query.table.IdSet}
    (hts : List.Forall₂ (fun i t => ThunkRep nodes c.heap1 i t) (is.items.val.map (·.val))
      c.a.elems)
    (hU : ∀ σ ∈ pendingPlaces c.a.elems, σ ∈ U.places) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize}
    (h : PickInvL nodes P A N U heapB w wid rs c ps Wk hk ek k.val) :
    pickBody is Wk hk ek k ⦃ PickTurnL nodes P A N U heapB w wid rs c k.val ⦄ := by
  have hlen : is.items.val.length = c.a.elems.length := by
    simpa using hts.length_eq
  unfold pickBody
  dsimp only
  split_ifs with hlt
  · have hkl : k.val < c.a.elems.length := by scalar_tac
    have hil : k.val < is.items.val.length := by omega
    have hkm : k.val + 1 ≤ Usize.max := by scalar_tac
    step as ⟨i1, hi1⟩
    have ht1 : ThunkRep nodes c.heap1 i1.val c.a.elems[k.val] := by
      have := (List.forall₂_iff_get.mp hts).2 k.val (by simpa using hil) hkl
      simpa [← hi1] using this
    have htk : ThunkRep nodes hk i1.val c.a.elems[k.val] := Lists.thunkMono h.1.1.ext ht1
    step with pending_place_spec htk as ⟨o1, ho1r, ho1p⟩
    cases hτv : c.a.elems[k.val] with
    | ready v =>
      rw [ho1r v hτv]
      dsimp only
      step as ⟨k', hk'⟩
      have hn : pendingPlace c.a.elems[k.val] = none := by rw [hτv]; rfl
      refine pickTurnL_cont_of hk' hkl ⟨ps, ?_⟩
      obtain ⟨hSk, -, hcsk, hlk, hFa, seen, hFin, hEk, hFk⟩ := h
      have hpp : pendingPlaces (c.a.elems.take (k.val + 1)) =
          pendingPlaces (c.a.elems.take k.val) := by
        rw [pendingPlaces_take_succ hkl, hn, Option.toList_none, List.append_nil]
      exact ⟨hSk, hkl, hcsk, hlk, hFa, seen, hpp ▸ hFin, hpp ▸ hEk, hpp ▸ hFk⟩
    | pending ex Ψ =>
      obtain ⟨pp, rfl, hpp⟩ := ho1p ex Ψ hτv
      dsimp only
      have hρ : pendingPlace c.a.elems[k.val] = some ⟨Ψ, ex⟩ := by rw [hτv]; rfl
      exact pick_recall_L E h64 hf hwe hroom h hkl hkm hpp hρ
        (hU _ (List.mem_filterMap.mpr ⟨_, List.getElem_mem hkl, hρ⟩))
  · simp only [spec_ok]
    have hke : k.val = c.a.elems.length := by have := h.2.1; scalar_tac
    obtain ⟨hSk, -, hcsk, hlk, hFa, seen, hFin, hEk, hFk⟩ := h
    rw [hke, List.take_length] at hFin hEk hFk
    exact ⟨hcsk, ps, hSk, hlk, hFa, seen, fun _ => ⟨hFin, hEk, hFk⟩, fun e he => nomatch he⟩

/-- **The loop of `picked_elements` in the ledger.** -/
theorem pick_loop_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {c : PickCtx} {is : eval.query.table.IdSet}
    (hts : List.Forall₂ (fun i t => ThunkRep nodes c.heap1 i t) (is.items.val.map (·.val))
      c.a.elems)
    (hU : ∀ σ ∈ pendingPlaces c.a.elems, σ ∈ U.places) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize)
    (hx : ∃ ps, PickInvL nodes P A N U heapB w wid rs c ps x.1 x.2.1 x.2.2.1 x.2.2.2.val) :
    loop (fun (s1, h1, e1, k1) =>
        eval.query.world.World.picked_elements_loop.body is s1 h1 e1 k1) x ⦃
      PickPostL nodes P A N U heapB w wid rs c ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize) =>
      c.a.elems.length - q.2.2.2.val)
    (inv := fun q => ∃ ps, PickInvL nodes P A N U heapB w wid rs c ps q.1 q.2.1 q.2.2.1
      q.2.2.2.val)
  · rintro ⟨Wk, hk, ek, k⟩ ⟨ps, h⟩
    dsimp only
    rw [pickBody_eq]
    refine spec_mono (pick_body_L E h64 hf hwe hts hU hroom h) ?_
    rintro (y | y) hr <;> exact hr
  · exact hx

/-- **`picked_elements` in the ledger** (`picked_elements_R` without a bound on the load): the
elements and families of the records of `pickedSrc` added, the places of `pickFin` finished; on
`Err`, one of these, not finished. The open run is kept; the places recalled (`PickTouch`) are
places of the universe. -/
theorem picked_elements_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    (hwe : WfExprs nodes) {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hN : W.ctx.program.exprs.nodes.val = nodes) (hw : WfHeap nodes heap)
    (hcs : CellsSmall heap) {π0 : Place} {u : Nat}
    (h : WL nodes P A N U heapB w wid T (rs ++ [(π0, u)]) W heap ps) {p : eval.outcome.Place}
    {π : Place} (hp : PlaceRep nodes heap p π) {el : eval.query.world.Elems} {E0 : Thunk → Prop}
    {F0 : Place → Prop} (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hU : ∀ σ, PickTouch w π σ → σ ∈ U.places) (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.picked_elements W heap p el ⦃ q =>
      ElemBudget P A N (fun C => PickedBuffers C W heap p el q) ∧
      ElemsPostL nodes P A N U heapB w wid T
      rs π0 u 0 W heap ps (fun R => pickFin R π) (fun R => pickedSrc R π) E0 F0
      (fun R σ => σ ∈ pickFin R π) q ∧
      ∀ out, WorldRep nodes q.2.2.1 q.2.1 w wid out T → ReadSlots nodes W.ctx w wid T (fun σ =>
        (∃ l, π.expr.picksFrom? = some l ∧ σ = ⟨π.frame,l⟩) ∨ σ ∈ pickReads (recOf nodes q.2.1 q.2.2.1 out) π) ps out ⦄ := by
  obtain ⟨Φ, x⟩ := π
  obtain ⟨n, hn, hpk⟩ := picks_from_spec hp.2
  unfold eval.query.world.World.picked_elements
  rw [s1_node_index W.ctx p n (hN ▸ hn), bind_ok]
  step with with_call hpk as ⟨o,pickCall,ho⟩
  rcases ho with ⟨rfl, hnone⟩ | ⟨u', l, rfl, hsome, hl⟩
  · simp only [spec_ok]
    refine ⟨fun _ _ _ => ⟨n,none,hN ▸ hn,pickCall,rfl⟩,
      ⟨hcs, ps, u, le_refl _, ReadStep.refl hw h.rep, h, fun _ => ⟨?_, ?_, ?_⟩,
      fun e he => nomatch he⟩,fun out rep => ?_⟩
    · simp [pickFin, hnone]
    · exact thunksOf_iff hE fun t => by simp [pickedSrc, pickReads, hnone]
    · exact placesOf_iff hF fun σ => by simp [pickedSrc, pickReads, hnone]
    · obtain rfl := forall₂_placeRep_fun h.rep.table.1 rep.table.1
      exact fun _ mem => .inl mem
  · dsimp only
    have hlp : PlaceRep nodes heap { p with expr := u' } ⟨Φ, l⟩ := ⟨hp.1, hl⟩
    step with with_call (recall_source_L E h64 hf hwe hw hcs h hlp (hU _ (Or.inl ⟨l, hsome, rfl⟩)) hroom)
      as ⟨r, W1, heap1,call,source, hcs1, ps1,slots, hS1, hm1, hl1, hok1, herr1, hfo1⟩
    have first {S : Place → Prop} (src : S ⟨Φ,l⟩) :=
      slots.readSlots src hS1.ctx hS1.wf hl1.rep hl1.choose_spec.fams
    have initial : ∀ out, WorldRep nodes heap1 W1 w wid out T →
        ReadSlots nodes W.ctx w wid T (fun σ => (∃ l', x.picksFrom? = some l' ∧ σ = ⟨Φ,l'⟩) ∨
          σ ∈ pickReads (recOf nodes W1 heap1 out) ⟨Φ,x⟩) ps out := by
      intro out rep
      obtain rfl := forall₂_placeRep_fun hl1.rep.table.1 rep.table.1
      exact first (.inl ⟨l,hsome,rfl⟩)
    cases r with
    | Err e =>
      obtain ⟨rfl, hu1⟩ := herr1 _ rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨fun _ _ _ => ⟨n,some u',hN ▸ hn,pickCall,_,_,_,call,rfl⟩,
        ⟨hcs1, ps1, u, le_refl _, hS1, hl1, fun hc => by simp at hc, fun e' he' => ?_⟩,initial⟩
      have he : { p with expr := u' } = e' := by simpa using he'
      subst he
      exact ⟨⟨_,_,thunksOf_mono hS1.1.ext hE,placesOf_mono hS1.1.pre hF⟩,⟨Φ, l⟩, heapExtends_place hS1.1.ext hlp, hu1, by simp [pickFin, hsome]⟩
    | Ok val =>
      obtain ⟨a, hra, hrep, hFa⟩ := hok1 val rfl
      rw [branch_ok', bind_ok]
      dsimp only
      have hw1 : WfHeap nodes heap1 := hS1.1.wf
      have hr1 : WorldRep nodes heap1 W1 w wid ps1 T := hS1.1.rep
      have hRa1 : recOf nodes W1 heap1 ps1 ⟨Φ, l⟩ = a := recOf_eq hr1.table.2.1 hFa
      step with with_call (rep_is_top_spec hra.1) as ⟨b,topCall,hb⟩
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        have htop : a.rep.isTop = true := (isTop_iff _).mpr (hb.mp hbt)
        have hts := recordRep_elems hra
        unfold eval.query.world.World.picked_elements_loop
        refine spec_mono (with_call (pick_loop_L (rs := rs ++ [(π0, u)]) (c := ⟨T, W1, heap1, ps1, 0,
          ⟨Φ, l⟩, a, E0, F0⟩) E h64 hf hwe hts
          (fun σ hσ => hU σ (Or.inr ⟨l, a, hsome, hrep, htop, hσ⟩)) hroom (W1, heap1, el, 0#usize)
          ⟨ps1, ReadStep.refl hw1 hr1, Nat.zero_le _, hcs1, hl1, hFa, (fun _ m => .inl m), by simp [pendingPlaces], ?_, ?_⟩)) ?_
        · refine thunksOf_iff (thunksOf_mono hS1.1.ext hE) fun t => ?_
          simp [pendingPlaces]
        · refine placesOf_iff (placesOf_mono hS1.1.pre hF) fun σ => ?_
          simp [pendingPlaces]
        · rintro q ⟨loopCall,hcs2, ps2, hS2, hl2, hFa2, pending, hok2, herr2⟩
          have hRa : recOf nodes q.2.1 q.2.2.1 ps2 ⟨Φ, l⟩ = a := recOf_eq hS2.1.rep.table.2.1 hFa2
          have hsrc : pickedSrc (recOf nodes q.2.1 q.2.2.1 ps2) ⟨Φ, x⟩ = pendingPlaces a.elems := by
            simp only [pickedSrc, pickReads, hsome, hRa, htop, ↓reduceIte]
          have hfin : pickFin (recOf nodes q.2.1 q.2.2.1 ps2) ⟨Φ, x⟩ =
              ⟨Φ, l⟩ :: pendingPlaces a.elems := by
            simp only [pickFin, pickReads, hsome, hRa, htop, ↓reduceIte]
          refine ⟨fun plan B fund => ⟨n,some u',hN ▸ hn,pickCall,_,_,_,call,
            fund.copy (source plan val rfl),true,topCall.trans (congrArg ok hbt),loopCall⟩,
          ⟨hcs2, ps2, u, le_refl _, hS1.trans hS2, hl2, fun hq1 => ?_, fun e he => ?_⟩,?_⟩
          · obtain ⟨hFin, hE2, hF2⟩ := hok2 hq1
            beta_reduce
            rw [hfin, hsrc]
            refine ⟨fun σ hσ => ?_, hE2, hF2⟩
            rcases List.mem_cons.mp hσ with rfl | hσ
            · exact ⟨a, hFa2⟩
            · exact hFin σ hσ
          · obtain ⟨buffers,σ, hpe, hu, hm⟩ := herr2 e he
            refine ⟨buffers,σ, hpe, hu, ?_⟩
            beta_reduce
            rw [hfin]
            exact List.mem_cons_of_mem _ hm
          · intro out rep
            obtain rfl := forall₂_placeRep_fun hl2.rep.table.1 rep.table.1
            exact (first (.inl ⟨l,hsome,rfl⟩)).trans (hS1.ctx ▸ pending.map fun σ mem =>
              .inr (by simpa [pickReads,hsome,hRa,htop] using mem))
      · have hbf : b = false := by simpa using hbt
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hntop : a.rep.isTop = false := by
          cases e : a.rep.isTop
          · rfl
          · exact absurd (hb.mpr ((isTop_iff _).mp e)) hbt
        refine ⟨fun plan B fund => ⟨n,some u',hN ▸ hn,pickCall,_,_,_,call,
            fund.copy (source plan val rfl),false,topCall.trans (congrArg ok hbf),rfl⟩,
          ⟨hcs1, ps1, u, le_refl _, hS1, hl1, fun _ => ⟨?_, ?_, ?_⟩, fun e he => nomatch he⟩,initial⟩
        · intro σ hσ
          simp only [pickFin, pickReads, hsome, hRa1, hntop, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hσ
          subst hσ
          exact ⟨a, hFa⟩
        · exact thunksOf_iff (thunksOf_mono hS1.1.ext hE) fun t => by
            simp [pickedSrc, pickReads, hsome, hRa1, hntop]
        · exact placesOf_iff (placesOf_mono hS1.1.pre hF) fun σ => by
            simp [pickedSrc, pickReads, hsome, hRa1, hntop]

end Lemma.Link.QueryWorld
