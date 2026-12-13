module
public import Proofs.Query.RoomLedgerElemsF
public import Proofs.Query.RustWorldRulesComputeR

/-! The room of `compute`, route B, layer 4 (rd-run-13): **`elements` in the ledger**
(`elements_L`). The elements of the lists of the rep `A` added (`add_list_elements`:
`2 * keyedSum (listsOf A)` cells), then `pass_elements` (no cell), `member_elements` (`Dm`),
`picked_elements` (no cell), `end_elements` (`De`) and `find_elements` (`Df`), each charged to the
open run at `π0`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Ir.OutcomeReach Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.RoomLedger Lemma.Ir.Room

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {rs : Runs}

/-- **The places `elements` at `π` gives ids to**, over the reads `rd`: those of its five parts. -/
def ElemsTouch (w : World) (π : Place) (σ : Place) : Prop :=
  MemTouch w π σ ∨ PickTouch w π σ ∨ EndTouch w π σ ∨ FindTouch w π σ

/-- **`elements` in the ledger** (`elements_R` without a bound on the load): the open run at `π0`
grown by at most `2 * keyedSum (listsOf A) + Dm + De + Df`, where `Dm`, `De` and `Df` bound the
cells of `member_elements`, `end_elements` and `find_elements` at `π` by the exact records of the
world (`MemDrLe`, `EndDrLe`, `FindDrLe`). -/
theorem elements_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {π : Place} (queryWorld : QueryAStep.QWorld w A') (reached : OutcomeReach.Reached w A' π) (hc : WCtx nodes W.ctx w) (hw : WfHeap nodes heap) (hcs : CellsSmall heap) {π0 : Place}
    {u : Nat} (h : WL nodes P A N U heapB w wid T (rs ++ [(π0, u)]) W heap ps)
    {p : eval.outcome.Place} (hp : PlaceRep nodes heap p π)
    {reads : eval.query.table.IdSet} {rd : List Place} (hrd : PlacesOf ps reads (· ∈ rd))
    (route : ∀ q ∈ rd, DemE w π q ∧ OperandNeed w π q)
    {rep : eval.query.table.Rep} {Ar : ARep} (hA : RepRep nodes heap rep Ar)
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} {F0 : Place → Prop}
    (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hU : ∀ σ, ElemsTouch w π σ → σ ∈ U.places) {Dm De Df : Nat} (hDm : MemDrLe w π Dm)
    (hDe : EndDrLe w π De) (hDf : FindDrLe w π Df)
    (hu : u + (2 * keyedSum (listsOf Ar) + Dm + De + Df) ≤ U.dr π0)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.elements W heap p rep reads el ⦃ q =>
      ElemBudget P A N (fun C => ElementsWork C SizedPair W heap p rep reads el q) ∧
      ElemsPostL nodes P A N U heapB w wid T
      rs π0 u (2 * keyedSum (listsOf Ar) + Dm + De + Df) W heap ps
      (fun R => elemsFin w R π rd)
      (fun R => passSrc π rd ++ memberSrc w R π rd ++ pickedSrc R π ++ endSrc R π ++ foundSrc R π)
      (fun t => E0 t ∨ t ∈ elemsOfVals (listsOf Ar)) F0 (fun R σ => σ ∈ elemsFin w R π rd) q ∧
      ∀ out, WorldRep nodes q.2.2.1 q.2.1 w wid out T → RuleTail nodes W.ctx w wid T π ps out ⦄ := by
  let history (V : eval.query.world.World) (h : eval.heap.Heap) :=
    ∀ out, WorldRep nodes h V w wid out T → RuleTail nodes W.ctx w wid T π ps out
  set K := 2 * keyedSum (listsOf Ar) with hK
  have hR0 := wl_room h hw hf (c := K) (by omega)
  have hL0 := wl_load h hw hf
  unfold wlR at hL0
  rw [elements_eq]
  refine spec_bind (with_call (add_list_elements_spec hw hA hE (by omega))) ?_
  rintro ⟨heap1, el1⟩ ⟨listCall,hGrew, -, hfam, hE1⟩
  simp only at hGrew hfam hE1
  obtain ⟨hS1, hl1⟩ := wl_grow h hGrew.1 hGrew.2.1 hGrew.2.2.1 (c := K) (by omega)
  have hw1 : WfHeap nodes heap1 := hGrew.2.1
  have hp1 := heapExtends_place hGrew.1 hp
  have hF1 : PlacesOf ps el1.families F0 := hfam ▸ hF
  have hcs1 : CellsSmall heap1 := hGrew.2.2.2 hcs
  have hN : W.ctx.program.exprs.nodes.val = nodes := hc.nodes.symm
  refine spec_mono (P₀ := fun q => ElemsPostL nodes P A N U heapB w wid T rs π0 (u + K)
    (0 + (Dm + (0 + (De + Df)))) W heap1 ps
    (fun R => passSrc π rd ++ (memberFin w R π rd ++ (pickFin R π ++ (endFin R π ++ findFin R π))))
    (fun R => passSrc π rd ++ (memberSrc w R π rd ++ (pickedSrc R π ++ (endSrc R π ++
      foundSrc R π))))
    (fun t => E0 t ∨ t ∈ elemsOfVals (listsOf Ar)) F0
    (fun R σ => σ ∈ passSrc π rd ++ (memberFin w R π rd ++ (pickFin R π ++ (endFin R π ++
      findFin R π)))) q ∧ history q.2.1 q.2.2.1 ∧
        ElemBudget P A N (fun C => ElemChain C SizedPair p reads [.pass,.member,.picked,.last,.find]
          W heap1 el1 q)) ?_ fun q ⟨hq,hist,chain⟩ => by
      refine ⟨fun plan C fund => ⟨heap1,el1,listCall,listCopy hA (givenCounts hf h hw plan).1 h64 hw
        (ledgerBytes hf hl1 hw1 hcs1 plan) listCall,
        sizedPair hf hl1 hw1 hE1 hF1 plan,chain plan C fund⟩,?_,hist⟩
      have h2 := elemsPostL_congr (Fin' := fun R => elemsFin w R π rd)
        (Src' := fun R => passSrc π rd ++ memberSrc w R π rd ++ pickedSrc R π ++ endSrc R π ++
          foundSrc R π) (Er' := fun R σ => σ ∈ elemsFin w R π rd) (le_refl _)
        (fun R σ hσ => by simpa [elemsFin, or_assoc] using hσ)
        (fun R σ => by simp)
        (fun R σ hσ => by simpa [elemsFin, or_assoc] using hσ)
        (elemsPostL_pre hS1 hq)
      obtain ⟨hcs', ps', u', hu', hS', hl', hok', herr'⟩ := h2
      exact ⟨hcs', ps', u', by omega, hS', hl', hok', herr'⟩
  -- pass
  have pass := pass_elements_L E h64 hf hwe hN hw1 hcs1 hl1 hp1
    (placesOf_mono (List.prefix_refl _) hrd) hE1 hF1
    (fun σ hσ => hl1.choose_spec.ledger.places σ (placesOf_mem hrd (List.mem_filter.mp hσ).1)) hroom
  refine thenE_L hf (finSrcOk_pass π rd) (spec_mono (with_call pass) ?_) ?_
  · rintro ⟨r,V,h,el⟩ ⟨call,post,slots⟩
    refine ⟨post,(fun out' rep => ?_),fun _ _ _ => .pass call⟩
    intro q mem
    rcases slots out' rep q mem with held | ⟨src,atSrc,dest⟩
    · exact .inl held
    · have need := route src (List.mem_filter.mp atSrc).1
      exact .inr ⟨src,need.1,need.2,dest⟩
  intro W2 heap2 ps2 el2 u2 hu2 hS2 hcs2 hl2 hE2 hF2 hist2
  have hc2 : WCtx nodes W2.ctx w := hS2.1.ctx ▸ hc
  have hp2 := heapExtends_place hS2.1.ext hp1
  -- member
  have member := member_elements_L E h64 hf hwe hc2 hS2.1.wf hcs2 hl2
    hp2 (placesOf_mono hS2.1.pre hrd) hE2 hF2 (fun σ hσ => hU σ (Or.inl hσ)) hDm (by omega) hroom
  refine thenE_L hf (finSrcOk_member π rd) (spec_mono (with_call member) ?_) ?_
  · rintro ⟨r,V,h,el⟩ ⟨call,detail,post,slots⟩
    refine ⟨post,(fun out' rep => ?_),fun plan C fund => .member call (detail plan C fund)⟩
    apply (hist2 _ hS2.rep).withReads
    rw [← hS2.ctx]
    apply (slots _ rep).map
    intro src atSrc
    have dem : DemE w π src := .inl (atSrc.demands reached)
    exact ⟨dem,operandNeed_of_dem dem (by
      rintro Φ l fb rfl
      obtain ⟨_,_,eq,_⟩ := atSrc
      cases eq)⟩
  intro W3 heap3 ps3 el3 u3 hu3 hS3 hcs3 hl3 hE3 hF3 hist3
  have hc3 : WCtx nodes W3.ctx w := hS3.1.ctx ▸ hc2
  have hp3 := heapExtends_place hS3.1.ext hp2
  -- picked
  have picked := picked_elements_L E h64 hf hwe hc3.nodes.symm hS3.1.wf hcs3
    hl3 hp3 hE3 hF3 (fun σ hσ => hU σ (Or.inr (Or.inl hσ))) hroom
  refine thenE_L hf (finSrcOk_picked π) (spec_mono (with_call picked) ?_) ?_
  · rintro ⟨r,V,h,el⟩ ⟨call,detail,post,slots⟩
    refine ⟨post,(fun out' rep => ?_),fun plan C fund => .picked call (detail plan C fund)⟩
    apply (hist3 _ hS3.rep).withReads
    rw [← hS3.ctx.trans hS2.ctx]
    apply (slots _ rep).map
    intro src atSrc
    have dem : DemE w π src := .inl (pickErr_demands rep reached atSrc)
    exact ⟨dem,operandNeed_of_dem dem (by
      rintro Φ l fb rfl
      simp [pickReads,Expr.picksFrom?] at atSrc)⟩
  intro W4 heap4 ps4 el4 u4 hu4 hS4 hcs4 hl4 hE4 hF4 hist4
  have hc4 : WCtx nodes W4.ctx w := hS4.1.ctx ▸ hc3
  have hp4 := heapExtends_place hS4.1.ext hp3
  -- end
  have last := end_elements_L E h64 hf hwe hc4.nodes.symm hS4.1.wf hcs4 hl4
    hp4 hE4 hF4 (fun σ hσ => hU σ (Or.inr (Or.inr (Or.inl hσ)))) hDe (by omega) hroom
  refine thenE_L hf (finSrcOk_end π) (spec_mono (with_call last) ?_) ?_
  · rintro ⟨r,V,h,el⟩ ⟨call,detail,post,slots⟩
    refine ⟨post,(fun out' rep => ?_),fun plan C fund => .last call (detail plan C fund)⟩
    apply (hist4 _ hS4.rep).withReads
    rw [← hS4.ctx.trans (hS3.ctx.trans hS2.ctx)]
    apply (slots _ rep).map
    intro src atSrc
    have dem : DemE w π src := .inl (elementsErr_demands (rd := []) rep reached (by simp)
      (List.mem_append_right _ atSrc))
    exact ⟨dem,operandNeed_of_dem dem (by
      rintro Φ l fb rfl
      simp [endFin,endKind] at atSrc)⟩
  intro W5 heap5 ps5 el5 u5 hu5 hS5 hcs5 hl5 hE5 hF5 hist5
  have hc5 : WCtx nodes W5.ctx w := hS5.1.ctx ▸ hc4
  -- find
  refine spec_mono (with_call (find_elements_L E h64 hf hwe hc5.nodes.symm hS5.1.wf hcs5 hl5
    (heapExtends_place hS5.1.ext hp4) hE5 hF5
    (fun σ hσ => hU σ (Or.inr (Or.inr (Or.inr hσ)))) hDf (by omega) hroom)) ?_
  rintro ⟨r,X,heap6,el6⟩ ⟨call,detail,post,slots⟩
  refine ⟨post,(fun out rep => ?_),fun plan C fund =>
    .last (.find call (detail plan C fund)) (post.sized hf plan)⟩
  apply (hist5 _ hS5.rep).withReads
  rw [← hS5.ctx.trans (hS4.ctx.trans (hS3.ctx.trans hS2.ctx))]
  apply (slots _ rep).map
  intro src atSrc
  have dem : DemE w π src := .inl (findFin_demands queryWorld rep reached atSrc)
  exact ⟨dem,operandNeed_of_dem dem (by
    rintro Φ l fb rfl
    simp [findFin,findKind] at atSrc)⟩

end Lemma.Link.QueryWorld
