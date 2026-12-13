module
public import Proofs.Query.BodyBuffers

/-! The room of `compute`, route B, layer 4 (rd-run-9, rd-run-10): **`body_rules` in the ledger**
(`body_rules_L`). The rule reads the list place and, at a `Top` list, the body at the unknown
element (`recall`, counted by the renamer's memo), gives both places ids (`World::id`, places of the
universe), and interns at most three cells: the pending thunk of the list, the frame of the unknown
element, and for `map` the pending thunk of the body there. They are charged by count to the open
run at the place (`wl_bump`, option A of sl-run-2): `3` of its `U.dr`. The room is
`8 * S + 2 ≤ Usize.max` (two sets of outcomes joined: `repSize_le` gives `3` per cell each). -/

@[expose] public section

open Classical Lemma.Machine.GlobalBytes

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.RoomLedger Lemma.Ir.Room

/-- The list is recalled before testing its rep. Only a top list needs a body slot. -/
def BodyOperand (w : World) (π q : Place) : Prop :=
  (∃ l b, π.expr.bodyOp? = some (l,b) ∧ q = ⟨π.frame,l⟩) ∨ MayReadOwn w π q

/-- **What `body_rules` gives in the ledger**: `BodyPost` with the world ledger in place of the
bound on the load, the heap small, and the cells it makes (at most `3`: the pending thunk of the
list, the frame of the unknown element and, for `map`, the pending thunk of the body there) charged
to the open run at `π`, which had made `u` cells before. -/
def BodyPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs) (u : Nat)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (π : Place) (A0 : ARep) (S0 : Place → Prop) (E0 : Thunk → Prop)
    (el0 : eval.query.world.Elems)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.Rep × eval.query.table.IdSet × eval.query.world.Elems) : Prop :=
  CellsSmall q.2.2.1 ∧ ∃ ps' u', u' ≤ u + 3 ∧ ReadSlots nodes W0.ctx w wid T (BodyOperand w π) ps0 ps' ∧
    ReadStep P A N nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧
    WL nodes P A N U heapB w wid T (rs ++ [(π, u')]) q.2.1 q.2.2.1 ps' ∧ q.2.2.2.2.2.families = el0.families ∧
    (q.1 = .Ok () →
      (∃ C, RepRep nodes q.2.2.1 q.2.2.2.1 C ∧
        ARep.Same C (bodyRep (recOf nodes q.2.1 q.2.2.1 ps') π A0)) ∧
      (∀ σ ∈ bodyFin (recOf nodes q.2.1 q.2.2.1 ps') π,
        ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' σ a) ∧
      PlacesOf ps' q.2.2.2.2.1 (fun σ => S0 σ ∨ σ ∈ bodyReads (recOf nodes q.2.1 q.2.2.1 ps') π) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.2.2.elems
        (fun t => E0 t ∨ t ∈ mapEls (recOf nodes q.2.1 q.2.2.1 ps') π)) ∧
    (∀ e, q.1 = .Err e → (∃ C S E, RepRep nodes q.2.2.1 q.2.2.2.1 C ∧ PlacesOf ps' q.2.2.2.2.1 S ∧
        ThunksOf nodes q.2.2.1 q.2.2.2.2.2.elems E) ∧
      ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      BodyErr (recOf nodes q.2.1 q.2.2.1 ps') π σ)

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {rs : Runs} {u : Nat}

/-- One object interned adds at most one cell. -/
theorem newObjs_one_le {heap heap' : eval.heap.Heap} {o : SObj}
    (h : NewObjs nodes (· = o) heap heap') :
    heap'.cells.val.length ≤ heap.cells.val.length + 1 := by
  obtain ⟨os, hnd, hX, -, -, hc⟩ := h
  have : os.length ≤ 1 := by
    rcases os with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp
    · simp
    · exfalso
      have ha := hX a (by simp)
      have hb := hX b (by simp)
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      exact hnd.1.1 (ha.trans hb.symm)
  omega

/-- **`body_rules` in the ledger once the node is known.** -/
theorem body_core_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    {Φ : Frame} {x : Expr} (h : WL nodes P A N U heapB w wid T (rs ++ [(⟨Φ, x⟩, u)]) W heap ps)
    {p : eval.outcome.Place} {l b : Expr} (hp : PlaceRep nodes heap p ⟨Φ, x⟩)
    (hbo : x.bodyOp? = some (l, b)) {ul ub : Usize} (hul : ExprRep nodes ul.val l)
    (hub : ExprRep nodes ub.val b) {pb mb : Bool} (hpb : pb = true ↔ x = .product l b)
    (hmb : mb = true ↔ x = .map l b) {rep : eval.query.table.Rep} {A0 : ARep}
    (hA : RepRep nodes heap rep A0) {reads : eval.query.table.IdSet} {S0 : Place → Prop}
    (hS : PlacesOf ps reads S0) {el : eval.query.world.Elems} {E0 : Thunk → Prop}
    (hE : ThunksOf nodes heap el.elems E0)
    (hu : u + 3 ≤ U.dr ⟨Φ, x⟩)
    (hUl : (⟨Φ, l⟩ : Place) ∈ U.places) (hUb : MayReadOwn w ⟨Φ,x⟩ (bodyPlace ⟨Φ,x⟩ l b) → bodyPlace ⟨Φ, x⟩ l b ∈ U.places)
    (hroom : 8 * S P A N + 2 ≤ Usize.max) :
    bodyCore W heap p rep reads el ul ub pb mb ⦃ q => RuleBudget P A N reads (fun C => RuleBodyRun C W heap p rep reads el ul ub pb mb q) ∧
      BodyPostL nodes P A N U heapB w wid T rs u W heap ps
      ⟨Φ, x⟩ A0 S0 E0 el q ⦄ := by
  have hlp : PlaceRep nodes heap { p with expr := ul } ⟨Φ, l⟩ := ⟨hp.1, hul⟩
  unfold bodyCore
  step with with_call (rep_source_L E h64 hf hwe hw hcs h hlp hUl (by omega)) as
    ⟨r, W1, heap1,listCall,source, hcs1, ps1, recalled, hS1, hmem1, hl1, hok1, herr1, _⟩
  have fromList := recalled.readSlots (S := BodyOperand w ⟨Φ,x⟩) (.inl ⟨l,b,hbo,rfl⟩)
    hS1.ctx hS1.wf hl1.rep hl1.choose_spec.fams
  have hL1 := wl_load hl1 hS1.1.wf hf
  unfold wlR at hL1
  cases r with
  | Err e =>
    obtain ⟨rfl, hu1⟩ := herr1 _ rfl
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    refine ⟨fun _ _ _ _ => ⟨_,_,_,listCall,rfl⟩,hcs1, ps1, u, by omega, fromList, hS1, hl1, rfl, fun h => (nomatch h), fun e' he' => ?_⟩
    injection he' with he'
    subst he'
    exact ⟨⟨_,_,_,repRep_mono hS1.1.ext hA,placesOf_mono hS1.1.pre hS,
      thunksOf_mono hS1.1.ext hE⟩,⟨Φ, l⟩, heapExtends_place hS1.1.ext hlp, hu1, l, b, hbo, Or.inl rfl⟩
  | Ok val =>
    obtain ⟨a, hra, hFa⟩ := hok1 val rfl
    rw [branch_ok', bind_ok]
    dsimp only
    have hnd1 := hS1.1.rep.table.2.1
    have hRa1 : recOf nodes W1 heap1 ps1 ⟨Φ, l⟩ = a := recOf_eq hnd1 hFa
    obtain ⟨rc,recallList,sameList,paidList⟩ := source val rfl
    step with with_call (rep_is_top_spec hra) as ⟨bt,topCall, hbt⟩
    by_cases hbtt : bt = true
    swap
    · have hbf : bt = false := by simpa using hbtt
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, spec_ok]
      have hntop : a.rep.isTop = false := by
        cases e : a.rep.isTop
        · rfl
        · exact absurd (hbt.mpr ((isTop_iff _).mp e)) hbtt
      have hntop' : (recOf nodes W1 heap1 ps1 ⟨Φ, l⟩).rep.isTop = false := by
        rw [hRa1]; exact hntop
      refine ⟨fun plan B fund _ => ⟨_,_,_,listCall,⟨listCall,rc,recallList,sameList,
        fund.copy (paidList plan)⟩,false,topCall.trans (congrArg ok hbf),rfl⟩,
        hcs1, ps1, u, by omega, fromList, hS1, hl1, rfl,
        fun _ => ⟨⟨A0, repRep_mono hS1.1.ext hA, ?_⟩, ?_, ?_, ?_⟩, fun e he => (nomatch he)⟩
      · simp only [bodyRep, hbo, hntop', Bool.false_eq_true, ↓reduceIte]
        exact ARep.Same.refl _
      · intro σ hσ
        simp only [bodyFin, hbo, hntop', Bool.false_eq_true, false_and, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hσ
        subst hσ
        exact ⟨a, hFa⟩
      · exact placesOf_iff (placesOf_mono hS1.1.pre hS) (fun σ => by
          simp [bodyReads, hbo, hntop'])
      · exact thunksOf_iff (thunksOf_mono hS1.1.ext hE) (fun t => by
          simp [mapEls_notTop hbo hntop'])
    · simp only [hbtt, ↓reduceIte]
      have htop : a.rep.isTop = true := (isTop_iff _).mpr (hbt.mp hbtt)
      -- the list place
      have hlp1 : PlaceRep nodes heap1 { p with expr := ul } ⟨Φ, l⟩ :=
        placeRep_mono (nodesMono_refl nodes) hS1.1.ext hlp
      step with with_call (id_hit_L hf hwe hS1.1.wf hl1 hlp1 hUl (by omega)) as ⟨i, W2,listId, ps2, hit, hS2, hi2, hl2⟩
      have slots2 : ps2 = ps1 := hit hmem1
      have hL2 := wl_load hl2 hS1.1.wf hf
      unfold wlR at hL2
      step with with_call (placesOf_insert (placesOf_mono (hS1.1.pre.trans hS2.1.pre) hS) hi2 (by omega))
        as ⟨u1, reads1,firstIns, hrd1⟩
      have hΦ1 : FrameRep nodes heap1 p.frame.val Φ :=
        frameRep_mono (nodesMono_refl nodes) hS1.1.ext hp.1
      obtain ⟨lt0, heap20, e2, hg2, hcs2g, hlt, hn2⟩ :=
        thunk_pending_new hwe hS2.1.wf (by omega) hul hΦ1
      step with spec_eq_ok e2 as ⟨lt, heap2, h2a, h2b⟩
      subst h2a h2b
      have hΦ2 : FrameRep nodes heap2 p.frame.val Φ :=
        frameRep_mono (nodesMono_refl nodes) hg2.1 hΦ1
      have hroom2 : heap2.cells.val.length + 2 ≤ Usize.max := by
        have := newObjs_one_le hn2
        omega
      obtain ⟨bf0, heap30, e3, hg3, hcs3g, hbf, hn3⟩ := frame_extend_new hwe hg2.2.1 hroom2 hΦ2
        hp.2 hlt natRep_zero
      step with spec_eq_ok e3 as ⟨bf, heap3, h3a, h3b⟩
      subst h3a h3b
      have hS3 := ReadStep.of_stp_same (P := P) (A := A) (N := N) (stpF_heap hS2.1.rep (hg2.trans hg3)).1.toStp
      have hl3 : WL nodes P A N U heapB w wid T (rs ++ [(⟨Φ, x⟩, u + 2)]) W2 heap3 ps2 :=
        wl_bump hl2 (heapExtends_trans hg2.1 hg3.1)
          (by have := newObjs_one_le hn2; have := newObjs_one_le hn3; omega) (by omega)
      have hcs3 : CellsSmall heap3 := hcs3g (hcs2g hcs1)
      have hbp : PlaceRep nodes heap3 { frame := bf, expr := ub } (bodyPlace ⟨Φ, x⟩ l b) :=
        ⟨hbf, hub⟩
      have hL3 := wl_load hl3 hS3.1.wf hf
      unfold wlR at hL3
      obtain ⟨o,possible,present⟩ := present_of_recOf hS1.rep (hRa1 ▸ htop)
      have body : BodyOperand w ⟨Φ,x⟩ (bodyPlace ⟨Φ,x⟩ l b) := .inr (.body hbo possible present)
      have hUb := hUb (.body hbo possible present)
      step with with_call (id_slots_L hf hwe hS3.1.wf hl3 hbp hUb (by omega)) as
        ⟨i1, W3, lookup, ps3, change, hS4, hi3, hl4⟩
      have fromBody : ReadSlots nodes W.ctx w wid T (BodyOperand w ⟨Φ,x⟩) ps ps3 := by
        intro q mem
        rcases change with rfl | ⟨fresh,rfl⟩
        · exact fromList q (slots2 ▸ mem)
        rcases List.mem_append.mp mem with old | newSlot
        · exact fromList q (slots2 ▸ old)
        cases List.mem_singleton.mp newSlot
        exact .inr ⟨_,body,.inl ⟨rfl,W2,heap3,ps2,_,i1,W3,hS2.ctx.trans hS1.ctx,
          hl3.rep,hbp,lookup,fresh,hi3,hl4.rep⟩⟩
      have hL4 := wl_load hl4 hS3.1.wf hf
      unfold wlR at hL4
      step with with_call (placesOf_insert (placesOf_mono hS4.1.pre hrd1) hi3 (by omega)) as ⟨u2, reads2,secondIns, hrd2⟩
      have hS13 : ReadStep P A N nodes w wid T W heap ps W3 heap3 ps3 := ((hS1.trans hS2).trans hS3).trans hS4
      have hnd3 := hS13.1.rep.table.2.1
      obtain ⟨hFa3, hRa3⟩ := recOf_stable (hS2.trans (hS3.trans hS4)).keepsR
        (hS2.trans (hS3.trans hS4)).1.ext (hS2.trans (hS3.trans hS4)).1.pre hnd1 hnd3 hFa
      rw [hRa1] at hRa3
      have active {q prod map} (finish : P.queryRoom A N ≤ roomCap → ∀ B,
          BufferFunding B → BodyFinish B W3 heap3 ⟨bf,ub⟩ rep reads2 el prod map q) :
          RuleBudget P A N reads (fun C => RuleBodyRun C W heap p rep reads el ul ub prod map q) := by
        intro plan B fund start
        have first := fund.insert start firstIns hrd1 (givenCounts hf hl2 hS2.wf plan).2
        have second := fund.insert first secondIns hrd2 (givenCounts hf hl4 hS4.wf plan).2
        exact ⟨_,_,_,listCall,⟨listCall,rc,recallList,sameList,fund.copy (paidList plan)⟩,
          true,topCall.trans (congrArg ok hbtt),i,W2,u1,reads1,lt,heap2,bf,heap3,i1,W3,u2,reads2,
          listId,firstIns,first,e2,e3,
          ((StoreRun.intern (d := .Pending ul p.frame) e2).join (frameWrite e3) And.intro).paid
            hS2.wf h64 (ledgerBytes hf hl3 hS3.wf hcs3 plan),
          lookup,secondIns,second,finish plan B fund⟩
      by_cases hpbt : pb = true
      · -- `product`
        have hxp := hpb.mp hpbt
        have hmbf : mb = false := by
          cases e : mb
          · rfl
          · have := hmb.mp e; rw [hxp] at this; cases this
        simp only [hpbt, ↓reduceIte]
        step with with_call (rep_source_L E h64 hf hwe hS13.1.wf hcs3 hl4 hbp hUb (by omega)) as
          ⟨r1, W4, heap4,bodyCall,child, hcs5, ps4, bodyRecall, hS5, hmem5, hl5, hok5, herr5, _⟩
        have images := bodyRecall.readSlots body hS5.ctx hS5.wf hl5.rep hl5.choose_spec.fams
        have covered := fromBody.trans (hS13.ctx ▸ images)
        have hL5 := wl_load hl5 hS5.1.wf hf
        unfold wlR at hL5
        have hS15 := hS13.trans hS5
        cases r1 with
        | Err e =>
          obtain ⟨rfl, hu5⟩ := herr5 _ rfl
          rw [branch_err', bind_ok]
          simp only [from_residual_err', bind_ok, spec_ok]
          refine ⟨active (by
            intro plan B fund
            simp only [BodyFinish,↓reduceIte]
            exact ⟨_,_,_,bodyCall,rfl⟩),hcs5, ps4, u + 2, by omega, covered, hS15, hl5, rfl, fun h => (nomatch h), fun e' he' => ?_⟩
          injection he' with he'
          subst he'
          have hnd4 := hS15.1.rep.table.2.1
          obtain ⟨-, hRa4⟩ := recOf_stable hS5.keepsR hS5.1.ext hS5.1.pre hnd3 hnd4 hFa3
          rw [hRa3] at hRa4
          exact ⟨⟨_,_,_,repRep_mono hS15.1.ext hA,placesOf_mono hS5.1.pre hrd2,
            thunksOf_mono hS15.1.ext hE⟩,_, heapExtends_place hS5.1.ext hbp, hu5, l, b, hbo,
            Or.inr ⟨by rw [hRa4]; exact htop, rfl⟩⟩
        | Ok val1 =>
          obtain ⟨a1, hra1, hFa1⟩ := hok5 val1 rfl
          rw [branch_ok', bind_ok]
          dsimp only
          have hnd4 := hS15.1.rep.table.2.1
          obtain ⟨hFa4, hRa4⟩ := recOf_stable hS5.keepsR hS5.1.ext hS5.1.pre hnd3 hnd4 hFa3
          rw [hRa3] at hRa4
          have hRb4 : recOf nodes W4 heap4 ps4 (bodyPlace ⟨Φ, x⟩ l b) = a1 := recOf_eq hnd4 hFa1
          have hA4 := repRep_mono hS15.1.ext hA
          have hszA := repSize_le hA4
          have hsz1 := repSize_le hra1
          step with with_call (rep_join_spec eqvV (eqvV_iff hS15.1.wf) hA4 hra1 (by omega))
            as ⟨rep1,join1, C1, hC1, hC1s⟩
          step with with_call (parts_empty_spec nodes heap4) as ⟨pp,empty, hpp⟩
          have hszC := repSize_le hC1
          step with with_call (rep_join_spec eqvV (eqvV_iff hS15.1.wf) hC1 (top_empty_rep hpp)
            (by rw [topR_size]; omega)) as ⟨rep2,join2, C2, hC2, hC2s⟩
          simp only [hmbf, Bool.false_eq_true, ↓reduceIte, spec_ok]
          refine ⟨active (by
            intro plan B fund
            simp only [BodyFinish,↓reduceIte]
            obtain ⟨copy,recallBody,sameBody,paidBody⟩ := child val1 rfl
            have cells := (givenCounts hf hl5 hS5.wf plan).1
            exact ⟨_,_,_,bodyCall,rep1,rep2,⟨bodyCall,copy,recallBody,sameBody,fund.copy (paidBody plan)⟩,
              ⟨join1,fund.join cells hA4 hra1 hC1 join1⟩,
              fund.top cells hC1 empty (top_empty_rep hpp) join2 hC2,rfl⟩),
            hcs5, ps4, u + 2, by omega, covered, hS15, hl5, rfl, fun _ => ⟨⟨C2, hC2, ?_⟩, ?_, ?_, ?_⟩,
            fun e he => (nomatch he)⟩
          · have e1 : bodyRep (recOf nodes W4 heap4 ps4) ⟨Φ, x⟩ A0 =
                ARep.join eqvV (ARep.join eqvV A0 a1.rep) topR := by
              simp only [bodyRep, hbo, hRa4, htop, hRb4, ↓reduceIte]
              simp only [hxp, ↓reduceIte]
            rw [e1]
            exact ARep.Same.trans' hC2s (ARep.Same.join' eqvV hC1s (ARep.Same.refl _))
          · intro σ hσ
            have hbf : bodyFin (recOf nodes W4 heap4 ps4) ⟨Φ, x⟩ =
                [⟨Φ, l⟩, bodyPlace ⟨Φ, x⟩ l b] := by
              simp only [bodyFin, hbo, hRa4, htop, true_and]
              simp only [hxp, ↓reduceIte]
            rw [hbf] at hσ
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
            rcases hσ with rfl | rfl
            · exact ⟨a, hFa4⟩
            · exact ⟨a1, hFa1⟩
          · refine placesOf_iff (placesOf_mono hS5.1.pre hrd2) (fun σ => ?_)
            simp only [bodyReads, hbo, hRa4, htop, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false, or_assoc]
          · refine thunksOf_iff (thunksOf_mono hS15.1.ext hE) (fun t => ?_)
            rw [mapEls_notMap (fun hm => by rw [hxp] at hm; cases hm) hbo]
            simp
      · have hpbf : pb = false := by simpa using hpbt
        simp only [hpbf, Bool.false_eq_true, ↓reduceIte]
        have hxp : x ≠ .product l b := fun hx => absurd (hpb.mpr hx) hpbt
        have hA3 := repRep_mono hS13.1.ext hA
        have hszA := repSize_le hA3
        step with with_call (parts_empty_spec nodes heap3) as ⟨pp,empty, hpp⟩
        step with with_call (rep_join_spec eqvV (eqvV_iff hS13.1.wf) hA3 (top_empty_rep hpp)
          (by rw [topR_size]; omega)) as ⟨rep1,join1, C1, hC1, hC1s⟩
        have e1 : bodyRep (recOf nodes W3 heap3 ps3) ⟨Φ, x⟩ A0 = ARep.join eqvV A0 topR := by
          simp only [bodyRep, hbo, hRa3, htop, ↓reduceIte]
          simp only [hxp, ↓reduceIte]
        have hfin : ∀ σ ∈ bodyFin (recOf nodes W3 heap3 ps3) ⟨Φ, x⟩,
            ∃ a, FinRec nodes W3 heap3 ps3 σ a := by
          intro σ hσ
          simp only [bodyFin, hbo, hRa3, htop, hxp, and_false, ↓reduceIte, List.mem_cons,
            List.not_mem_nil, or_false] at hσ
          subst hσ
          exact ⟨a, hFa3⟩
        have hrd : PlacesOf ps3 reads2 (fun σ => S0 σ ∨
            σ ∈ bodyReads (recOf nodes W3 heap3 ps3) ⟨Φ, x⟩) := by
          refine placesOf_iff hrd2 (fun σ => ?_)
          simp only [bodyReads, hbo, hRa3, htop, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc]
        by_cases hmbt : mb = true
        · have hxm := hmb.mp hmbt
          subst hxm
          simp only [hmbt, ↓reduceIte]
          have hbf3 : FrameRep nodes heap3 bf.val (bodyPlace ⟨Φ, .map l b⟩ l b).frame := hbf
          obtain ⟨i20, heap40, e4, hg4, hcs4g, hi2t, hn4⟩ :=
            thunk_pending_new hwe hS13.1.wf (by omega) hub hbf3
          step with spec_eq_ok e4 as ⟨i2, heap4, h4a, h4b⟩
          subst h4a h4b
          have hS6 := ReadStep.of_stp_same (P := P) (A := A) (N := N) (stpF_heap hS13.1.rep hg4).1.toStp
          have hl6 : WL nodes P A N U heapB w wid T (rs ++ [(⟨Φ, .map l b⟩, u + 2 + 1)]) W3 heap4
              ps3 := wl_bump hl4 hg4.1 (newObjs_one_le hn4) (by omega)
          have hE4 := thunksOf_mono (heapExtends_trans hS13.1.ext hg4.1) hE
          have hroom4 : heap4.cells.val.length + 2 ≤ Usize.max := by
            have := newObjs_one_le hn4
            omega
          step with with_call (thunksOf_insert hE4 hi2t hroom4) as ⟨u3, is,mapIns, his⟩
          have hS16 := hS13.trans hS6
          have hnd6 := hS16.1.rep.table.2.1
          have hFa6 := (recOf_stable hS6.keepsR hS6.1.ext hS6.1.pre hnd3 hnd6 hFa3).1
          have hRa6 : recOf nodes W3 heap4 ps3 ⟨Φ, l⟩ = a := recOf_eq hnd6 hFa6
          have hxp' : (Expr.map l b) ≠ .product l b := by intro e; cases e
          refine ⟨active (by
            intro plan B fund
            simp only [BodyFinish,Bool.false_eq_true,↓reduceIte]
            exact ⟨rep1,fund.top (givenCounts hf hl4 hS4.wf plan).1 hA3 empty (top_empty_rep hpp) join1 hC1,⟨_,_,_,_,e4,
              (StoreRun.intern (d := .Pending ub bf) e4).paid hS13.wf h64
                (ledgerBytes hf hl6 hg4.2.1 (hcs4g hcs3) plan),mapIns,rfl⟩⟩),
            hcs4g hcs3, ps3, u + 2 + 1, by omega, fromBody, hS16, hl6, rfl,
            fun _ => ⟨⟨C1, repRep_mono hg4.1 hC1, ?_⟩, ?_, ?_, ?_⟩, fun e he => (nomatch he)⟩
          · have e6 : bodyRep (recOf nodes W3 heap4 ps3) ⟨Φ, .map l b⟩ A0 =
                ARep.join eqvV A0 topR := by
              simp only [bodyRep, hbo, hRa6, htop, ↓reduceIte]
              simp only [hxp', ↓reduceIte]
            rw [e6]; exact hC1s
          · intro σ hσ
            simp only [bodyFin, hbo, hRa6, htop, hxp', and_false, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false] at hσ
            subst hσ
            exact ⟨a, hFa6⟩
          · refine placesOf_iff hrd2 (fun σ => ?_)
            simp only [bodyReads, hbo, hRa6, htop, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false, or_assoc]
          · rw [mapEls_map (by rw [hRa6]; exact htop)]
            exact thunksOf_iff his (fun t => by simp)
        · have hmbf : mb = false := by simpa using hmbt
          have hxm : x ≠ .map l b := fun hx => absurd (hmb.mpr hx) hmbt
          simp only [hmbf, Bool.false_eq_true, ↓reduceIte, spec_ok]
          refine ⟨active (by
            intro plan B fund
            simp only [BodyFinish,Bool.false_eq_true,↓reduceIte]
            exact ⟨rep1,fund.top (givenCounts hf hl4 hS4.wf plan).1 hA3 empty (top_empty_rep hpp) join1 hC1,rfl⟩),
            hcs3, ps3, u + 2, by omega, fromBody, hS13, hl4, rfl, fun _ => ⟨⟨C1, hC1, ?_⟩, hfin, hrd, ?_⟩,
            fun e he => (nomatch he)⟩
          · rw [e1]; exact hC1s
          · exact thunksOf_iff (thunksOf_mono hS13.1.ext hE) (fun t => by
              simp [mapEls_notMap hxm hbo])

/-- **`body_rules` in the ledger** (`body_rules_R` without a bound on the load): `bodyRep`, the reads
`bodyReads`, the places `bodyFin` finished and the elements `mapEls`; on `Err`, the list place or the
body at the unknown element, not finished; the world keeps its ledger, the objects interned being
objects of the runs at the place (`BodyCells`). -/
theorem body_rules_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hN : W.ctx.program.exprs.nodes.val = nodes) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    {π : Place} (h : WL nodes P A N U heapB w wid T (rs ++ [(π, u)]) W heap ps)
    {p : eval.outcome.Place}
    (hp : PlaceRep nodes heap p π) {rep : eval.query.table.Rep} {A0 : ARep}
    (hA : RepRep nodes heap rep A0) {reads : eval.query.table.IdSet} {S0 : Place → Prop}
    (hS : PlacesOf ps reads S0) {el : eval.query.world.Elems} {E0 : Thunk → Prop}
    (hE : ThunksOf nodes heap el.elems E0)
    (hu : u + 3 ≤ U.dr π)
    (hU : ∀ l b, π.expr.bodyOp? = some (l, b) →
      (⟨π.frame, l⟩ : Place) ∈ U.places ∧ (MayReadOwn w π (bodyPlace π l b) → bodyPlace π l b ∈ U.places))
    (hroom : 8 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.body_rules W heap p rep reads el ⦃ q => RuleBudget P A N reads (fun C => BodyWork C W heap p rep reads el q) ∧
      BodyPostL nodes P A N U heapB w wid T
      rs u W heap ps π A0 S0 E0 el q ⦄ := by
  obtain ⟨Φ, x⟩ := π
  obtain ⟨n, hn, hcase⟩ := bodyNode2_of_expr hp.2
  rcases hcase with ⟨hbo, hb⟩ | ⟨l, b, ul, ub, pb, mb, hbo, hb, hul, hub, hpb, hmb⟩
  · rw [body_rules_none (hN ▸ hn) hb, spec_ok]
    refine ⟨fun _ _ _ _ => ⟨n,hN ▸ hn,by rw [hb]⟩,hcs, ps, u, by omega, (fun _ mem => .inl mem), ReadStep.refl hw h.rep, h, rfl,
      fun _ => ⟨⟨A0, hA, ?_⟩, ?_, ?_, ?_⟩, fun e he => (nomatch he)⟩
    · simp only [bodyRep, hbo]; exact ARep.Same.refl _
    · simp [bodyFin, hbo]
    · exact placesOf_iff hS (fun σ => by simp [bodyReads, hbo])
    · exact thunksOf_iff hE (fun t => by
        simp [mapEls_none (R := recOf nodes W heap ps) (Φ := Φ) hbo])
  · rw [body_rules_some (hN ▸ hn) hb]
    obtain ⟨hUl, hUb⟩ := hU l b hbo
    refine spec_mono (body_core_L E h64 hf hwe hw hcs h hp hbo hul hub hpb hmb hA hS hE hu hUl hUb
      hroom) ?_
    rintro q ⟨work,post⟩
    exact ⟨fun plan B fund start => ⟨n,hN ▸ hn,by rw [hb]; exact work plan B fund start⟩,post⟩

end Lemma.Link.QueryWorld
