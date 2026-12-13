module
public import Proofs.Query.RustCloseRouteL
public import Proofs.Query.RustCloseGiven

/-! Route B, layer 6 (rd-run-20): **`World::supplies` and `Machine::visit_given` in the ledger**.
`supplies` interns the prefixes of the path of the instance with positions `0` made `1` and two
keys of the member; at a place `compute` finished these are held (`GivenHeld`, rd-run-24), so they
add no cell (`supplies_specL`). `visit_given` interns the path below the root of the node, covered
(`hUK`), and, at node `0`, the key of the member, held. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Closure Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {L : Limits} {wid : Bool} {G : List Key → Prop}

/-- **`path_push`** of a key of the universe or charged against the table, in the ledger: a step of
the world of the run that changes only the heap. -/
theorem path_push_specL (hwe : WfExprs nodes) {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorldL nodes Λ ctx w wid G W heap ps T) {p : Usize}
    {k : Key} (hp : PathRep heap p.val k) {s : eval.heap.Seg} {g : Segment} (hs : SegRep s g)
    (hU : SObj.key (k ++ [g]) ∈ Λ.U.obj ∨ SObj.key (k ++ [g]) ∈ Λ.U.robj T) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.path_push heap p s = ok (id, heap') ∧
      PathRep heap' id.val (k ++ [g]) ∧ MStepL nodes Λ ctx w wid G W heap ps T W heap' ps T := by
  have hsm := hM.small_le
  obtain ⟨id, heap', e, he, hw', hpr, hn⟩ := path_push_new hwe hM.wf (by omega) hp hs
  exact ⟨id, heap', e, hpr, mstepL_newObjsR hM he hw'
    (path_push_small hM.wf (by omega) hp e hM.small) hn (fun o ho => ho ▸ hU)⟩

/-- **`path_push`** of a key the heap holds, in the ledger: a step of the world of the run that adds
no cell. -/
theorem path_push_heldL (hwe : WfExprs nodes) {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorldL nodes Λ ctx w wid G W heap ps T) {p : Usize}
    {k : Key} (hp : PathRep heap p.val k) {s : eval.heap.Seg} {g : Segment} (hs : SegRep s g)
    (hH : ∃ i, PathRep heap i (k ++ [g])) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.path_push heap p s = ok (id, heap') ∧
      PathRep heap' id.val (k ++ [g]) ∧ MStepL nodes Λ ctx w wid G W heap ps T W heap' ps T := by
  have hsm := hM.small_le
  obtain ⟨id, heap', e, he, hw', hpr, hn⟩ := path_push_new hwe hM.wf (by omega) hp hs
  refine ⟨id, heap', e, hpr, mstepL_noCells hM he hw'
    (path_push_small hM.wf (by omega) hp e hM.small) (newObjs_held_len hn fun o ho => ?_)⟩
  subst ho
  exact hH

/-- **`World::supplies`** in the ledger at a frame whose keys of the member `l` the heap holds
(`GivenHeld`, rd-run-24): `World.Supplies` of the member `l` of the instance of the frame; the world
is kept, and the heap adds no cell. -/
theorem supplies_specL (hwe : WfExprs nodes) {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorldL nodes Λ ctx w wid G W heap ps T)
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann) (hkind : W.kind = .Widening ↔ wid = true)
    (ho : OpenOf w wid) {frame l : Usize} {Φ : Frame} (hf : FrameRep nodes heap frame.val Φ)
    (hl : l.val < nameLimit)
    (hH1 : ∃ i, PathRep heap i (Demand.zeroToOne Φ.instance.path ++ [.label l.val]))
    (hH2 : ∃ i, PathRep heap i (Φ.instance.path ++ [.label l.val])) :
    eval.query.world.World.supplies W heap frame l ⦃ r => r.2.1 = W ∧
      MStepL nodes Λ ctx w wid G W heap ps T W r.2.2 ps T ∧
      (r.1 = true ↔ w.Supplies Φ l.val) ⦄ := by
  have hw := hM.wf
  have hreq : RequestRep heap W.ctx.request w.ctx.req := by rw [hM.hctx]; exact hM.req
  have hsm0 := hM.small_le
  have hfin := req_finite hreq
  have hiff := supplies_iff ho hfin Φ l.val
  have hsr := Ctx.sitesRight w.ctx
  unfold eval.query.world.World.supplies
  step with gv_frame_instance hf as ⟨i, hi⟩
  step with gv_instance_path hi as ⟨path, hpath⟩
  have hPl : Φ.instance.path.length < heap.cells.val.length :=
    lt_of_le_of_lt (pathRep_length_le hw hpath) hpath.lt
  obtain ⟨i1, hi1⟩ := hH1
  obtain ⟨⟨one, heap1⟩, hz, hone, hS1⟩ := spec_imp_exists (zero_to_one_heldL hM path _ hpath
    (by omega) (keyHeld_prefix hi1 (List.prefix_append _ _)))
  dsimp only at hz hone hS1
  rw [hz, bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨k1, heap2, hpush, hk1, hS2⟩ := path_push_heldL hwe hS1.stateL hone (s := .Label l)
    (g := .label l.val) ⟨rfl, hl⟩ ⟨i1, heapExtends_path hS1.ext hi1⟩
  rw [hpush, bind_ok]
  have hg2 := hS1.trans hS2
  have hcs2 : CellsSmall heap → CellsSmall heap2 := fun _ => hg2.stateL.small
  have hst2 : HeapExtends heap1 heap2 ∧ WfHeap nodes heap2 := ⟨hS2.ext, hS2.stateL.wf⟩
  have hg1 : HeapExtends heap heap1 ∧ WfHeap nodes heap1 := ⟨hS1.ext, hS1.stateL.wf⟩
  refine spec_bind (Encode.key_of_member_agree W.ctx heap2 hst2.2 k1 _ hca hk1) ?_
  rintro ⟨b, heap3⟩ ⟨hh3, hb⟩
  dsimp only at hh3 hb
  subst heap3
  simp only [uncurry_apply_pair]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨by trivial, hg2, ?_⟩
    simp only [false_iff]
    intro hs
    exact absurd (hb.mpr (hiff.mp hs).1) (by simp)
  | true =>
    simp only [↓reduceIte]
    have hK : w.ctx.evidence.KeyOf w.ctx.prog (Demand.zeroToOne Φ.instance.path ++ [.label l.val]) :=
      hb.mp rfl
    cases hW : W.kind with
    | Accepting =>
      have hwid : wid = false := by
        cases wid
        · rfl
        · have := hkind.mpr rfl
          rw [hW] at this
          cases this
      subst hwid
      simp only [spec_ok, true_iff]
      exact ⟨by trivial, hg2, hiff.mpr ⟨hK, fun h => by cases h⟩⟩
    | Widening =>
      have hwid : wid = true := hkind.mp hW
      subst hwid
      dsimp only
      have hone2 := gv_pathRep_ext hst2.1 hone
      refine spec_bind (Encode.site_agree W.ctx heap2 hst2.2 one _ hca hone2) ?_
      intro o ⟨hon, hos⟩
      refine spec_bind (Pₘ := fun nf => (nf = true ↔ ∃ d D m,
          w.ctx.evidence.site (Demand.zeroToOne Φ.instance.path) = some d ∧
          w.ctx.prog.definitions[d]? = some D ∧ D.member l.val = some m ∧
          m.expr = .given l.val none)) ?_ ?_
      · cases o with
        | none =>
          simp only [spec_ok, Bool.false_eq_true, false_iff]
          rintro ⟨d, D, m, hs, -⟩
          exact hon rfl d ((hsr _ d).mp hs)
        | some d =>
          dsimp only
          have hsd : w.ctx.evidence.site (Demand.zeroToOne Φ.instance.path) = some d.val :=
            (hsr _ _).mpr (hos d rfl)
          step with given_member hca.prog hca.tables d l as ⟨o1, ho1⟩
          cases hD : w.ctx.prog.definitions[d.val]? with
          | none =>
            rw [hD] at ho1
            subst ho1
            simp only [spec_ok, Bool.false_eq_true, false_iff]
            rintro ⟨d', D, m, hs, hD', -⟩
            rw [hsd] at hs
            cases hs
            rw [hD] at hD'
            cases hD'
          | some D =>
            rw [hD] at ho1
            dsimp only at ho1
            cases hm : D.member l.val with
            | none =>
              rw [hm] at ho1
              subst ho1
              simp only [spec_ok, Bool.false_eq_true, false_iff]
              rintro ⟨d', D', m, hs, hD', hm', -⟩
              rw [hsd] at hs
              cases hs
              rw [hD] at hD'
              cases hD'
              rw [hm] at hm'
              cases hm'
            | some md =>
              rw [hm] at ho1
              obtain ⟨m, rfl, hmr⟩ := ho1
              dsimp only
              refine spec_mono (given_without_fallback_spec W.ctx m.expr l hmr.2.2.2) ?_
              intro nf hnf
              rw [hnf]
              constructor
              · intro h
                exact ⟨d.val, D, md, hsd, hD, hm, h⟩
              · rintro ⟨d', D', m', hs, hD', hm', h⟩
                rw [hsd] at hs
                cases hs
                rw [hD] at hD'
                cases hD'
                rw [hm] at hm'
                cases hm'
                exact h
      · intro nf hnf
        have hpath2 := gv_pathRep_ext hst2.1 (gv_pathRep_ext hg1.1 hpath)
        obtain ⟨i2, hi2⟩ := hH2
        obtain ⟨key, heap4, hpush4, hkey4, hS4⟩ := path_push_heldL hwe hg2.stateL hpath2 (s := .Label l)
          (g := .label l.val) ⟨rfl, hl⟩ ⟨i2, heapExtends_path hg2.ext hi2⟩
        rw [hpush4, bind_ok]
        simp only [uncurry_apply_pair]
        have hg4 := hg2.trans hS4
        have hst4 : HeapExtends heap2 heap4 ∧ WfHeap nodes heap4 := ⟨hS4.ext, hS4.stateL.wf⟩
        cases nf with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
          refine ⟨by trivial, hg4, ?_⟩
          simp only [false_iff]
          intro hs
          exact absurd (hnf.mpr ((hiff.mp hs).2 rfl).1) (by simp)
        | true =>
          simp only [↓reduceIte]
          refine spec_bind (has_zero_spec heap4 hst4.2 path _ (gv_pathRep_ext hst4.1 hpath2)) ?_
          intro b1 hb1
          subst hb1
          by_cases hzz : Segment.position 0 ∈ Φ.instance.path
          · simp only [hzz, decide_true, ↓reduceIte, spec_ok, true_iff]
            exact ⟨by trivial, hg4, hiff.mpr ⟨hK, fun _ => ⟨hnf.mp rfl, Or.inl hzz⟩⟩⟩
          · simp only [hzz, decide_false, Bool.false_eq_true, ↓reduceIte]
            step with given_request_lookup hst4.2
              (gv_requestRep_ext (heapExtends_trans (heapExtends_trans hg1.1 hst2.1) hst4.1) hreq)
              hkey4 as ⟨o3, ho3⟩
            rcases ho3 with ⟨rfl, hnone⟩ | ⟨v, y, rfl, -, hsome⟩
            · exact ⟨hg4, iff_of_true rfl
                (hiff.mpr ⟨hK, fun _ => ⟨hnf.mp rfl, Or.inr hnone⟩⟩)⟩
            · refine ⟨hg4, iff_of_false (by simp) fun hs => ?_⟩
              rcases ((hiff.mp hs).2 rfl).2 with h | h
              · exact hzz h
              · rw [hsome] at h
                cases h


/-- **`Machine::visit_given`** of the place `π` of the id `c`, met in the node `node`: the world kept,
the heap larger, and the closure with the `given` of `π` when it is one that no argument binds
(`givenAt`). The panic `has_zero(rel)` is excluded by `hz`. The key below the root of the node
(`rel`) is covered (`hUK`) at a node with a root; at a node with the empty root it is the path of the
instance of the place, which the heap holds (rd-run-25); the keys of the member are held (`hHs`,
rd-run-24). -/
theorem visit_given_specL (hwe : WfExprs nodes) (hN : ctx.program.exprs.nodes.val = nodes)
    (hca : Encode.CtxAgree ctx w.ctx.prog w.ctx.ann) (ho : OpenOf w wid)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (hkind : W.kind = .Widening ↔ wid = true)
    (hW : MWorldL nodes Λ ctx w wid G W heap ps T) {M : eval.query.machine.Machine} {a : AClosed}
    (h : MachRep ctx.request.values.val heap ps M a) {node c : Usize} {p : eval.outcome.Place}
    {π : Place} (hn : node.val < a.nodes) (hc : ps[c.val]? = some π)
    (hp : PlaceRep nodes heap p π) (hpre : a.base node.val <+: π.frame.instance.path)
    (hz : ∀ l fb, π.expr = .given l fb → π.frame.instance.argument l = none →
      Segment.position 0 ∉ π.frame.instance.path.drop (a.base node.val).length)
    (hUK : ∀ l fb, π.expr = .given l fb → π.frame.instance.argument l = none →
      0 < (a.base node.val).length →
      KeysCover Λ.U T (π.frame.instance.path.drop (a.base node.val).length))
    (hHs : GivenHeld heap π)
    (hroomG : M.out.givens.val.length < Usize.max) :
    eval.query.machine.Machine.visit_given M W heap node c p ⦃ r => r.2.1 = W ∧
      MStepL nodes Λ ctx w wid G W heap ps T W r.2.2 ps T ∧
      MachRep ctx.request.values.val r.2.2 ps r.1 { a with givens := a.givens ++ givenAt w a node.val π } ∧
      r.1 = { M with out := { M.out with givens := r.1.out.givens } } ∧
      GivenWork M W heap node p r.1 r.2.2 ∧ r.1.out.givens.val.length ≤ M.out.givens.val.length + 1 ⦄ := by
  have hrefl : MStepL nodes Λ ctx w wid G W heap ps T W heap ps T := MStepL.refl hW
  have hkeep : MachRep ctx.request.values.val heap ps M { a with givens := a.givens ++ [] } := by
    simpa using h
  have hdone : givenAt w a node.val π = [] → (ok (M, W, heap) : Result _) ⦃ r => r.2.1 = W ∧
      MStepL nodes Λ ctx w wid G W heap ps T W r.2.2 ps T ∧
      MachRep ctx.request.values.val r.2.2 ps r.1 { a with givens := a.givens ++ givenAt w a node.val π } ∧
      r.1 = { M with out := { M.out with givens := r.1.out.givens } } ∧
      GivenWork M W heap node p r.1 r.2.2 ∧ r.1.out.givens.val.length ≤ M.out.givens.val.length + 1 ⦄ := by
    intro hg
    rw [spec_ok, hg]
    exact ⟨rfl, hrefl, hkeep, rfl, ⟨.refl,.inl ⟨rfl,rfl⟩⟩,
      show M.out.givens.val.length ≤ _ by omega⟩
  unfold eval.query.machine.Machine.visit_given
  have hnodes : W.ctx.program.exprs.nodes.val = nodes := by rw [hW.hctx]; exact hN
  by_cases hgv : ∃ l fb, π.expr = .given l fb
  · obtain ⟨l, fb, hge⟩ := hgv
    have hpe := hp.2
    rw [hge] at hpe
    obtain ⟨u, fb', hnd, hu, hfb⟩ := exprRep_given hpe
    rw [← hnodes] at hnd
    rw [Lists.vec_index_ok _ _ _ hnd, bind_ok]
    simp only
    step with gv_frame_instance hp.1 as ⟨inst, hinst⟩
    step with gv_instance_argument hinst u as ⟨o, ho'⟩
    cases o with
    | some t =>
      obtain ⟨T', hT', -⟩ := ho'
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      refine hdone ?_
      simp only [givenAt, hge]
      rw [hu.1] at hT'
      simp [hT']
    | none =>
      have hb : π.frame.instance.argument l = none := by rw [← hu.1]; exact ho'
      simp only [Option.isNone_none, ↓reduceIte]
      have hlt : node.val < M.out.contexts.val.length := by rw [h.out.nodes]; exact hn
      obtain ⟨x, hx⟩ : ∃ x, M.out.contexts.val[node.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨hxb, hxl, -⟩ := h.out.ctx _ x hx
      step with placeCopy hW.wf hp (closeCells hW) as ⟨segs, copy, hsegs⟩
      rw [Lists.vec_index_usize_ok _ _ _ hx, bind_ok]
      set K := π.frame.instance.path.drop (a.base node.val).length with hK
      have hbl : (a.base node.val).length ≤ π.frame.instance.path.length := hpre.length_le
      have hsl : x.base_len.val ≤ segs.val.length := by
        rw [hsegs.length_eq, hxl]; exact hbl
      have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice eval.heap.Seg)
          segs { start := x.base_len } = ok (Slice.drop segs.slice x.base_len) := by
        simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
        split
        · rfl
        · rename_i hb'
          exact (hb' (by simp only [Slice.length]; exact hsl)).elim
      rw [hix, bind_ok]
      have hsK : List.Forall₂ SegRep (Slice.drop segs.slice x.base_len).val K := by
        simp only [Slice.getElem!_val_drop, hK, hxl]
        exact List.forall₂_drop _ hsegs
      have hpl : π.frame.instance.path.length ≤ heap.cells.val.length := placeRep_path_le hW.wf hp
      have hKl : (Slice.drop segs.slice x.base_len).val.length ≤ heap.cells.val.length := by
        rw [hsK.length_eq, hK, List.length_drop]; omega
      have hsm0 := hW.small_le
      have hpo : eval.query.canon.path_of heap (Slice.drop segs.slice x.base_len) ⦃ r =>
          PathRep r.2 r.1.val K ∧ MStepL nodes Λ ctx w wid G W heap ps T W r.2 ps T ⦄ := by
        by_cases hb0 : (a.base node.val).length = 0
        · -- node `0`: `rel` is the path of the instance of the place, which the heap holds
          have hK0 : K = π.frame.instance.path := by rw [hK, hb0]; rfl
          refine path_of_heldL hW _ K hsK (by omega) ?_
          rw [hK0]
          obtain ⟨ip, -, hip⟩ := spec_imp_exists (gv_instance_path hinst)
          exact ⟨_, hip⟩
        · exact path_of_specL hW _ K hsK (by omega) (hUK l fb hge hb (Nat.pos_of_ne_zero hb0))
      step with (with_call hpo) as ⟨rel, heap1, pathCall, hrel, hst1⟩
      have hg1 : HeapExtends heap heap1 ∧ WfHeap nodes heap1 := ⟨hst1.ext, hst1.stateL.wf⟩
      have hsm1 := hst1.stateL.small_le
      step with (with_call (has_zero_spec heap1 hg1.2 rel K hrel)) as ⟨b1,hasCall, hb1⟩
      have hb1f : b1 = false := by
        rw [hb1]; simpa using hz l fb hge hb
      subst hb1f
      simp only [massert, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, bind_ok]
      have hctx := hW.hctx
      have hul : u.val < nameLimit := by rw [hu.1]; exact hu.2
      have hreq1 : RequestRep heap1 W.ctx.request w.ctx.req := by
        rw [hctx]; exact Lemma.Machine.requestRep_mono hg1.1 hW.wf.2.1 hW.req hW.wfReq
      -- the key and the value supplied (node 0 only), as one result
      have hsup : (if node = 0#usize then (do
            let (key, heap3) ← eval.cells.path_push heap1 rel (eval.heap.Seg.Label u)
            let supplied1 ← W.ctx.request.lookup key
            ok (heap3, supplied1)) else ok (heap1, none)) ⦃ r =>
          MStepL nodes Λ ctx w wid G W heap1 ps T W r.1 ps T ∧
          (if node = 0#usize then ∃ k, Machine.GlobalBytes.PathWrite heap1 rel (.Label u) k r.1
           else r.1 = heap1) ∧
          SuppliedRep ctx.request.values.val r.1 r.2
            (if node.val = 0 then w.ctx.req (π.frame.keyOf l) else none) ⦄ := by
        split
        · rename_i hn0
          have hb0 : a.base node.val = [] := by
            rw [hn0]; exact (node0 h hW.wf).2.1
          have hK0 : K = π.frame.instance.path := by rw [hK, hb0]; rfl
          have hkeyH : ∃ i, PathRep heap1 i (K ++ [Segment.label u.val]) := by
            obtain ⟨i, hi⟩ := (hHs l fb hge hb).2
            rw [hK0, hu.1]; exact ⟨i, heapExtends_path hst1.ext hi⟩
          obtain ⟨key, heap2, hpush, hkey, hS2⟩ := path_push_heldL hwe hst1.stateL hrel
            (s := .Label u) (g := .label u.val) ⟨rfl, hul⟩ hkeyH
          have hst2 : HeapExtends heap1 heap2 ∧ WfHeap nodes heap2 := ⟨hS2.ext, hS2.stateL.wf⟩
          rw [hpush, bind_ok]
          have hreq2 : RequestRep heap2 W.ctx.request w.ctx.req :=
            Lemma.Machine.requestRep_mono hst2.1 hg1.2.2.1 hreq1
              (by rw [hctx]; exact Lemma.Machine.wfRequest_mono hg1.1 hW.wfReq)
          show (do let supplied1 ← W.ctx.request.lookup key; ok (heap2, supplied1)) ⦃ _ ⦄
          refine spec_bind (given_request_lookup hst2.2 hreq2 hkey) ?_
          intro r hr
          rw [spec_ok]
          have hk : K ++ [Segment.label u.val] = π.frame.keyOf l := by
            rw [hK0, hu.1]; rfl
          rw [hk] at hr
          simp only [show node.val = 0 by rw [hn0]; rfl, ↓reduceIte]
          refine ⟨hS2,⟨key,Machine.GlobalBytes.pathStore hpush (closeCells hS2.stateL)⟩, ?_⟩
          rcases hr with ⟨rfl, h0⟩ | ⟨v, x', rfl, hv, hx'⟩
          · rw [h0]; trivial
          · rw [hx', ← hctx]; exact hv
        · rename_i hn0
          have : node.val ≠ 0 := fun h0 => hn0 (usize_ext h0)
          rw [spec_ok]
          simp only [this, ↓reduceIte]
          exact ⟨MStepL.refl hst1.stateL,by simp, trivial⟩
      refine spec_bind hsup ?_
      rintro ⟨heap2, sup⟩ ⟨hS2, rootPush, hsr⟩
      dsimp only at hS2 rootPush hsr ⊢
      have hS12 := hst1.trans hS2
      have hg2 : HeapExtends heap1 heap2 ∧ WfHeap nodes heap2 := ⟨hS2.ext, hS2.stateL.wf⟩
      have he2 : HeapExtends heap heap2 := heapExtends_trans hg1.1 hg2.1
      have hreq2 : RequestRep heap2 W.ctx.request w.ctx.req := by
        rw [hctx]; exact Lemma.Machine.requestRep_mono he2 hW.wf.2.1 hW.req hW.wfReq
      obtain ⟨⟨i1, hi1⟩, ⟨i2, hi2⟩⟩ := hHs l fb hge hb
      rw [← hu.1] at hi1 hi2
      step with with_call (supplies_specL hwe hS12.stateL (by rw [hctx]; exact hca) hkind ho
        (heapExtends_frame he2 hp.1) hul ⟨i1, heapExtends_path he2 hi1⟩
        ⟨i2, heapExtends_path he2 hi2⟩) as
        ⟨opn, W3, heap3, supply, hW3, hS3, hopn⟩
      subst W3
      rw [hu.1] at hopn
      have hg3 : HeapExtends heap2 heap3 ∧ WfHeap nodes heap3 := ⟨hS3.ext, hS3.stateL.wf⟩
      have he3 : HeapExtends heap heap3 := heapExtends_trans he2 hg3.1
      step with gv_instance_definition (heapExtends_instance he3 hinst) as ⟨dd, hdd⟩
      obtain ⟨gv, hgv, hgvv⟩ := QuerySearch.vpush_ok M.out.givens
        ({ node, place := c, «instance» := rel, definition := dd, label := u,
           fallback := fb'.isSome, supplied := sup, «open» := opn } :
          eval.query.machine.GivenAt) hroomG
      rw [hgv, bind_ok, spec_ok]
      have hgr : GivenRep ctx.request.values.val heap3 ps
          { node, place := c, «instance» := rel, definition := dd, label := u,
            fallback := fb'.isSome, supplied := sup, «open» := opn }
          ⟨node.val, π, K, π.frame.instance.definition, l, fb.isSome,
            if node.val = 0 then w.ctx.req (π.frame.keyOf l) else none,
            decide (w.Supplies π.frame l)⟩ := by
        refine ⟨rfl, hc, pathRep_mono (heapExtends_trans hg2.1 hg3.1) hrel, hdd.1, hu.1, ?_,
          suppliedRep_mono hg3.1 hsr, ?_⟩
        · exact hfb
        · by_cases hs : w.Supplies π.frame l
          · simp only [hs, decide_true]; exact hopn.mpr hs
          · simp only [hs, decide_false]
            cases opn
            · rfl
            · exact (hs (hopn.mp rfl)).elim
      have hga : givenAt w a node.val π = [⟨node.val, π, K, π.frame.instance.definition, l,
          fb.isSome, if node.val = 0 then w.ctx.req (π.frame.keyOf l) else none,
          decide (w.Supplies π.frame l)⟩] := by
        unfold givenAt
        rw [hge]
        simp only [hb, ↓reduceIte, hK]
      obtain ⟨parts,_,space,_⟩ := spec_imp_exists (segmentSpace hg1.2 hrel (closeCells hst1.stateL))
      have work := supplySpace (w := w) hwe (by rw [hctx]; exact hca) hS12.stateL.wf
        (heapExtends_frame he2 hp.1) hul (by have := hS12.stateL.small_le; omega) supply (closeCells hS3.stateL)
      refine ⟨rfl, hS12.trans hS3, ?_, rfl,
        ⟨.given hgv,.inr ⟨x,segs,heap1,rel,parts,u,fb',heap2,opn,hx,copy,Machine.GlobalBytes.pathBuilt pathCall (closeCells hst1.stateL),space,hasCall,by assumption,rootPush,work⟩⟩, by rw [hgvv]; simp⟩
      rw [hga]
      exact machRep_given (machRep_mono he3 h) hgr hgvv
  · have hng : ∀ u fb', nodes[p.expr.val]? ≠ some (.Given u fb') := fun u fb' hx =>
      hgv (exprRep_of_given hp.2 hx)
    have hlt : p.expr.val < nodes.length := exprRep_lt hp.2
    have hx : W.ctx.program.exprs.nodes.val[p.expr.val]? = some nodes[p.expr.val] := by
      rw [hnodes]; exact List.getElem?_eq_getElem hlt
    rw [Lists.vec_index_ok _ _ _ hx, bind_ok]
    have hga : givenAt w a node.val π = [] := by
      unfold givenAt
      split
      · rename_i l fb he; exact (hgv ⟨l, fb, he⟩).elim
      · rfl
    have hng' := hng
    generalize hnx : nodes[p.expr.val] = nd at hng'
    cases nd with
    | Given u fb' => exact (hng' u fb' (by rw [← hnx]; exact List.getElem?_eq_getElem hlt)).elim
    | _ => exact hdone hga

end Lemma.Link.QueryClose
