module
public import Proofs.Steps.GivenPathReadAtBase
public import Proofs.Steps.GrowWalk

/-! Package F2-C1: `instance_at` is sound. Whenever it ends, the instance it gives is the instance
that `InstanceAt` finds in the memo, with the places it read, and the place it needs is a place. It
is proven without an instance that the memo is known to have (`gv_instance_at_need` has one): where
the memo has an outcome that is no instance, the Rust panics, and a panic is no result. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- What the loop of `instance_at` keeps after a number of parts of the key. -/
structure AtSInv (nodes : List ir.program.Node) (c : Ctx) (es : List Entry) (k : Key)
    (heap : eval.heap.Heap) (segs : alloc.vec.Vec eval.heap.Seg)
    (st : eval.heap.Heap × Usize × Usize × alloc.vec.Vec eval.outcome.Place × Usize) : Prop where
  le : st.2.2.2.2.val ≤ segs.val.length
  ext : HeapExtends heap st.1
  len : st.1.cells.val.length ≤ heap.cells.val.length + 3 * st.2.2.2.2.val + 1
  wf : WfHeap nodes st.1
  small : CellsSmall heap → CellsSmall st.1
  grow : AtGrow nodes c (Memo.ofEntries es) k heap st.1
  ex : ∃ (pre rest : Key) (I : Instance) (rs0 : List Place),
    k = pre ++ rest ∧ pre.length = st.2.2.2.2.val ∧
    InstanceAt c (Memo.ofEntries es) pre I rs0 ∧
    InstanceRep nodes st.1 st.2.1.val I ∧ PathRep st.1 st.2.2.1.val pre ∧
    List.Forall₂ (PlaceRep nodes st.1) st.2.2.2.1.val rs0 ∧
    st.2.2.2.1.val.length ≤ st.2.2.2.2.val

/-- What `instance_at` ends with, whenever it ends. -/
def AtSPost (nodes : List ir.program.Node) (c : Ctx) (es : List Entry) (k : Key)
    (heap : eval.heap.Heap) (r : eval.given.InstanceAt × eval.heap.Heap) : Prop :=
  HeapExtends heap r.2 ∧ r.2.cells.val.length ≤ heap.cells.val.length + 3 * k.length + 1 ∧
    WfHeap nodes r.2 ∧
    match r.1 with
    | .Found j rs' => ∃ (I : Instance) (rs'' : List Place),
        InstanceRep nodes r.2 j.val I ∧
        List.Forall₂ (PlaceRep nodes r.2) rs'.val rs'' ∧
        InstanceAt c (Memo.ofEntries es) k I rs'' ∧ rs'.val.length ≤ k.length
    | .Need p => ∃ πp, PlaceRep nodes r.2 p πp

/-- `AtSPost` with the cells small and the growth relative to the objects of the walk. -/
def AtSPostS (nodes : List ir.program.Node) (c : Ctx) (es : List Entry) (k : Key)
    (heap : eval.heap.Heap) (r : eval.given.InstanceAt × eval.heap.Heap) : Prop :=
  AtSPost nodes c es k heap r ∧ (CellsSmall heap → CellsSmall r.2) ∧
    AtGrow nodes c (Memo.ofEntries es) k heap r.2

/-- What a step of the loop of `instance_at` gives. -/
def AtSStep (nodes : List ir.program.Node) (c : Ctx) (es : List Entry) (k : Key)
    (heap : eval.heap.Heap) (segs : alloc.vec.Vec eval.heap.Seg) (i : Usize) :
    ControlFlow (eval.heap.Heap × Usize × Usize × alloc.vec.Vec eval.outcome.Place × Usize)
      (eval.given.InstanceAt × eval.heap.Heap) → Prop
  | .done y => AtSPostS nodes c es k heap y
  | .cont st' => AtSInv nodes c es k heap segs st' ∧
      segs.val.length - st'.2.2.2.2.val < segs.val.length - i.val

/-- The body of the loop of `instance_at`, when it ends in a part of a key that is an application. -/
theorem gv_atS_application (hApp : GvApplication)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {k : Key}
    {segs : alloc.vec.Vec eval.heap.Seg}
    (hE : StepEnvCore ctx heap c L memo es) (hsegs : List.Forall₂ SegRep segs.val k)
    (hroom : heap.cells.val.length + 3 * k.length + 8 < Usize.max)
    (heap1 : eval.heap.Heap) (inst path : Usize) (reads : alloc.vec.Vec eval.outcome.Place)
    (i : Usize) (u : Usize)
    (hinv : AtSInv ctx.program.exprs.nodes.val c es k heap segs (heap1, inst, path, reads, i))
    (hs : segs.val[i.val]? = some (eval.heap.Seg.Application u))
    (r : ControlFlow (eval.heap.Heap × Usize × Usize × alloc.vec.Vec eval.outcome.Place × Usize)
      (eval.given.InstanceAt × eval.heap.Heap))
    (hr : eval.given.instance_at_loop0.body ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables ctx.request memo segs heap1 inst path
      reads i = ok r) :
    AtSStep ctx.program.exprs.nodes.val c es k heap segs i r := by
  have hE' := hE
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR, hT⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  have hI : GvInternAt ctx.program.exprs.nodes.val := gvInternAt_of hWP.1
  obtain ⟨hle, hext, hlen, hwf, hsm, hgr, pre, rest, I, rs0, hk, hpre, hat, hinst, hpath, hreads,
    hrl⟩ := hinv
  simp only at hle hext hlen hwf hsm hgr hpre hinst hpath hreads hrl
  have hseg := gv_seg_split hsegs hk hpre
  rcases hseg with ⟨hrest, hl⟩ | ⟨s, g, rest', hs', hsr, hrest, -⟩
  · have := (List.getElem?_eq_some_iff.mp hs).1
    omega
  rw [hs] at hs'
  obtain rfl := Option.some.inj hs'
  obtain ⟨n0, rfl⟩ : ∃ n0, g = Segment.application n0 := by
    cases g with
    | label _ => simp [SegRep] at hsr
    | position _ => simp [SegRep] at hsr
    | application n0 => exact ⟨n0, rfl⟩
  have hn0 : u.val = n0 := hsr.1
  subst hn0
  have hlt : i.val < segs.val.length := (List.getElem?_eq_some_iff.mp hs).1
  have hcmp : i < alloc.vec.Vec.len segs := by simp [alloc.vec.Vec.len]; scalar_tac
  unfold eval.given.instance_at_loop0.body at hr
  simp only [hcmp, ↓reduceIte] at hr
  rw [gv_index_ok hs] at hr
  simp only [bind_ok] at hr
  have hik : i.val + 1 ≤ k.length := by rw [hk, hrest]; simp [hpre]
  have hr1 : heap1.cells.val.length + 2 ≤ Usize.max := by omega
  obtain ⟨d, hd1, hd2⟩ := gv_spec_ok (gv_instance_definition hinst)
  rw [hd1] at hr
  simp only [bind_ok] at hr
  obtain ⟨o, ho1, ho⟩ := gv_spec_ok (hApp ctx heap c L memo es d u hE')
  rw [ho1] at hr
  simp only [bind_ok] at hr
  cases o with
  | none => simp at hr
  | some x1 =>
    obtain ⟨owner, e1'⟩ := x1
    obtain ⟨ol, x, hol, hex, hev⟩ := ho
    have hev' : c.evidence.application I.definition u.val = some (ol, x) := by
      rw [← hd2.1]; exact hev
    obtain ⟨frame, heap2, hmk, hext2, hlen2, hwf2, hfr, hsm2⟩ :=
      gv_make_frame_small hI hwf hr1 hinst hol
    obtain ⟨⟨frame', heap2'⟩, hmk', hr⟩ :=
      gv_bind_elim (x := eval.cells.make_frame heap1 inst owner) hr
    have hfe : (frame', heap2') = (frame, heap2) := by
      have := hmk'.symm.trans hmk
      simpa using this
    simp only [Prod.mk.injEq] at hfe
    obtain ⟨rfl, rfl⟩ := hfe
    simp only [uncurry] at hr
    have hkk : k = pre ++ Segment.application u.val :: rest' := by rw [hk, hrest]
    have hgr2 : AtGrow ctx.program.exprs.nodes.val c (Memo.ofEntries es) k heap heap2' := by
      refine hgr.trans fun hIOk S hS => ?_
      have hip := hIOk pre _ I rs0 hkk hat
      exact grow_at (make_frame_grow hwf hr1 hinst hol
        (hS _ (seg_mem_walkObjs c hkk (segObj_app hip hev')))) hmk'
    have hpl : PlaceRep ctx.program.exprs.nodes.val heap2'
        ({ frame := frame', expr := e1' } : eval.outcome.Place) ⟨I.frameOf ol, x⟩ :=
      ⟨by simpa [Instance.frameOf] using hfr, hex⟩
    have hext02 : HeapExtends heap heap2' := HeapSpec.heapExtends_trans hext hext2
    have hMemo2 := gv_memoRep_ext hext02 hMemo
    obtain ⟨o1, ho1e, ho1⟩ := gv_spec_ok (gv_get hwf2 hWP.1 hMemo2 hAns.1 hpl)
    rw [ho1e] at hr
    simp only [bind_ok] at hr
    cases o1 with
    | none =>
      simp only [ok.injEq] at hr
      subst hr
      exact ⟨⟨hext02, (by show heap2'.cells.val.length ≤ _; omega), hwf2, _, hpl⟩,
        fun hc => hsm2 (hsm hc), hgr2⟩
    | some o2 =>
      obtain ⟨o', hor, hmo⟩ := ho1
      cases o2 with
      | Violation a => simp at hr
      | Val v2 =>
        cases hor with
        | val hv =>
          rename_i w
          simp only at hr
          rcases gv_instance_of_value_cases hv with ⟨j, J, hw, hj1, hj⟩ | ⟨hj1, -⟩
          · subst hw
            rw [hj1] at hr
            simp only [bind_ok] at hr
            have hrr : reads.val.length < Usize.max := by
              have := segs.property; omega
            obtain ⟨reads1, hreads1e, hreads1⟩ := gv_push_ok reads _ hrr
            rw [hreads1e] at hr
            simp only [bind_ok] at hr
            have hr2 : heap2'.cells.val.length + 2 ≤ Usize.max := by omega
            obtain ⟨path1, heap3, hpp, hext3, hlen3, hwf3, hpr, hsm3⟩ :=
              gv_path_push_imp hI hwf2 hr2 (gv_pathRep_ext hext2 hpath)
                hsr
            have hgr3 : AtGrow ctx.program.exprs.nodes.val c (Memo.ofEntries es) k heap heap3 := by
              refine hgr2.trans fun hIOk S hS => ?_
              exact (spec_at (Apply.path_push_grow hwf2 hr2 (gv_pathRep_ext hext2 hpath) hsr
                (hS _ (key_mem_walkObjs c (show k = (pre ++ [Segment.application u.val]) ++ rest' by
                  rw [hkk]; simp)))) hpp).2.2
            rw [hpp] at hr
            simp only [bind_ok, uncurry] at hr
            have hjext3 := gv_instanceRep_ext hext3 hj
            obtain ⟨i3, hi3e, hi3⟩ := gv_spec_ok (gv_instance_path hjext3)
            rw [hi3e] at hr
            simp only [bind_ok] at hr
            obtain ⟨hmas, hr⟩ := gv_massert_elim hr
            have heq : i3 = path1 := UScalar.eq_of_val_eq (by simpa using hmas)
            have hJp : J.path = pre ++ [Segment.application u.val] := by
              rw [heq] at hi3
              exact Lists.pathFun hi3 _ hpr
            have hi4 : i.val + 1 ≤ Usize.max := by have := segs.property; omega
            obtain ⟨i4, hi4e, hi4'⟩ := gv_add1 i hi4
            rw [hi4e] at hr
            simp only [bind_ok, ok.injEq] at hr
            subst hr
            have hext03 : HeapExtends heap heap3 := HeapSpec.heapExtends_trans hext02 hext3
            have hat' : InstanceAt c (Memo.ofEntries es) (pre ++ [Segment.application u.val]) J
                (rs0 ++ [⟨I.frameOf ol, x⟩]) :=
              InstanceAt.app hat hev' hmo hJp rfl
            refine ⟨⟨by dsimp only; omega, hext03, by dsimp only; omega, hwf3,
              fun hc => hsm3 (hsm2 (hsm hc)), hgr3,
              pre ++ [Segment.application u.val], rest', J, rs0 ++ [⟨I.frameOf ol, x⟩],
              ?_, ?_, hat', hjext3, hpr, ?_, ?_⟩, by dsimp only; omega⟩
            · rw [hk, hrest]; simp
            · simp [hpre, hi4']
            · rw [hreads1]
              exact List.rel_append (gv_placesRep_ext (HeapSpec.heapExtends_trans hext2 hext3) hreads)
                (.cons (gv_placeRep_ext hext3 hpl) .nil)
            · simp [hreads1, hi4']; omega
          · rw [hj1] at hr
            simp at hr

end Lemma.Link
