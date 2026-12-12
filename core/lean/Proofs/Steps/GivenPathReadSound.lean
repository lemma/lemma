module
public import Proofs.Steps.GivenPathReadRow

/-! Package F2-C1: `instance_at` is sound: the loop, and the function. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

theorem gv_atS_body (hApp : GvApplication)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {k : Key}
    {segs : alloc.vec.Vec eval.heap.Seg}
    (hE : StepEnvCore ctx heap c L memo es) (hsegs : List.Forall₂ SegRep segs.val k)
    (hroom : heap.cells.val.length + 3 * k.length + 8 < Usize.max)
    (heap1 : eval.heap.Heap) (inst path : Usize) (reads : alloc.vec.Vec eval.outcome.Place)
    (i : Usize)
    (hinv : AtSInv ctx.program.exprs.nodes.val c es k heap segs (heap1, inst, path, reads, i))
    (r : ControlFlow (eval.heap.Heap × Usize × Usize × alloc.vec.Vec eval.outcome.Place × Usize)
      (eval.given.InstanceAt × eval.heap.Heap))
    (hr : eval.given.instance_at_loop0.body ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables ctx.request memo segs heap1 inst path
      reads i = ok r) :
    AtSStep ctx.program.exprs.nodes.val c es k heap segs i r := by
  have hinv' := hinv
  obtain ⟨hle, hext, hlen, hwf, hsm, hgr, pre, rest, I, rs0, hk, hpre, hat, hinst, hpath, hreads, hrl⟩ :=
    hinv'
  simp only at hle hext hlen hwf hsm hpre hinst hpath hreads hrl
  by_cases hlt : i.val < segs.val.length
  · have hseg := gv_seg_split hsegs hk hpre
    rcases hseg with ⟨hrest, hl⟩ | ⟨s, g, rest', hs, hsr, hrest, -⟩
    · omega
    · cases s with
      | Label ul => exact gv_atS_row hE hsegs hroom heap1 inst path reads i ul hinv hs r hr
      | Application u =>
        exact gv_atS_application hApp hE hsegs hroom heap1 inst path reads i u hinv hs r hr
      | Position _ =>
        have hcmp : i < alloc.vec.Vec.len segs := by simp [alloc.vec.Vec.len]; scalar_tac
        unfold eval.given.instance_at_loop0.body at hr
        simp only [hcmp, ↓reduceIte] at hr
        rw [gv_index_ok hs] at hr
        simp at hr
  · have hcmp : ¬ (i < alloc.vec.Vec.len segs) := by simp [alloc.vec.Vec.len]; scalar_tac
    unfold eval.given.instance_at_loop0.body at hr
    simp only [hcmp, ↓reduceIte, ok.injEq] at hr
    subst hr
    have hseg := gv_seg_split hsegs hk hpre
    rcases hseg with ⟨hrest, _⟩ | ⟨s, g, rest', hs, _⟩
    · subst hrest
      refine ⟨⟨hext, ?_, hwf, I, rs0, hinst, hreads, ?_, ?_⟩, hsm, hgr⟩
      · have : pre.length = k.length := by simp [hk]
        show heap1.cells.val.length ≤ _
        omega
      · simpa [hk] using hat
      · have := hsegs.length_eq
        omega
    · exfalso
      have := hsegs.length_eq
      have := (List.getElem?_eq_some_iff.mp hs).1
      omega

/-- The loop of `instance_at` is sound. -/
theorem gv_atS_loop (hApp : GvApplication)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {k : Key}
    {segs : alloc.vec.Vec eval.heap.Seg}
    (hE : StepEnvCore ctx heap c L memo es) (hsegs : List.Forall₂ SegRep segs.val k)
    (hroom : heap.cells.val.length + 3 * k.length + 8 < Usize.max)
    (heap1 : eval.heap.Heap) (inst path : Usize) (reads : alloc.vec.Vec eval.outcome.Place)
    (i : Usize)
    (hinv : AtSInv ctx.program.exprs.nodes.val c es k heap segs (heap1, inst, path, reads, i))
    (y : eval.given.InstanceAt × eval.heap.Heap)
    (hy : eval.given.instance_at_loop0 ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables ctx.request heap1 memo segs inst path
      reads i = ok y) :
    AtSPostS ctx.program.exprs.nodes.val c es k heap y := by
  unfold eval.given.instance_at_loop0 at hy
  refine gv_loop_partial
    (fun (st : eval.heap.Heap × Usize × Usize × alloc.vec.Vec eval.outcome.Place × Usize) =>
      segs.val.length - st.2.2.2.2.val)
    (fun st => AtSInv ctx.program.exprs.nodes.val c es k heap segs st)
    (fun y => AtSPostS ctx.program.exprs.nodes.val c es k heap y) _ ?_
    (heap1, inst, path, reads, i) hinv y hy
  rintro ⟨h1, inst1, path1, reads1, i1⟩ hinv1 r hr
  have := gv_atS_body hApp hE hsegs hroom h1 inst1 path1 reads1 i1 hinv1 r hr
  cases r with
  | done y => exact this
  | cont st => exact this

/-- `instance_at` of the path of a key, in the memo: whenever it ends, the instance is the instance at
the key, with the places read, and the place needed is a place. -/
theorem gv_instance_at_sound_small (hSegs : GvPathSegments) (hApp : GvApplication)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {q : Usize} {k : Key}
    (hE : StepEnvCore ctx heap c L memo es) (hq : PathRep heap q.val k)
    (hroom : heap.cells.val.length + 3 * k.length + 8 < Usize.max)
    (y : eval.given.InstanceAt × eval.heap.Heap)
    (hy : eval.given.instance_at ctx heap memo q = ok y) :
    AtSPostS ctx.program.exprs.nodes.val c es k heap y := by
  have hE' := hE
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR, hT⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  have hI : GvInternAt ctx.program.exprs.nodes.val := gvInternAt_of hWP.1
  unfold eval.given.instance_at at hy
  obtain ⟨segs, hsegs1, hy⟩ := gv_bind_elim hy
  obtain ⟨segs', hsegs2, hsegs⟩ := gv_spec_ok (hSegs _ heap q k hWH hq)
  rw [hsegs1] at hsegs2
  have hseq : segs = segs' := by simpa using hsegs2
  subst hseq
  have hr0 : heap.cells.val.length + 2 ≤ Usize.max := by omega
  have hp0 : PathRep heap (0#usize).val [] := .nil hWH.1
  obtain ⟨inst, heap1, hmk, hext1, hlen1, hwf1, hinst, hsm1⟩ :=
    gv_make_instance_small hI hWH hr0 hP.2.2.1 hp0
  rw [hmk] at hy
  simp only [bind_ok, uncurry] at hy
  have hinv : AtSInv ctx.program.exprs.nodes.val c es k heap segs
      (heap1, inst, 0#usize, alloc.vec.Vec.new eval.outcome.Place, 0#usize) := by
    refine ⟨by simp, hext1, by simpa using hlen1, hwf1, hsm1, fun _ S hS =>
      (spec_at (Apply.make_instance_grow hWH hr0 hP.2.2.1 hp0 (by exact .nil) (by simp)
        (hS _ (root_mem_walkObjs c k))) hmk).2.2, [], k, .mk c.prog.root [] [], [],
      by simp, by simp, InstanceAt.root rfl, hinst, gv_pathRep_ext hext1 hp0, .nil, by simp⟩
  exact gv_atS_loop hApp hE' hsegs hroom heap1 inst 0#usize
    (alloc.vec.Vec.new eval.outcome.Place) 0#usize hinv y hy

theorem gv_instance_at_sound (hSegs : GvPathSegments) (hApp : GvApplication)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {q : Usize} {k : Key}
    (hE : StepEnvCore ctx heap c L memo es) (hq : PathRep heap q.val k)
    (hroom : heap.cells.val.length + 3 * k.length + 8 < Usize.max)
    (y : eval.given.InstanceAt × eval.heap.Heap)
    (hy : eval.given.instance_at ctx heap memo q = ok y) :
    AtSPost ctx.program.exprs.nodes.val c es k heap y :=
  (gv_instance_at_sound_small hSegs hApp hE hq hroom y hy).1

end Lemma.Link
