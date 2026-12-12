module
public import Proofs.Steps.GrowLists

/-! sl-run-16: the cells of `map` (`StepRefinesGrow.map`), relative to the objects it interns: the
elements of the list (`element`), the frame of each element (`frame_extend`) and the pending thunk
of the body there (`thunk_pending`), and the list of those thunks (`value_list`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1 Lemma.Link.Lists Lemma.Link.Apply
open Lemma.Link.RoomLedger (SObj ObjRep)

/-- The frame of the element `k` is one of the frames of the elements. -/
theorem extFrames_mem {op : Expr} {Φ : Frame} {ts : List Thunk} {k : Nat} (hk : k < ts.length) :
    Φ.extend op ts[k] (k + 1) ∈ GrowObjs.extFrames op Φ ts := by
  unfold GrowObjs.extFrames
  have hk' : k < (ts.mapIdx fun j t => Φ.extend op t (j + 1)).length := by simpa using hk
  have := List.getElem_mem hk'
  simpa using this

/-- **`frame_extend` adds no cell besides the frame it makes.** -/
theorem frame_extend_growS {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (frame operator thunk j : Usize) (Φ : Frame) (op : Expr) (t : Ir.Thunk) (jl : Nat)
    (hwf : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hΦ : FrameRep nodes heap frame.val Φ) (hop : ExprRep nodes operator.val op)
    (ht : ThunkRep nodes heap thunk.val t) (hj : NatRep j jl) {S : List SObj}
    (hS : SObj.frame (Φ.extend op t jl) ∈ S) :
    eval.cells.frame_extend heap frame operator thunk j ⦃ r => Grew nodes heap r.2 1 ∧
      FrameRep nodes r.2 r.1.val (Φ.extend op t jl) ∧ Grow nodes S 0 heap r.2 ⦄ := by
  obtain ⟨I, bl, ol⟩ := Φ
  obtain ⟨i, o, hfi, hfo, hI, ho⟩ := frame_instance_owner hΦ
  unfold eval.cells.frame_extend
  rw [hfi, bind_ok, hfo, bind_ok]
  apply spec_mono (intern_grew_case heap (.Frame i o { thunk, position := j, operator } frame) hwf
    (fun _ => hprog) hroom
    (by
      intro x hx
      simp only [HeapSpec.draftParts, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact instance_lt hI
      · exact thunk_lt ht
      · exact frame_lt hΦ)
    trivial (expr_lt hop) trivial trivial)
  rintro r ⟨hg, ⟨c, hc, hv⟩, hcase⟩
  have hrep : FrameRep nodes r.2 r.1.val (Frame.extend ⟨I, bl, ol⟩ op t jl) :=
    (HeapSpec.frameRep_iff_view hc hv).mpr
      ⟨instanceMono hg.1 hI, ho, thunkMono hg.1 ht, hj, hop, frameMono hg.1 hΦ⟩
  exact ⟨hg, hrep, grow_of_one hg.2.1 hg.1 hcase (o := .frame _) hrep hS⟩

/-- The loop of `step_map`, with the objects it interns. -/
theorem step_map_loop_grow {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (frame operator body v n : Usize) (x : Value) (ts : List Ir.Thunk) (op be : Expr) (Φ : Frame)
    (hprog : WfExprs nodes)
    (hlen : heap0.cells.val.length + 4 * ts.length < Usize.max)
    (hnl : ts.length < nameLimit)
    (hΦ : FrameRep nodes heap0 frame.val Φ) (hop : ExprRep nodes operator.val op)
    (hbody : ExprRep nodes body.val be)
    (hx : ValueRep nodes heap0 v.val x) (hts : x.asList? = some ts)
    (hn : n.val = ts.length) {S : List SObj} (hSe : ∀ y ∈ GrowObjs.elems ts, y ∈ S)
    (hSf : ∀ Φ' ∈ GrowObjs.extFrames op Φ ts,
      SObj.frame Φ' ∈ S ∧ SObj.thunk (.pending be Φ') ∈ S)
    (heap : eval.heap.Heap) (thunks : alloc.vec.Vec Usize) (j : Usize)
    (hj : j.val ≤ ts.length) (hg : Grew nodes heap0 heap (4 * j.val))
    (hgr : Grow nodes S 0 heap0 heap)
    (hth : List.Forall₂ (ThunkRep nodes heap) (ids thunks)
      ((ts.mapIdx fun k t => Ir.Thunk.pending be (Φ.extend op t (k + 1))).take j.val)) :
    eval.steps_lists.step_map_loop heap frame operator body v n thunks j ⦃ r =>
      Grew nodes heap0 r.1 (4 * ts.length) ∧ Grow nodes S 0 heap0 r.1 ∧
      List.Forall₂ (ThunkRep nodes r.1) (ids r.2)
        (ts.mapIdx fun k t => Ir.Thunk.pending be (Φ.extend op t (k + 1))) ⦄ := by
  unfold eval.steps_lists.step_map_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) =>
      ts.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ ts.length ∧ Grew nodes heap0 q.1 (4 * q.2.2.val) ∧
      Grow nodes S 0 heap0 q.1 ∧
      List.Forall₂ (ThunkRep nodes q.1) (ids q.2.1)
        ((ts.mapIdx fun k t => Ir.Thunk.pending be (Φ.extend op t (k + 1))).take q.2.2.val))
  · rintro ⟨hp, c, k⟩ ⟨hk, hgp, hgrp, hc⟩
    simp only at hk hgp hgrp hc ⊢
    unfold eval.steps_lists.step_map_loop.body
    split_ifs with hlt
    · have hlt' : k.val < ts.length := by
        have : k.val < n.val := by scalar_tac
        omega
      have hxp : ValueRep nodes hp v.val x := repMono hgp.1 hx
      have hl1 : hp.cells.val.length + 2 < Usize.max := by have := hgp.2.2.1; omega
      step with element_grow hp v k x ts hgp.2.1 hl1 hxp hts hlt' hSe as ⟨t, h1, hg1, hT, hgr1⟩
      step as ⟨k', hk'⟩
      have hΦ' := frameMono (HeapSpec.heapExtends_trans hgp.1 hg1.1) hΦ
      have hl2 : h1.cells.val.length + 2 ≤ Usize.max := by
        have := hg1.2.2.1; have := hgp.2.2.1; omega
      obtain ⟨hmf, hmt⟩ := hSf _ (extFrames_mem (op := op) (Φ := Φ) hlt')
      have hfe := frame_extend_growS h1 frame operator t k' Φ op ts[k.val] (k.val + 1)
        hg1.2.1 hprog hl2 hΦ' hop hT ⟨hk', by show k.val + 1 < 4294967296; unfold nameLimit at hnl; omega⟩
        hmf
      step with hfe as ⟨f, h2, hg2, hfr, hgr2⟩
      have hl3 : h2.cells.val.length + 2 ≤ Usize.max := by
        have := hg2.2.2.1; have := hg1.2.2.1; have := hgp.2.2.1; omega
      have hpd := thunk_pending_grow h2 body f be (Φ.extend op ts[k.val] (k.val + 1)) hg2.2.1 hprog
        hl3 hbody hfr hmt
      step with hpd as ⟨i5, h3, hg3, hpt, hgr3⟩
      have hl4 : c.val.length < Usize.max := by
        have := hc.length_eq
        simp only [ids, List.length_map, List.length_take, List.length_mapIdx] at this
        have := c.property
        omega
      step as ⟨c', hc'⟩
      have hg4 : Grew nodes heap0 h3 (4 * k'.val) := by
        have := (hgp.trans (hg1.trans (hg2.trans hg3))).mono (k := 4 * k.val + (2 + (1 + 1)))
          (l := 4 * k'.val) (by omega)
        exact this
      refine ⟨by omega, hg4, grow_trans (grow_trans (grow_trans hgrp hgr1) hgr2) hgr3, ?_, by omega⟩
      have hmono := thunksMono (h' := h3)
        (HeapSpec.heapExtends_trans hg1.1 (HeapSpec.heapExtends_trans hg2.1 hg3.1)) hc
      have hs := forall₂_snoc hmono hpt
      have hids : ids c' = ids c ++ [i5.val] := by simp [ids, hc']
      have hkts : k.val < ts.length := hlt'
      have hL : (ts.mapIdx fun k t => Ir.Thunk.pending be (Φ.extend op t (k + 1)))[k.val]? =
          some (.pending be (Φ.extend op ts[k.val] (k.val + 1))) := by
        simp [List.getElem?_mapIdx, List.getElem?_eq_getElem hkts]
      rw [hids, hk', List.take_add_one, hL]
      simpa using hs
    · simp only [spec_ok]
      have : k.val = ts.length := by
        have : ¬ k.val < n.val := by scalar_tac
        omega
      refine ⟨by rw [← this]; exact hgp, hgrp, ?_⟩
      rw [this, List.take_of_length_le (by simp [List.length_mapIdx])] at hc
      exact hc
  · exact ⟨hj, hg, hgr, hth⟩

/-- **`StepRefinesGrow.map`**: `map` adds no cell besides the elements of the list, the frame of
each and the pending thunk of the body there, and the objects of its outcome. -/
theorem stepGrow_map : StepRefinesGrow.map := by
  rintro ctx heap c L memo es place ⟨Φ, e⟩ henv ⟨hΦ, hop⟩ hfam - - - s heap' hstep S hS
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts henv
  simp only at hΦ hop
  cases e <;> simp only [Fam.map] at hfam
  rename_i le be
  have hopE := hop
  cases hop
  rename_i a b hn hle hbe
  rw [step_eq_map hn] at hstep
  have hroom := listRoom_of_env henv
  have hlo := list_operand_spec heap memo es place.frame a Φ le hmemo hwf hprog hΦ hle hroom
  rcases hlo with ⟨v, hv, hnone, e', he⟩ | hlo
  · unfold eval.steps_lists.step_map at hstep
    rw [he] at hstep
    exact absurd hstep (by simp)
  refine spec_at (P := fun r => Grow ctx.program.exprs.nodes.val S 0 heap r.2) ?_ hstep
  unfold eval.steps_lists.step_map
  obtain ⟨⟨lr, heap1⟩, hr, hh1, hmatch⟩ := spec_imp_exists hlo
  have hh1' : heap1 = heap := hh1
  subst hh1'
  simp only [hr, Std.bind_ok]
  cases lr with
  | Need p => exact (spec_ok _).mpr (grow_refl _ _ _)
  | Pass p o =>
    step with one_read_spec p as ⟨v1, hv1⟩
    exact grow_refl _ _ _
  | Elements p v n =>
    cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
    | none => rw [hm] at hmatch; exact hmatch.elim
    | some om =>
      cases om with
      | violation ss hs => rw [hm] at hmatch; exact hmatch.elim
      | val x =>
        rw [hm] at hmatch
        obtain ⟨hpp, hvx, ts', hx', hn', hlts⟩ := hmatch
        have hlist : GrowObjs.listOf (Memo.ofEntries es) Φ le = ts' := by
          rw [listOf_of hm, asTs_of hx']
        have hSe : ∀ y ∈ GrowObjs.elems ts', y ∈ S := fun y hy => hS y (by
          show y ∈ GrowObjs.map _ _ ++ _
          simp only [GrowObjs.map, hlist]
          exact List.mem_append_left _ (List.mem_append_left _ hy))
        have hSf : ∀ Φ' ∈ GrowObjs.extFrames (.map le be) Φ ts',
            SObj.frame Φ' ∈ S ∧ SObj.thunk (.pending be Φ') ∈ S := by
          intro Φ' hΦ'
          have hin : ∀ y ∈ [SObj.frame Φ', SObj.thunk (.pending be Φ')], y ∈ S := by
            intro y hy
            apply hS y
            show y ∈ GrowObjs.map _ _ ++ _
            simp only [GrowObjs.map, hlist]
            exact List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨Φ', hΦ', hy⟩))
          exact ⟨hin _ List.mem_cons_self, hin _ (by simp)⟩
        have hlen1 : heap1.cells.val.length + 4 * ts'.length < Usize.max := by
          have := hroom.1
          have : 4 * ts'.length ≤ 2 ^ 32 := by omega
          omega
        step with step_map_loop_grow heap1 place.frame place.expr b v n x ts' (.map le be) be Φ
            hprog hlen1 (by unfold nameLimit; omega) hΦ hopE hbe hvx hx' hn' hSe hSf heap1
            (alloc.vec.Vec.new Usize) 0#usize (by simp) ((Grew.refl hwf).mono (by simp))
            (grow_refl _ _ _) (by simp [ids]) as ⟨heap2, thunks, hg2, hgr2, hth⟩
        step with one_read_spec p as ⟨v1, hv1⟩
        have hl2 : heap2.cells.val.length + 2 ≤ Usize.max := by
          have := hroom.1; have := hg2.2.2.1
          have : 4 * ts'.length ≤ 2 ^ 32 := by omega
          omega
        have hlt2 := hth.length_eq
        simp only [ids, List.length_map, List.length_mapIdx] at hlt2
        have hl30 : thunks.val.length ≤ 2 ^ 30 := by omega
        have hmemV : SObj.val (.list (ts'.mapIdx fun j t =>
            Ir.Thunk.pending be (Φ.extend (.map le be) t (j + 1)))) ∈ S := hS _ (by
          show _ ∈ GrowObjs.map _ _ ++ stepObjs c (Memo.ofEntries es) ⟨Φ, .map le be⟩
          rw [stepObjs_of_step (Step.map hm hx')]
          simp [outObjs])
        step with value_list_grow heap2 thunks _ hg2.2.1 hl2 hl30 hth hmemV as
          ⟨i, heap3, hg3, hvr, hgr3⟩
        exact grow_trans hgr2 hgr3

end Lemma.Link
