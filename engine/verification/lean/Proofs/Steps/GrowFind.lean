module
public import Proofs.Steps.GrowQuant
public import Proofs.Steps.ListsCFindRule

/-! The cells of `find` (`StepRefinesGrow.find`), relative to the objects it interns:
the elements of the list (`element`), the frame of each element that the condition is read in
(`frame_extend`, `find_reads`), and the raise of `match` when no element matches. The proof follows
the run of the Rust forward from its result: every call it makes either fails, which the result
rules out, or interns objects of the list. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1 Lemma.Link.Lists Lemma.Link.Apply
open Lemma.Link.RoomLedger (SObj ObjRep)

/-- A loop that ends: its body ends there, or goes on to a state whose loop ends the same. -/
theorem loop_ok_inv {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {z : β}
    (h : loop body x = ok z) :
    body x = ok (.done z) ∨ ∃ y, body x = ok (.cont y) ∧ loop body y = ok z := by
  have h' := h
  unfold loop at h'
  obtain ⟨cf, hc, hk⟩ := f1_bind_ok_inv h'
  cases cf with
  | done y =>
    left
    have : y = z := s1_ok_inj hk
    rw [hc, this]
  | cont y => exact Or.inr ⟨y, hc, hk⟩

/-- The successor of an index below `2 ^ 31`. -/
theorem usize_succ_val {k i : Usize} (hk : k.val < 2 ^ 31) (h : k + 1#usize = ok i) :
    i.val = k.val + 1 := by
  obtain ⟨i', h', h2⟩ := spec_imp_exists (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
  rw [h'] at h
  have := s1_ok_inj h
  subst this
  simpa using h2

/-- The loop of `find_reads`, from the element `k`: it adds no cell besides the elements and their
frames. -/
theorem find_reads_loop_grow {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (place : eval.outcome.Place) (v n cond : Usize) (x : Value) (ts : List Ir.Thunk) (Φ : Frame)
    (op : Expr) (hprog : WfExprs nodes) (hroom : heap0.cells.val.length + 3 * ts.length + 8 ≤ Usize.max)
    (hΦ : FrameRep nodes heap0 place.frame.val Φ) (hop : ExprRep nodes place.expr.val op)
    (hx : ValueRep nodes heap0 v.val x) (hts : x.asList? = some ts) (hn : n.val ≤ ts.length)
    (h30 : ts.length ≤ 2 ^ 30) {S : List SObj} (hSe : ∀ y ∈ GrowObjs.elems ts, y ∈ S)
    (hSf : ∀ Φ' ∈ GrowObjs.extFrames op Φ ts, SObj.frame Φ' ∈ S)
    (heap : eval.heap.Heap) (reads : alloc.vec.Vec eval.outcome.Place) (k : Usize)
    (hk : k.val ≤ n.val) (hg : Grew nodes heap0 heap (3 * k.val))
    (hgr : Grow nodes S 0 heap0 heap) (hrl : reads.val.length ≤ k.val + 1) :
    eval.steps_lists.find_reads_loop heap place v n cond reads k ⦃ r =>
      Grew nodes heap0 r.2 (3 * n.val) ∧ Grow nodes S 0 heap0 r.2 ⦄ := by
  unfold eval.steps_lists.find_reads_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize) =>
      n.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ n.val ∧ Grew nodes heap0 q.1 (3 * q.2.2.val) ∧
      Grow nodes S 0 heap0 q.1 ∧ q.2.1.val.length ≤ q.2.2.val + 1)
  · rintro ⟨hp, rs, j⟩ ⟨hj, hgp, hgrp, hrs⟩
    simp only at hj hgp hgrp hrs ⊢
    unfold eval.steps_lists.find_reads_loop.body
    split_ifs with hlt
    · have hjn : j.val < n.val := by scalar_tac
      have hlt' : j.val < ts.length := by omega
      have hxp : ValueRep nodes hp v.val x := repMono hgp.1 hx
      have hl1 : hp.cells.val.length + 2 < Usize.max := by
        have := hgp.2.2.1; omega
      step with element_grow hp v j x ts hgp.2.1 hl1 hxp hts hlt' hSe as ⟨t, h1, hg1, hT, hgr1⟩
      step as ⟨j', hj'⟩
      have hΦ' := frameMono (HeapSpec.heapExtends_trans hgp.1 hg1.1) hΦ
      have hl2 : h1.cells.val.length + 2 ≤ Usize.max := by
        have := hg1.2.2.1; have := hgp.2.2.1; omega
      step with frame_extend_growS h1 place.frame place.expr t j' Φ op ts[j.val] (j.val + 1)
        hg1.2.1 hprog hl2 hΦ' hop hT ⟨hj', by unfold nameLimit; omega⟩
        (hSf _ (extFrames_mem hlt')) as ⟨f, h2, hg2, hfr, hgr2⟩
      have hl4 : rs.val.length < Usize.max := by omega
      step as ⟨rs', hrs'⟩
      refine ⟨by omega, ?_, grow_trans (grow_trans hgrp hgr1) hgr2, ?_, by omega⟩
      · exact (hgp.trans (hg1.trans hg2)).mono (by omega)
      · rw [hrs']; simp; omega
    · simp only [spec_ok]
      have : j.val = n.val := by
        have : ¬ j.val < n.val := by scalar_tac
        omega
      exact ⟨by rw [← this]; exact hgp, hgrp⟩
  · exact ⟨hk, hg, hgr, hrl⟩

/-- **`find_reads` adds no cell besides the elements of the list and their frames.** -/
theorem find_reads_grow {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (place p : eval.outcome.Place) (v n cond : Usize) (x : Value) (ts : List Ir.Thunk)
    (Φ : Frame) (op : Expr) (hwf : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hroom : heap.cells.val.length + 3 * ts.length + 8 ≤ Usize.max)
    (hΦ : FrameRep nodes heap place.frame.val Φ) (hop : ExprRep nodes place.expr.val op)
    (hx : ValueRep nodes heap v.val x) (hts : x.asList? = some ts) (hn : n.val ≤ ts.length)
    (h30 : ts.length ≤ 2 ^ 30) {S : List SObj} (hSe : ∀ y ∈ GrowObjs.elems ts, y ∈ S)
    (hSf : ∀ Φ' ∈ GrowObjs.extFrames op Φ ts, SObj.frame Φ' ∈ S) :
    eval.steps_lists.find_reads heap place p v n cond ⦃ r =>
      Grew nodes heap r.2 (3 * n.val) ∧ Grow nodes S 0 heap r.2 ⦄ := by
  unfold eval.steps_lists.find_reads
  step with lc_one_read_spec p as ⟨rv, hrv⟩
  exact find_reads_loop_grow heap place v n cond x ts Φ op hprog hroom hΦ hop hx hts hn h30 hSe
    hSf heap rv 0#usize (by simp) ((Grew.refl hwf).mono (by simp)) (grow_refl _ _ _)
    (by rw [hrv]; simp)

/-- The stop of the loop of `find` is at an element of the list. -/
def FindStopIn (n : Nat) : eval.steps_lists.FindStop → Prop
  | .Found j => j.val < n
  | .NoValue j _ => j.val < n
  | .Nothing => True

/-- The stop that the loop of `find` takes at the element `k` is at that element. -/
theorem find_stop_in {heap : eval.heap.Heap} {k : Usize} {n : Nat} (hk : k.val < n)
    {o1 : eval.outcome.Outcome} {b : Bool} {stop1 : eval.steps_lists.FindStop}
    (h : (if b then ok (eval.steps_lists.FindStop.Found k) else do
      let b1 ← eval.outcomes.is_bool heap false o1
      if b1 then ok eval.steps_lists.FindStop.Nothing
      else
        match o1 with
        | eval.outcome.Outcome.Val _ => fail Error.panic
        | eval.outcome.Outcome.Violation _ => ok (eval.steps_lists.FindStop.NoValue k o1)) =
      ok stop1) : FindStopIn n stop1 := by
  by_cases hb : b = true
  · rw [ite_eq_left hb] at h
    rw [← s1_ok_inj h]
    exact hk
  · rw [ite_eq_right hb] at h
    obtain ⟨b1, -, hk1⟩ := f1_bind_ok_inv h
    by_cases hb1 : b1 = true
    · rw [ite_eq_left hb1] at hk1
      rw [← s1_ok_inj hk1]
      trivial
    · rw [ite_eq_right hb1] at hk1
      cases o1 with
      | Val _ => simp at hk1
      | Violation _ =>
        rw [← s1_ok_inj hk1]
        exact hk

/-- **A step of the loop of `find` that ends adds no cell besides the elements of the list, their
frames, and the raise of `match` when its outcome is that raise.** -/
theorem find_body_done {ctx : eval.context.Ctx} {heap0 : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap0 c L memo es)
    (i i1 cond v n : Usize) (p : eval.outcome.Place) (Φ : Frame) (op : Expr) (x : Value)
    (ts : List Ir.Thunk)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap0 i.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val i1.val op)
    (hx : ValueRep ctx.program.exprs.nodes.val heap0 v.val x) (hts : x.asList? = some ts)
    (hn : n.val = ts.length) (h30 : ts.length ≤ 2 ^ 30) {S : List SObj}
    (hSe : ∀ y ∈ GrowObjs.elems ts, y ∈ S)
    (hSf : ∀ Φ' ∈ GrowObjs.extFrames op Φ ts, SObj.frame Φ' ∈ S)
    (r : eval.outcome.Stepped × eval.heap.Heap)
    (hR : ∀ rds od, r.1 = .Done rds od →
      OutcomeRep ctx.program.exprs.nodes.val r.2 od (c.raise Φ (.match_ [])) →
      ∀ y ∈ raiseObjs c Φ (.match_ []), y ∈ S)
    (stop : eval.steps_lists.FindStop) (heap : eval.heap.Heap) (k : Usize) (hk : k.val ≤ n.val)
    (hg : Grew ctx.program.exprs.nodes.val heap0 heap (3 * k.val))
    (hgr : Grow ctx.program.exprs.nodes.val S 0 heap0 heap) (hst : FindStopIn n.val stop)
    (hb : eval.steps_lists.step_find_loop0.body ctx.program ctx.annotations ctx.tables
      ctx.request memo i i1 cond p v n stop heap k = ok (.done r)) :
    Grow ctx.program.exprs.nodes.val S 0 heap0 r.2 := by
  obtain ⟨hmemo, hwf0, hprog⟩ := lc_parts hE
  have hroom := listRoom_of_env hE
  have hsm0 : CellsSmall heap0 := hE.2.2.2.2.2.2.2.2
  have hwf := hg.2.1
  have hΦh := frameMono hg.1 hΦ
  have hxh := repMono hg.1 hx
  have hlen : heap.cells.val.length ≤ heap0.cells.val.length + 3 * k.val := hg.2.2.1
  have hscan := hroom.traversal hx hts
  have reads_room : heap.cells.val.length + 3 * ts.length + 8 ≤ Usize.max := by omega
  unfold eval.steps_lists.step_find_loop0.body at hb
  cases stop with
  | Found k1 =>
    have hk1 : k1.val < ts.length := by simp only [FindStopIn] at hst; omega
    simp only at hb
    obtain ⟨⟨t1, heap1⟩, he, hb1⟩ := f1_bind_ok_inv hb
    have hpe := spec_at (P := fun q => Grew ctx.program.exprs.nodes.val heap q.2 2 ∧
      ThunkRep ctx.program.exprs.nodes.val q.2 q.1.val ts[k1.val] ∧
      Grow ctx.program.exprs.nodes.val S 0 heap q.2)
      (element_grow heap v k1 x ts hwf (by omega) hxh hts hk1 hSe) he
    simp only at hpe hb1
    obtain ⟨f, -, hb2⟩ := f1_bind_ok_inv hb1
    cases f with
    | Got rt ot =>
      simp only at hb2
      obtain ⟨i2, hi2, hb3⟩ := f1_bind_ok_inv hb2
      have hi2v := usize_succ_val (by omega) hi2
      obtain ⟨⟨reads, heap2⟩, hfr, hb4⟩ := f1_bind_ok_inv hb3
      obtain ⟨reads1, -, hb5⟩ := f1_bind_ok_inv hb4
      have hr := ControlFlow.done.inj (s1_ok_inj hb5)
      subst hr
      have hfg := spec_at (P := fun q => Grew ctx.program.exprs.nodes.val heap1 q.2 (3 * i2.val) ∧
        Grow ctx.program.exprs.nodes.val S 0 heap1 q.2)
        (find_reads_grow heap1 { frame := i, expr := i1 } p v i2 cond x ts Φ op hpe.1.2.1 hprog
          (by have := hpe.1.2.2.1; have := hroom.1; omega) (frameMono hpe.1.1 hΦh) hop (repMono hpe.1.1 hxh)
          hts (by omega) h30 hSe hSf) hfr
      exact grow_trans hgr (grow_trans hpe.2.2 hfg.2)
    | Need q =>
      simp only at hb2
      have hr := ControlFlow.done.inj (s1_ok_inj hb2)
      subst hr
      exact grow_trans hgr hpe.2.2
  | NoValue k1 o =>
    have hk1 : k1.val < ts.length := by simp only [FindStopIn] at hst; omega
    simp only at hb
    obtain ⟨i2, hi2, hb1⟩ := f1_bind_ok_inv hb
    have hi2v := usize_succ_val (by omega) hi2
    obtain ⟨⟨reads, heap1⟩, hfr, hb2⟩ := f1_bind_ok_inv hb1
    have hr := ControlFlow.done.inj (s1_ok_inj hb2)
    subst hr
    have hfg := spec_at (P := fun q => Grew ctx.program.exprs.nodes.val heap q.2 (3 * i2.val) ∧
      Grow ctx.program.exprs.nodes.val S 0 heap q.2)
      (find_reads_grow heap { frame := i, expr := i1 } p v i2 cond x ts Φ op hwf hprog reads_room hΦh
        hop hxh hts (by omega) h30 hSe hSf) hfr
    exact grow_trans hgr hfg.2
  | Nothing =>
    simp only at hb
    by_cases hlt : k < n
    · rw [ite_eq_left hlt] at hb
      have hkl : k.val < ts.length := by scalar_tac
      obtain ⟨⟨t1, heap1⟩, he, hb1⟩ := f1_bind_ok_inv hb
      have hpe := spec_at (P := fun q => Grew ctx.program.exprs.nodes.val heap q.2 2 ∧
        ThunkRep ctx.program.exprs.nodes.val q.2 q.1.val ts[k.val] ∧
        Grow ctx.program.exprs.nodes.val S 0 heap q.2)
        (element_grow heap v k x ts hwf (by omega) hxh hts hkl hSe) he
      simp only at hpe hb1
      obtain ⟨i2, hi2, hb2⟩ := f1_bind_ok_inv hb1
      have hi2v := usize_succ_val (by omega) hi2
      obtain ⟨⟨f, heap2⟩, hfe, hb3⟩ := f1_bind_ok_inv hb2
      have hpf := spec_at (P := fun q => Grew ctx.program.exprs.nodes.val heap1 q.2 1 ∧
        FrameRep ctx.program.exprs.nodes.val q.2 q.1.val (Φ.extend op ts[k.val] (k.val + 1)) ∧
        Grow ctx.program.exprs.nodes.val S 0 heap1 q.2)
        (frame_extend_growS heap1 i i1 t1 i2 Φ op ts[k.val] (k.val + 1) hpe.1.2.1 hprog
          (by have := hpe.1.2.2.1; omega) (frameMono hpe.1.1 hΦh) hop hpe.2.1
          ⟨hi2v, by unfold nameLimit; omega⟩ (hSf _ (extFrames_mem hkl))) hfe
      simp only at hpf hb3
      obtain ⟨og, -, hb4⟩ := f1_bind_ok_inv hb3
      cases og with
      | none =>
        simp only at hb4
        have hr := ControlFlow.done.inj (s1_ok_inj hb4)
        subst hr
        exact grow_trans hgr (grow_trans hpe.2.2 hpf.2.2)
      | some o1 =>
        simp only at hb4
        obtain ⟨b, -, hb5⟩ := f1_bind_ok_inv hb4
        obtain ⟨stop1, -, hb6⟩ := f1_bind_ok_inv hb5
        exact absurd (s1_ok_inj hb6) (by simp)
    · rw [ite_eq_right hlt] at hb
      have hnl : n.val ≤ ts.length := by omega
      obtain ⟨⟨reads, heap1⟩, hfr, hb1⟩ := f1_bind_ok_inv hb
      have hfg := spec_at (P := fun q => Grew ctx.program.exprs.nodes.val heap q.2 (3 * n.val) ∧
        Grow ctx.program.exprs.nodes.val S 0 heap q.2)
        (find_reads_grow heap { frame := i, expr := i1 } p v n cond x ts Φ op hwf hprog reads_room hΦh
          hop hxh hts hnl h30 hSe hSf) hfr
      simp only at hfg hb1
      obtain ⟨⟨o, heap2⟩, hra, hb2⟩ := f1_bind_ok_inv hb1
      have hr := ControlFlow.done.inj (s1_ok_inj hb2)
      subst hr
      have hroom2 : heap1.cells.val.length + 4 ≤ Usize.max := by
        have := hfg.1.2.2.1; omega
      have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap1
          (eval.heap.Requirement.Match (alloc.vec.Vec.new Usize)) (.match_ []) := by
        simp [Lists.RequirementRep, ids, alloc.vec.Vec.new]
      have hΦ1 := frameMono hfg.1.1 hΦh
      have hsm1 : CellsSmall heap1 := hfg.1.2.2.2 (hg.2.2.2 hsm0)
      obtain ⟨o', heap2', hr', -, -, -, -, hout⟩ := s1_spec_exists_pair
        (s1_raise hE.1.1 hE.2.1.2.2.2.2 rfl hfg.1.2.1 hprog hroom2 hsm1 hΦ1 hreq
          (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens]))
      obtain ⟨o'', heap2'', hr'', hgrow⟩ := s1_spec_exists_pair
        (s1_raise_grow hE.1.1 hE.2.1.2.2.2.2 rfl hfg.1.2.1 hprog hroom2 hΦ1 hreq)
      rw [hra] at hr' hr''
      obtain ⟨e1, e2⟩ := Prod.mk.inj (s1_ok_inj hr')
      obtain ⟨e3, e4⟩ := Prod.mk.inj (s1_ok_inj hr'')
      subst e1 e2 e3 e4
      exact grow_trans hgr (grow_trans hfg.2 (hgrow S (hR reads o rfl hout)))

/-- A step of the loop of `find` that goes on is at an element of the list: the next state is at
the next element, and it adds no cell besides that element and its frame. -/
theorem find_body_cont {ctx : eval.context.Ctx} {heap0 : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap0 c L memo es)
    (i i1 cond v n : Usize) (p : eval.outcome.Place) (Φ : Frame) (op : Expr) (x : Value)
    (ts : List Ir.Thunk)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap0 i.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val i1.val op)
    (hx : ValueRep ctx.program.exprs.nodes.val heap0 v.val x) (hts : x.asList? = some ts)
    (hn : n.val = ts.length) (h30 : ts.length ≤ 2 ^ 30) {S : List SObj}
    (hSe : ∀ y ∈ GrowObjs.elems ts, y ∈ S)
    (hSf : ∀ Φ' ∈ GrowObjs.extFrames op Φ ts, SObj.frame Φ' ∈ S)
    (stop : eval.steps_lists.FindStop) (heap : eval.heap.Heap) (k : Usize)
    (hg : Grew ctx.program.exprs.nodes.val heap0 heap (3 * k.val))
    (hgr : Grow ctx.program.exprs.nodes.val S 0 heap0 heap)
    (y : eval.steps_lists.FindStop × eval.heap.Heap × Usize)
    (hb : eval.steps_lists.step_find_loop0.body ctx.program ctx.annotations ctx.tables
      ctx.request memo i i1 cond p v n stop heap k = ok (.cont y)) :
    y.2.2.val = k.val + 1 ∧ k.val < n.val ∧
      Grew ctx.program.exprs.nodes.val heap0 y.2.1 (3 * y.2.2.val) ∧
      Grow ctx.program.exprs.nodes.val S 0 heap0 y.2.1 ∧ FindStopIn n.val y.1 := by
  obtain ⟨hmemo, hwf0, hprog⟩ := lc_parts hE
  have hroom := listRoom_of_env hE
  have hwf := hg.2.1
  have hΦh := frameMono hg.1 hΦ
  have hxh := repMono hg.1 hx
  have hlen : heap.cells.val.length ≤ heap0.cells.val.length + 3 * k.val := hg.2.2.1
  unfold eval.steps_lists.step_find_loop0.body at hb
  cases stop with
  | Found k1 =>
    simp only at hb
    obtain ⟨⟨t1, heap1⟩, -, hb1⟩ := f1_bind_ok_inv hb
    obtain ⟨f, -, hb2⟩ := f1_bind_ok_inv hb1
    cases f with
    | Got rt ot =>
      simp only at hb2
      obtain ⟨i2, -, hb3⟩ := f1_bind_ok_inv hb2
      obtain ⟨⟨reads, heap2⟩, -, hb4⟩ := f1_bind_ok_inv hb3
      obtain ⟨reads1, -, hb5⟩ := f1_bind_ok_inv hb4
      exact absurd (s1_ok_inj hb5) (by simp)
    | Need q =>
      simp only at hb2
      exact absurd (s1_ok_inj hb2) (by simp)
  | NoValue k1 o =>
    simp only at hb
    obtain ⟨i2, -, hb1⟩ := f1_bind_ok_inv hb
    obtain ⟨⟨reads, heap1⟩, -, hb2⟩ := f1_bind_ok_inv hb1
    exact absurd (s1_ok_inj hb2) (by simp)
  | Nothing =>
    simp only at hb
    by_cases hlt : k < n
    · rw [ite_eq_left hlt] at hb
      have hkl : k.val < ts.length := by scalar_tac
      have hkn : k.val < n.val := by scalar_tac
      obtain ⟨⟨t1, heap1⟩, he, hb1⟩ := f1_bind_ok_inv hb
      have hpe := spec_at (P := fun q => Grew ctx.program.exprs.nodes.val heap q.2 2 ∧
        ThunkRep ctx.program.exprs.nodes.val q.2 q.1.val ts[k.val] ∧
        Grow ctx.program.exprs.nodes.val S 0 heap q.2)
        (element_grow heap v k x ts hwf (by have := hroom.1; omega) hxh hts hkl hSe) he
      simp only at hpe hb1
      obtain ⟨i2, hi2, hb2⟩ := f1_bind_ok_inv hb1
      have hi2v := usize_succ_val (by omega) hi2
      obtain ⟨⟨f, heap2⟩, hfe, hb3⟩ := f1_bind_ok_inv hb2
      have hpf := spec_at (P := fun q => Grew ctx.program.exprs.nodes.val heap1 q.2 1 ∧
        FrameRep ctx.program.exprs.nodes.val q.2 q.1.val (Φ.extend op ts[k.val] (k.val + 1)) ∧
        Grow ctx.program.exprs.nodes.val S 0 heap1 q.2)
        (frame_extend_growS heap1 i i1 t1 i2 Φ op ts[k.val] (k.val + 1) hpe.1.2.1 hprog
          (by have := hpe.1.2.2.1; have := hroom.1; omega) (frameMono hpe.1.1 hΦh) hop hpe.2.1
          ⟨hi2v, by unfold nameLimit; omega⟩ (hSf _ (extFrames_mem hkl))) hfe
      simp only at hpf hb3
      obtain ⟨og, -, hb4⟩ := f1_bind_ok_inv hb3
      cases og with
      | none =>
        simp only at hb4
        exact absurd (s1_ok_inj hb4) (by simp)
      | some o1 =>
        simp only at hb4
        obtain ⟨b, -, hb5⟩ := f1_bind_ok_inv hb4
        obtain ⟨stop1, hs1, hb6⟩ := f1_bind_ok_inv hb5
        have hy := ControlFlow.cont.inj (s1_ok_inj hb6)
        subst hy
        refine ⟨hi2v, hkn, ?_, grow_trans hgr (grow_trans hpe.2.2 hpf.2.2),
          find_stop_in hkn hs1⟩
        exact (hg.trans (hpe.1.trans hpf.1)).mono (by simp only; omega)
    · rw [ite_eq_right hlt] at hb
      obtain ⟨⟨reads, heap1⟩, -, hb1⟩ := f1_bind_ok_inv hb
      obtain ⟨⟨o, heap2⟩, -, hb2⟩ := f1_bind_ok_inv hb1
      exact absurd (s1_ok_inj hb2) (by simp)

/-- **The loop of `find`, from any state of it, adds no cell besides the elements of the list,
their frames, and the raise of `match` when its outcome is that raise.** -/
theorem find_loop_grow {ctx : eval.context.Ctx} {heap0 : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap0 c L memo es)
    (i i1 cond v n : Usize) (p : eval.outcome.Place) (Φ : Frame) (op : Expr) (x : Value)
    (ts : List Ir.Thunk)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap0 i.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val i1.val op)
    (hx : ValueRep ctx.program.exprs.nodes.val heap0 v.val x) (hts : x.asList? = some ts)
    (hn : n.val = ts.length) (h30 : ts.length ≤ 2 ^ 30) {S : List SObj}
    (hSe : ∀ y ∈ GrowObjs.elems ts, y ∈ S)
    (hSf : ∀ Φ' ∈ GrowObjs.extFrames op Φ ts, SObj.frame Φ' ∈ S)
    (r : eval.outcome.Stepped × eval.heap.Heap)
    (hR : ∀ rds od, r.1 = .Done rds od →
      OutcomeRep ctx.program.exprs.nodes.val r.2 od (c.raise Φ (.match_ [])) →
      ∀ y ∈ raiseObjs c Φ (.match_ []), y ∈ S) :
    ∀ (m : Nat) (stop : eval.steps_lists.FindStop) (heap : eval.heap.Heap) (k : Usize),
      n.val - k.val = m → k.val ≤ n.val →
      Grew ctx.program.exprs.nodes.val heap0 heap (3 * k.val) →
      Grow ctx.program.exprs.nodes.val S 0 heap0 heap → FindStopIn n.val stop →
      eval.steps_lists.step_find_loop0 stop ctx.program ctx.annotations ctx.tables ctx.request
        heap memo i i1 cond p v n k = ok r →
      Grow ctx.program.exprs.nodes.val S 0 heap0 r.2 := by
  intro m
  induction m with
  | zero =>
    intro stop heap k hm hk hg hgr hst hrun
    unfold eval.steps_lists.step_find_loop0 at hrun
    rcases loop_ok_inv hrun with hb | ⟨y, hb, -⟩
    · exact find_body_done hE i i1 cond v n p Φ op x ts hΦ hop hx hts hn h30 hSe hSf r hR stop heap
        k hk hg hgr hst hb
    · have := (find_body_cont hE i i1 cond v n p Φ op x ts hΦ hop hx hts hn h30 hSe hSf stop heap
        k hg hgr y hb).2.1
      omega
  | succ m ih =>
    intro stop heap k hm hk hg hgr hst hrun
    unfold eval.steps_lists.step_find_loop0 at hrun
    rcases loop_ok_inv hrun with hb | ⟨y, hb, hrest⟩
    · exact find_body_done hE i i1 cond v n p Φ op x ts hΦ hop hx hts hn h30 hSe hSf r hR stop heap
        k hk hg hgr hst hb
    · obtain ⟨hyk, hkn, hgy, hgry, hsty⟩ := find_body_cont hE i i1 cond v n p Φ op x ts hΦ hop hx
        hts hn h30 hSe hSf stop heap k hg hgr y hb
      obtain ⟨y1, y2, y3⟩ := y
      simp only at hyk hgy hgry hsty
      exact ih y1 y2 y3 (by omega) (by omega) hgy hgry hsty (by
        unfold eval.steps_lists.step_find_loop0
        exact hrest)

/-- **`StepRefinesGrow.find`**: `find` adds no cell besides the elements of the list, their frames
and the objects of its outcome. -/
theorem stepGrow_find : StepRefinesGrow.find := by
  rintro ctx heap c L memo es place ⟨Φ, e⟩ henv ⟨hΦ, hop⟩ hfam - - - s heap' hstep S hS
  simp only at hΦ hop
  cases e <;> simp only [Fam.find] at hfam
  rename_i le ce
  have hop' := hop
  cases hop
  rename_i a b hn hle hce
  rw [step_eq_find hn] at hstep
  have hin : ∀ y ∈ GrowObjs.find (Memo.ofEntries es) ⟨Φ, .find le ce⟩, y ∈ S :=
    fun y hy => hS y (List.mem_append_left _ hy)
  simp only [GrowObjs.find] at hin
  have hR : ∀ rds od, (s, heap').1 = .Done rds od →
      OutcomeRep ctx.program.exprs.nodes.val (s, heap').2 od (c.raise Φ (.match_ [])) →
      ∀ y ∈ raiseObjs c Φ (.match_ []), y ∈ S := by
    intro rds od hs hod y hy
    simp only at hs hod
    rcases step_find_corr henv place a b Φ le ce hΦ hle hce hop' with ⟨-, e', he'⟩ | hsp
    · rw [he'] at hstep
      exact absurd hstep (by simp)
    · have hpost := spec_at (P := ScanPost ctx.program.exprs.nodes.val heap []
        (findStepScan (Memo.ofEntries es) c Φ le ce)) hsp hstep
      subst hs
      cases hsc : findStepScan (Memo.ofEntries es) c Φ le ce with
      | stuck => rw [hsc] at hpost; exact hpost.elim
      | need q => rw [hsc] at hpost; exact hpost.elim
      | done rs o =>
        rw [hsc] at hpost
        obtain ⟨-, -, hd⟩ := hpost
        have := Lists.outcomeFun hd hod
        subst this
        apply hS
        apply List.mem_append_right
        rw [stepObjs_of_step (findStepScan_sound hsc), outObjs_raise]
        exact hy
  obtain ⟨hmemo, hwf, hprog⟩ := lc_parts henv
  have hroom := listRoom_of_env henv
  have hlo := list_operand_spec heap memo es place.frame a Φ le hmemo hwf hprog hΦ hle hroom
  unfold eval.steps_lists.step_find at hstep
  rcases hlo with ⟨v, hv, hn', e', he⟩ | hlo
  · rw [he] at hstep
    exact absurd hstep (by simp)
  obtain ⟨⟨lr, heap1⟩, hr, hr2, hmatch⟩ := spec_imp_exists hlo
  simp only at hr2
  subst heap1
  obtain ⟨⟨lr', heap1'⟩, hlr, hk⟩ := f1_bind_ok_inv hstep
  rw [hr] at hlr
  obtain ⟨e1, e2⟩ := Prod.mk.inj (s1_ok_inj hlr)
  subst e1 e2
  cases lr with
  | Need p =>
    exact grow_of_same (congrArg Prod.snd (s1_ok_inj hk)).symm
  | Pass p o =>
    obtain ⟨rv, -, hk2⟩ := f1_bind_ok_inv hk
    exact grow_of_same (congrArg Prod.snd (s1_ok_inj hk2)).symm
  | Elements p v n =>
    cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
    | none => rw [hm] at hmatch; exact hmatch.elim
    | some om =>
      cases om with
      | violation ss hs => rw [hm] at hmatch; exact hmatch.elim
      | val x =>
        rw [hm] at hmatch
        obtain ⟨hpp, hx, ts, hts, hn', h30⟩ := hmatch
        have hlist : GrowObjs.listOf (Memo.ofEntries es) Φ le = ts := by
          rw [listOf_of hm, asTs_of hts]
        rw [hlist] at hin
        exact find_loop_grow henv place.frame place.expr b v n p Φ (.find le ce) x ts hΦ hop' hx
          hts hn' h30 (fun y hy => hin y (List.mem_append_left _ hy))
          (fun Φ' h => hin _ (List.mem_append_right _ (List.mem_map.mpr ⟨Φ', h, rfl⟩)))
          (s, heap') hR _ .Nothing heap 0#usize rfl (by simp) ((Grew.refl hwf).mono (by simp))
          (grow_refl _ _ _) trivial hk

end Lemma.Link
