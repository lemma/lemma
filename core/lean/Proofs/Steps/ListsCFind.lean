module
public import Proofs.Steps.ListsCIter

/-! Package S3 (part C): the loop of `find` (`step_find_loop0`) is `findScan` of the memo of the
entries: it gives the places read and the outcome, or the first place that the memo has none of,
and when `findScan` is stuck (a condition that is a value and no boolean) the loop panics. The heap
is not changed by an element whose condition the memo has. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

/-- What a loop of the list rules gives, for the result `sc` of reading the conditions and the
places `pre` that were read before the loop: the heap grew by at most 3 cells for a place that is
needed, and by at most 2 for an outcome (the violation that nothing matches). -/
def ScanPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (pre : List Place) (sc : Scan)
    (r : eval.outcome.Stepped × eval.heap.Heap) : Prop :=
  match sc, r.1 with
  | .need π, .Need q => Grew nodes heap r.2 3 ∧ PlaceRep nodes r.2.cells.val q π
  | .done rs o, .Done rds od =>
    Grew nodes heap r.2 2 ∧ DoneRep nodes r.2.cells.val rds od (pre ++ rs) o
  | _, _ => False

theorem scanPost_prepend {nodes : List ir.program.Node} {heap : eval.heap.Heap} {pre : List Place}
    {π : Place} {sc : Scan} {r : eval.outcome.Stepped × eval.heap.Heap}
    (h : ScanPost nodes heap (pre ++ [π]) sc r) : ScanPost nodes heap pre (sc.prepend π) r := by
  cases sc with
  | stuck => simp [ScanPost] at h
  | need q =>
    cases hr : r.1 with
    | Done rds od => simp [ScanPost, hr] at h
    | Need q' =>
      simp only [ScanPost, hr, Scan.prepend] at h ⊢
      exact h
  | done rs o =>
    cases hr : r.1 with
    | Done rds od =>
      simp only [ScanPost, hr, Scan.prepend] at h ⊢
      refine ⟨h.1, ?_⟩
      have := h.2
      rwa [List.append_assoc, List.singleton_append] at this
    | Need q => simp [ScanPost, hr] at h

theorem lc_parts {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es) :
    MemoRep ctx.program.exprs.nodes.val heap.cells.val memo es ∧
    WfHeap ctx.program.exprs.nodes.val heap.cells.val ∧ WfExprs ctx.program.exprs.nodes.val :=
  ⟨hE.2.2.2.2.2.1, hE.2.1.2.2.1, hE.2.1.1⟩

theorem lc_isBool_nonbool (x : Value) (h : ∀ y, x ≠ .bool y) (b : Bool) :
    (Outcome.val x).IsBool b = false := by
  cases x <;> simp_all [Outcome.IsBool]

theorem findScan_nonbool {M : Memo} {c : Ctx} {op : Expr} {Φ : Frame} {cond : Expr} {k : Nat}
    {t : Thunk} {rest : List Thunk} {x : Value} (hM : M ⟨Φ.extend op t k, cond⟩ = some (.val x))
    (h : ∀ y, x ≠ .bool y) : findScan M c op Φ cond k (t :: rest) = .stuck := by
  cases x <;> simp_all [findScan]

/-- One iteration of the loop of `find`, at the element `k` of `ts`. -/
theorem find_body {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (i i1 cond v n : Usize) (Φ : Frame) (op ce : Expr) (x : Value) (ts : List Ir.Thunk)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap.cells.val i.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val i1.val op)
    (hce : ExprRep ctx.program.exprs.nodes.val cond.val ce)
    (hx : ValueRep ctx.program.exprs.nodes.val heap.cells.val v.val x) (hts : x.asList? = some ts)
    (hn : n.val = ts.length) (h30 : ts.length ≤ 2 ^ 30)
    (k : Usize) (reads : alloc.vec.Vec eval.outcome.Place) (pre : List Place)
    (hk : k.val < ts.length) (hpre : pre.length = k.val + 1)
    (hreads : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) reads.val pre) :
    (findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (ts.drop k.val) = .stuck ∧
      (∃ y, Memo.ofEntries es ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ = some (.val y) ∧
        ∀ y', y ≠ .bool y') ∧
      ∃ e, eval.steps_lists.step_find_loop0.body ctx memo i i1 cond v n heap reads k = .fail e) ∨
    eval.steps_lists.step_find_loop0.body ctx memo i i1 cond v n heap reads k ⦃ r =>
      match r with
      | .done z => ScanPost ctx.program.exprs.nodes.val heap pre
          (findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (ts.drop k.val)) z
      | .cont (heap', reads', k') => heap' = heap ∧ k'.val = k.val + 1 ∧
          List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) reads'.val
            (pre ++ [(⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ : Place)]) ∧
          findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (ts.drop k.val) =
            (findScan (Memo.ofEntries es) c op Φ ce (k.val + 2) (ts.drop (k.val + 1))).prepend
              ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := lc_parts hE
  have hroom := listRoom_of_env hE
  have hkn : k < n := by scalar_tac
  have hlen2 : heap.cells.val.length + 2 < Usize.max := hroom.len 2 (by omega)
  have hcap0 : ∀ i' bs o, heap.cells.val[i.val]? = some (.Frame i' bs o) →
      bs.val.length < Usize.max := by
    intro i' bs o h
    have := hroom.frame h
    have := hroom.len 0 (by omega)
    omega
  have hdrop : ts.drop k.val = ts[k.val] :: ts.drop (k.val + 1) := List.drop_eq_getElem_cons hk
  unfold eval.steps_lists.step_find_loop0.body
  simp only [hkn, ↓reduceIte]
  obtain ⟨⟨t, heap1⟩, hr1, hg1, hT1, hf1⟩ :=
    spec_imp_exists (lc_element heap v k x ts hwf hlen2 hx hts hk)
  dsimp only at hg1 hT1 hf1
  obtain ⟨i2, hr2, hi2⟩ : ∃ i2, k + 1#usize = ok i2 ∧ i2.val = k.val + 1 := by
    obtain ⟨i2, h, h2⟩ := spec_imp_exists (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    exact ⟨i2, h, by simpa using h2⟩
  rw [hr2]
  simp only [Std.bind_ok]
  have hlen1 : heap1.cells.val.length < Usize.max := by have := hg1.2.2.1; omega
  have hcap1 := frame_cap_ext hΦ hg1.1 hcap0
  obtain ⟨⟨f, heap2⟩, hr3, hg2, hFr, hf2⟩ := spec_imp_exists
    (lc_frame_extend heap1 i i1 t i2 Φ op ts[k.val] (k.val + 1) hg1.2.1 hprog hlen1
      (frameMono hg1.1 hΦ) hop hT1 ⟨hi2, by show k.val + 1 < 4294967296; omega⟩ hcap1)
  dsimp only at hg2 hFr hf2
  have hext12 : HeapExtends heap heap2 := hg1.1.trans hg2.1
  have hm2 : MemoRep ctx.program.exprs.nodes.val heap2.cells.val memo es :=
    gv_memoRep_ext hext12 hmemo
  have hp2 : PlaceRep ctx.program.exprs.nodes.val heap2.cells.val ⟨f, cond⟩
      ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ := ⟨hFr, hce⟩
  obtain ⟨og, hrg, hog⟩ := spec_imp_exists (s1_get_spec hg2.2.1 hprog hm2 hp2)
  simp only [hr1, hr3, hrg, Std.bind_ok, uncurry]
  have hM1 : ∀ o0, Memo.ofEntries es ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ = some o0 →
      heap1 = heap ∧ heap2 = heap := by
    intro o0 hM
    obtain ⟨f0, hf0⟩ := lc_memo_frame hmemo hM
    have e1 : heap1 = heap := hf1 (lc_thunk_of_frame hf0)
    subst e1
    exact ⟨rfl, hf2 ⟨f0, hf0⟩⟩
  generalize hTe : ts[k.val] = T at hT1 hf1 hFr hf2 hp2 hog hdrop hM1 ⊢
  cases hM : Memo.ofEntries es ⟨Φ.extend op T (k.val + 1), ce⟩ with
  | none =>
    rw [hM] at hog
    cases og with
    | some o1 => exact hog.elim
    | none =>
      right
      refine (spec_ok _).mpr ?_
      show ScanPost _ heap pre _ (eval.outcome.Stepped.Need ⟨f, cond⟩, heap2)
      have hsc : findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (List.drop k.val ts) =
          .need ⟨Φ.extend op T (k.val + 1), ce⟩ := by
        rw [hdrop]; simp [findScan, hM]
      rw [hsc]
      exact ⟨(hg1.trans hg2).mono (by omega), hp2⟩
  | some o0 =>
    rw [hM] at hog
    obtain ⟨e1, e2⟩ := hM1 o0 hM
    subst heap1
    subst heap2
    cases og with
    | none => exact hog.elim
    | some o1 =>
      have hcapR : reads.val.length < Usize.max := by
        have := hreads.length_eq
        have := hroom.1
        omega
      obtain ⟨reads1, hp1, hreads1⟩ := spec_imp_exists
        (alloc.vec.Vec.push_spec reads ⟨f, cond⟩ hcapR)
      have hrd1 : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) reads1.val
          (pre ++ [(⟨Φ.extend op T (k.val + 1), ce⟩ : Place)]) := by
        rw [hreads1]
        exact List.rel_append hreads (.cons hp2 .nil)
      have hb1 := s1_is_bool heap hog true
      have hb2 := s1_is_bool heap hog false
      have hsc0 : findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (List.drop k.val ts) =
          findScan (Memo.ofEntries es) c op Φ ce (k.val + 1)
            (T :: List.drop (k.val + 1) ts) := by rw [hdrop]
      cases o0 with
      | violation ss hs =>
        cases hog with
        | violation hne hsr =>
          rename_i w
          obtain ⟨o2, hc2, hc2'⟩ := spec_imp_exists (s1_copy_outcome (eval.outcome.Outcome.Violation w))
          simp only [hp1, hb1, hb2, hc2, Std.bind_ok, Outcome.IsBool, Bool.false_eq_true, ↓reduceIte]
          right
          refine (spec_ok _).mpr ?_
          have hsc : findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (List.drop k.val ts) =
              .done [⟨Φ.extend op T (k.val + 1), ce⟩] (.violation ss hs) := by
            rw [hsc0]; simp [findScan, hM]
          show ScanPost _ heap pre _ (eval.outcome.Stepped.Done reads1 o2, heap)
          rw [hsc]
          refine ⟨(Grew.refl hwf).mono (by omega), hrd1, ?_⟩
          rw [hc2']
          exact .violation hne hsr
      | val y =>
        by_cases hyb : ∃ b, y = .bool b
        · obtain ⟨b, rfl⟩ := hyb
          cases b
          · -- the condition is false: the loop goes on
            simp only [hp1, hb1, hb2, Std.bind_ok, Outcome.IsBool]
            simp only [Bool.false_beq]
            right
            refine (spec_ok _).mpr ?_
            refine ⟨rfl, hi2, hrd1, ?_⟩
            rw [hsc0]
            simp [findScan, hM]
          · -- the condition is true: the element is forced
            simp only [hp1, hb1, hb2, Std.bind_ok, Outcome.IsBool]
            simp only [beq_self_eq_true, ↓reduceIte]
            right
            obtain ⟨hgot, hcomp, hneed, ⟨g, hgr⟩, hgn⟩ :=
              helper_force ctx heap c L memo es t T hE.core hT1
            have hpush : ∀ (rt : alloc.vec.Vec eval.outcome.Place) (rs : List Place)
                (hrt : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) rt.val rs),
                rs.length ≤ 2 →
                ∃ reads2, eval.steps_lists.step_find_loop0_loop0 reads1 rt 0#usize = ok reads2 ∧
                  List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) reads2.val
                    ((pre ++ [(⟨Φ.extend op T (k.val + 1), ce⟩ : Place)]) ++ rs) := by
              intro rt rs hrt hrs
              have hcap : reads1.val.length + rt.val.length ≤ Usize.max := by
                have h1 := hrt.length_eq
                have h2 := hroom.1
                have h3 := hreads1
                have h4 := hreads.length_eq
                have : reads1.val.length = reads.val.length + 1 := by rw [hreads1]; simp
                omega
              have hloop : eval.steps_lists.step_find_loop0_loop0 reads1 rt 0#usize ⦃ r =>
                  r.val = reads1.val ++ rt.val ⦄ := by
                unfold eval.steps_lists.step_find_loop0_loop0
                exact lcPushBody_loop_spec rt reads1.val reads1 0#usize (by simp) hcap (by simp)
              obtain ⟨reads2, hl2, hr2'⟩ := spec_imp_exists hloop
              refine ⟨reads2, hl2, ?_⟩
              rw [hr2']
              exact List.rel_append hrd1 hrt
            cases T with
            | ready w =>
              obtain ⟨rt, ot, hfr, hdr⟩ := hcomp [] (.val w) Forces.ready
              obtain ⟨reads2, hl2, hrd2⟩ := hpush rt [] hdr.1 (by simp)
              simp only [hfr, hl2, Std.bind_ok]
              refine (spec_ok _).mpr ?_
              have hsc : findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (List.drop k.val ts) =
                  .done [⟨Φ.extend op (.ready w) (k.val + 1), ce⟩] (.val w) := by
                rw [hsc0]; simp [findScan, hM]
              show ScanPost _ heap pre _ (eval.outcome.Stepped.Done reads2 ot, heap)
              rw [hsc]
              exact ⟨(Grew.refl hwf).mono (by omega), by simpa using hrd2, hdr.2⟩
            | pending e Ψ =>
              cases hM2 : Memo.ofEntries es ⟨Ψ, e⟩ with
              | some o2 =>
                obtain ⟨rt, ot, hfr, hdr⟩ := hcomp [⟨Ψ, e⟩] o2 (Forces.pending hM2)
                obtain ⟨reads2, hl2, hrd2⟩ := hpush rt [⟨Ψ, e⟩] hdr.1 (by simp)
                simp only [hfr, hl2, Std.bind_ok]
                refine (spec_ok _).mpr ?_
                have hsc : findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (List.drop k.val ts) =
                    .done [⟨Φ.extend op (.pending e Ψ) (k.val + 1), ce⟩, ⟨Ψ, e⟩] o2 := by
                  rw [hsc0]; simp [findScan, hM, hM2]
                show ScanPost _ heap pre _ (eval.outcome.Stepped.Done reads2 ot, heap)
                rw [hsc]
                refine ⟨(Grew.refl hwf).mono (by omega), ?_, hdr.2⟩
                simpa using hrd2
              | none =>
                cases g with
                | Got rt ot =>
                  obtain ⟨rs', o', hdr', hfor⟩ := hgot rt ot hgr
                  cases hfor with
                  | pending hh => rw [hM2] at hh; cases hh
                | Need q =>
                  obtain ⟨πq, hπq⟩ := hgn q hgr
                  obtain ⟨e', Φ', hT, hπeq, hnone⟩ := hneed q hgr πq hπq
                  simp only [Thunk.pending.injEq] at hT
                  obtain ⟨rfl, rfl⟩ := hT
                  subst hπeq
                  simp only [hgr, Std.bind_ok]
                  refine (spec_ok _).mpr ?_
                  have hsc : findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (List.drop k.val ts) =
                      .need ⟨Ψ, e⟩ := by
                    rw [hsc0]; simp [findScan, hM, hM2]
                  show ScanPost _ heap pre _ (eval.outcome.Stepped.Need q, heap)
                  rw [hsc]
                  exact ⟨(Grew.refl hwf).mono (by omega), hπq⟩
        · left
          simp only [not_exists] at hyb
          cases hog with
          | val hv =>
            have hn1 := lc_isBool_nonbool y hyb true
            have hn2 := lc_isBool_nonbool y hyb false
            simp only [hp1, hb1, hb2, hn1, hn2, Std.bind_ok]
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨?_, ⟨y, rfl, hyb⟩, _, rfl⟩
            rw [hsc0]
            exact findScan_nonbool hM hyb

/-- The loop of `find`, at the end of the list: no element has a true condition. -/
theorem find_end {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (i i1 cond v n : Usize) (Φ : Frame) (ts : List Ir.Thunk)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap.cells.val i.val Φ)
    (hn : n.val = ts.length)
    (k : Usize) (reads : alloc.vec.Vec eval.outcome.Place) (pre : List Place)
    (hk : k.val = ts.length)
    (hreads : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) reads.val pre) :
    eval.steps_lists.step_find_loop0.body ctx memo i i1 cond v n heap reads k ⦃ r =>
      match r with
      | .done z => ScanPost ctx.program.exprs.nodes.val heap pre
          (.done [] (c.raise Φ (.match_ []))) z
      | .cont _ => False ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := lc_parts hE
  have hroom := listRoom_of_env hE
  have hnk : ¬ k < n := by scalar_tac
  unfold eval.steps_lists.step_find_loop0.body
  simp only [hnk, ↓reduceIte]
  have hroom2 : heap.cells.val.length + 2 ≤ Usize.max := by have := hroom.1; omega
  have hreq : ReqRep ctx.program.exprs.nodes.val heap.cells.val
      (eval.heap.Req.Match (alloc.vec.Vec.new Usize)) (.match_ []) := by
    simp [ReqRep, ids, alloc.vec.Vec.new]
  obtain ⟨o, heap1, hr, hext, hwf1, hlen1, hsm1, hout⟩ := s1_spec_exists_pair
    (s1_raise hE.1.1 rfl hwf hprog hroom2 hE.2.2.2.2.2.2.2.2 hΦ hreq)
  simp only [hr, Std.bind_ok, uncurry]
  refine (spec_ok _).mpr ?_
  show ScanPost _ heap pre _ (eval.outcome.Stepped.Done reads o, heap1)
  refine ⟨⟨hext, hwf1, hlen1, fun _ => hsm1⟩, ?_, hout⟩
  simpa using placesMono hext hreads

/-- The loop of `find`, from the element `k`: it is `findScan` of the elements from there, and it
panics when `findScan` is stuck. -/
theorem find_loop {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (i i1 cond v n : Usize) (Φ : Frame) (op ce : Expr) (x : Value) (ts : List Ir.Thunk)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap.cells.val i.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val i1.val op)
    (hce : ExprRep ctx.program.exprs.nodes.val cond.val ce)
    (hx : ValueRep ctx.program.exprs.nodes.val heap.cells.val v.val x) (hts : x.asList? = some ts)
    (hn : n.val = ts.length) (h30 : ts.length ≤ 2 ^ 30) :
    ∀ (m : Nat) (k : Usize) (reads : alloc.vec.Vec eval.outcome.Place) (pre : List Place),
      ts.length - k.val = m → k.val ≤ ts.length → pre.length = k.val + 1 →
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) reads.val pre →
      (findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (ts.drop k.val) = .stuck ∧
        ∃ e, eval.steps_lists.step_find_loop0 ctx heap memo i i1 cond v n reads k = .fail e) ∨
      eval.steps_lists.step_find_loop0 ctx heap memo i i1 cond v n reads k ⦃ r =>
        ScanPost ctx.program.exprs.nodes.val heap pre
          (findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (ts.drop k.val)) r ⦄ := by
  intro m
  induction m with
  | zero =>
    intro k reads pre hm hkle hpre hreads
    have hk : k.val = ts.length := by omega
    right
    have hb := find_end hE i i1 cond v n Φ ts hΦ hn k reads pre hk hreads
    obtain ⟨r, hrb, hpost⟩ := spec_imp_exists hb
    cases r with
    | cont st => exact hpost.elim
    | done z =>
      have hl : eval.steps_lists.step_find_loop0 ctx heap memo i i1 cond v n reads k = ok z := by
        unfold eval.steps_lists.step_find_loop0
        exact lc_loop_done hrb
      rw [hl]
      refine (spec_ok _).mpr ?_
      have hd : ts.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd]
      simpa [findScan] using hpost
  | succ m ih =>
    intro k reads pre hm hkle hpre hreads
    have hk : k.val < ts.length := by omega
    rcases find_body hE i i1 cond v n Φ op ce x ts hΦ hop hce hx hts hn h30 k reads pre hk hpre
      hreads with ⟨hstuck, himm, e, he⟩ | hb
    · left
      refine ⟨hstuck, e, ?_⟩
      unfold eval.steps_lists.step_find_loop0
      exact lc_loop_fail he
    · obtain ⟨r, hrb, hpost⟩ := spec_imp_exists hb
      cases r with
      | done z =>
        right
        have hl : eval.steps_lists.step_find_loop0 ctx heap memo i i1 cond v n reads k = ok z := by
          unfold eval.steps_lists.step_find_loop0
          exact lc_loop_done hrb
        rw [hl]
        exact (spec_ok _).mpr hpost
      | cont st =>
        obtain ⟨heap', reads', k'⟩ := st
        obtain ⟨hh, hk', hrd', hsc⟩ := hpost
        subst heap'
        have hl : eval.steps_lists.step_find_loop0 ctx heap memo i i1 cond v n reads k =
            eval.steps_lists.step_find_loop0 ctx heap memo i i1 cond v n reads' k' := by
          unfold eval.steps_lists.step_find_loop0
          exact lc_loop_cont hrb
        rw [hl]
        have hpre' : (pre ++ [(⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ : Place)]).length =
            k'.val + 1 := by simp [hpre, hk']
        rcases ih k' reads' _ (by omega) (by omega) hpre' hrd' with ⟨hs, e, he⟩ | hpost'
        · left
          refine ⟨?_, e, he⟩
          rw [hsc]
          rw [hk'] at hs
          simp only [Scan.prepend]
          rw [show k.val + 2 = k.val + 1 + 1 from rfl]
          rw [hs]
        · right
          rw [hsc]
          rw [hk'] at hpost'
          rw [show k.val + 2 = k.val + 1 + 1 from rfl]
          exact spec_mono hpost' (fun r hr => scanPost_prepend hr)

end Lemma.Link.Lists
