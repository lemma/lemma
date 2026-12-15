module
public import Proofs.Steps.ListsCIter
public import Proofs.Steps.ListsBReads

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
needed, and by at most 3 for an outcome (the violation that nothing matches). -/
def ScanPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (pre : List Place) (sc : Scan)
    (r : eval.outcome.Stepped × eval.heap.Heap) : Prop :=
  match sc, r.1 with
  | .need π, .Need q _ => Grew nodes heap r.2 3 ∧ PlaceRep nodes r.2 q π
  | .done rs o, .Done rds od =>
    Grew nodes heap r.2 3 ∧ DoneRep nodes r.2 rds od (pre ++ rs) o
  | _, _ => False

theorem scanPost_prepend {nodes : List ir.program.Node} {heap : eval.heap.Heap} {pre : List Place}
    {π : Place} {sc : Scan} {r : eval.outcome.Stepped × eval.heap.Heap}
    (h : ScanPost nodes heap (pre ++ [π]) sc r) : ScanPost nodes heap pre (sc.prepend π) r := by
  cases sc with
  | stuck => simp [ScanPost] at h
  | need q =>
    cases hr : r.1 with
    | Done rds od => simp [ScanPost, hr] at h
    | Need q' k' =>
      simp only [ScanPost, hr, Scan.prepend] at h ⊢
      exact h
  | done rs o =>
    cases hr : r.1 with
    | Done rds od =>
      simp only [ScanPost, hr, Scan.prepend] at h ⊢
      refine ⟨h.1, ?_⟩
      have := h.2
      rwa [List.append_assoc, List.singleton_append] at this
    | Need q k => simp [ScanPost, hr] at h

theorem lc_parts {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es) :
    MemoReads ctx.program.exprs.nodes.val heap memo es ∧
    WfHeap ctx.program.exprs.nodes.val heap ∧ WfExprs ctx.program.exprs.nodes.val :=
  ⟨hE.memoReads, hE.2.1.2.2.1, hE.2.1.1.1⟩

theorem lc_isBool_nonbool (x : Value) (h : ∀ y, x ≠ .bool y) (b : Bool) :
    (Outcome.val x).IsBool b = false := by
  cases x <;> simp_all [Outcome.IsBool]

theorem findScan_nonbool {M : Memo} {c : Ctx} {op : Expr} {Φ : Frame} {cond : Expr} {k : Nat}
    {t : Thunk} {rest : List Thunk} {x : Value} (hM : M ⟨Φ.extend op t k, cond⟩ = some (.val x))
    (h : ∀ y, x ≠ .bool y) : findScan M c op Φ cond k (t :: rest) = .stuck := by
  cases x <;> simp_all [findScan]

/-- What the loop of `find` reads once it stops at the element `m`: the list, then the conditions of
the elements before `m` (`find_reads`), when their places all have outcomes (their frames are in the
heap, so the heap is unchanged). -/
theorem find_reads_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (es : List Entry)
    (place p : eval.outcome.Place) (v m cond : Usize) (Φ : Frame) (op ce : Expr) (π0 : Place)
    (x : Value) (ts : List Ir.Thunk)
    (hmemo : MemoReads nodes heap memo es) (hwf : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hroom : ListRoom heap)
    (hΦ : FrameRep nodes heap place.frame.val Φ) (hop : ExprRep nodes place.expr.val op)
    (hce : ExprRep nodes cond.val ce)
    (hx : ValueRep nodes heap v.val x) (hts : x.asList? = some ts) (h30 : ts.length ≤ 2 ^ 30)
    (hp : PlaceRep nodes heap p π0) (hm : m.val ≤ ts.length)
    (hall : ∀ j (hj : j < ts.length), j < m.val →
      Memo.ofEntries es ⟨Φ.extend op ts[j] (j + 1), ce⟩ ≠ none) :
    eval.steps_lists.find_reads heap place p v m cond ⦃ r =>
      r.2 = heap ∧
        List.Forall₂ (PlaceRep nodes heap) r.1.val (π0 :: (elementPlaces op Φ ts ce).take m.val) ⦄ := by
  unfold eval.steps_lists.find_reads
  obtain ⟨rv, hrv, hrv'⟩ := spec_imp_exists (lc_one_read_spec p)
  simp only [hrv, Std.bind_ok]
  unfold eval.steps_lists.find_reads_loop
  have hlen2 : heap.cells.val.length + 2 < Usize.max := hroom.len 2 (by omega)
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize) =>
      m.val - q.2.2.val)
    (inv := fun q => q.1 = heap ∧ q.2.2.val ≤ m.val ∧
      List.Forall₂ (PlaceRep nodes heap) q.2.1.val
        (π0 :: (elementPlaces op Φ ts ce).take q.2.2.val))
  · rintro ⟨hh, reads, k⟩ ⟨hh0, hkm, hreads⟩
    simp only at hh0 hkm hreads ⊢
    subst hh0
    unfold eval.steps_lists.find_reads_loop.body
    by_cases hlt : k < m
    · have hkm' : k.val < m.val := by scalar_tac
      have hk : k.val < ts.length := by omega
      simp only [hlt, ↓reduceIte]
      obtain ⟨o0, hM⟩ := Option.ne_none_iff_exists'.mp (hall k.val hk hkm')
      obtain ⟨f0, hf0⟩ := lc_memo_frame hmemo hM
      obtain ⟨⟨t, heap1⟩, hr1, hg1, hT1, hf1⟩ :=
        spec_imp_exists (lc_element hh v k x ts hwf hlen2 hx hts hk)
      dsimp only at hg1 hT1 hf1
      have e1 : heap1 = hh := hf1 (lc_thunk_of_frame hf0)
      subst e1
      obtain ⟨i2, hr2, hi2⟩ : ∃ i2, k + 1#usize = ok i2 ∧ i2.val = k.val + 1 := by
        obtain ⟨i2, h, h2⟩ :=
          spec_imp_exists (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        exact ⟨i2, h, by simpa using h2⟩
      obtain ⟨⟨f, heap2⟩, hr3, hg2, hFr, hf2⟩ := spec_imp_exists
        (lc_frame_extend heap1 place.frame place.expr t i2 Φ op ts[k.val] (k.val + 1) hwf hprog
          (by omega) hΦ hop hT1 ⟨hi2, by show k.val + 1 < 4294967296; omega⟩)
      dsimp only at hg2 hFr hf2
      have e2 : heap2 = heap1 := hf2 ⟨f0, hf0⟩
      subst e2
      have hcap : reads.val.length < Usize.max := by
        have h1 := hreads.length_eq
        have h2 := hroom.1
        simp only [List.length_cons, List.length_take, lb_elementPlaces_length] at h1
        omega
      obtain ⟨reads1, hp1, hreads1⟩ := spec_imp_exists
        (alloc.vec.Vec.push_spec reads ⟨f, cond⟩ hcap)
      simp only [hr1, hr2, hr3, hp1, Std.bind_ok, uncurry, spec_ok]
      refine ⟨⟨trivial, by omega, ?_⟩, by scalar_tac⟩
      rw [hreads1, hi2, lb_elementPlaces_take_succ op Φ ts ce k.val hk, ← List.cons_append]
      exact lb_forall₂_snoc hreads ⟨hFr, hce⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = m.val := by
        have : ¬ k.val < m.val := by scalar_tac
        omega
      rw [this] at hreads
      exact ⟨trivial, hreads⟩
  · refine ⟨rfl, by simp, ?_⟩
    rw [hrv']
    exact .cons hp .nil

/-- Where the loop of `find` stops at the element `k`, whose condition has the outcome `o0`. -/
def FindStopRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (k : Nat) (o0 : Outcome) :
    eval.steps_lists.FindStop → Prop
  | .Nothing => o0 = .val (.bool false)
  | .Found j => j.val = k ∧ o0 = .val (.bool true)
  | .NoValue j o => j.val = k ∧ OutcomeRep nodes heap o o0 ∧ ∀ w, o0 ≠ .val w

/-- One iteration of the loop of `find`, at the element `k` of `ts`, before it stops: the
condition is read, and it needs its place, or the loop goes on (to stop there or not). -/
theorem find_body {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (i i1 cond v n : Usize) (p : eval.outcome.Place) (Φ : Frame) (op ce : Expr) (x : Value)
    (ts : List Ir.Thunk)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap i.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val i1.val op)
    (hce : ExprRep ctx.program.exprs.nodes.val cond.val ce)
    (hx : ValueRep ctx.program.exprs.nodes.val heap v.val x) (hts : x.asList? = some ts)
    (hn : n.val = ts.length) (h30 : ts.length ≤ 2 ^ 30)
    (k : Usize) (pre : List Place) (hk : k.val < ts.length) :
    (findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (ts.drop k.val) = .stuck ∧
      ∃ e, eval.steps_lists.step_find_loop0.body ctx.program ctx.annotations ctx.tables ctx.request memo i i1 cond p v n
        eval.steps_lists.FindStop.Nothing heap k = .fail e) ∨
    eval.steps_lists.step_find_loop0.body ctx.program ctx.annotations ctx.tables ctx.request memo i i1 cond p v n
        eval.steps_lists.FindStop.Nothing heap k ⦃ r =>
      match r with
      | .done z => ScanPost ctx.program.exprs.nodes.val heap pre
          (findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (ts.drop k.val)) z
      | .cont (s, heap', k') => heap' = heap ∧ k'.val = k.val + 1 ∧
          ∃ o0, Memo.ofEntries es ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ = some o0 ∧
            FindStopRep ctx.program.exprs.nodes.val heap k.val o0 s ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := lc_parts hE
  have hroom := listRoom_of_env hE
  have hkn : k < n := by scalar_tac
  have hlen2 : heap.cells.val.length + 2 < Usize.max := hroom.len 2 (by omega)
  have hdrop : ts.drop k.val = ts[k.val] :: ts.drop (k.val + 1) := List.drop_eq_getElem_cons hk
  unfold eval.steps_lists.step_find_loop0.body
  simp only [hkn, ↓reduceIte]
  obtain ⟨⟨t, heap1⟩, hr1, hg1, hT1, hf1⟩ :=
    spec_imp_exists (lc_element heap v k x ts hwf hlen2 hx hts hk)
  dsimp only at hg1 hT1 hf1
  obtain ⟨i2, hr2, hi2⟩ : ∃ i2, k + 1#usize = ok i2 ∧ i2.val = k.val + 1 := by
    obtain ⟨i2, h, h2⟩ := spec_imp_exists (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    exact ⟨i2, h, by simpa using h2⟩
  have hlen1 : heap1.cells.val.length + 2 ≤ Usize.max := by
    have := hg1.2.2.1; have := hroom.len 4 (by omega); omega
  obtain ⟨⟨f, heap2⟩, hr3, hg2, hFr, hf2⟩ := spec_imp_exists
    (lc_frame_extend heap1 i i1 t i2 Φ op ts[k.val] (k.val + 1) hg1.2.1 hprog hlen1
      (frameMono hg1.1 hΦ) hop hT1 ⟨hi2, by show k.val + 1 < 4294967296; omega⟩)
  dsimp only at hg2 hFr hf2
  have hext12 : HeapExtends heap heap2 := HeapSpec.heapExtends_trans hg1.1 hg2.1
  have hm2 : MemoReads ctx.program.exprs.nodes.val heap2 memo es :=
    memoReadsMono hext12 hmemo
  have hp2 : PlaceRep ctx.program.exprs.nodes.val heap2 ⟨f, cond⟩
      ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ := ⟨hFr, hce⟩
  obtain ⟨og, hrg, hog⟩ := spec_imp_exists (s1_get_spec hg2.2.1 hprog hm2 hp2)
  simp only [hr1, hr2, hr3, hrg, Std.bind_ok, uncurry]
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
      show ScanPost _ heap pre _ (eval.outcome.Stepped.Need ⟨f, cond⟩ k, heap2)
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
      have hb1 := s1_is_bool heap hog true
      have hb2 := s1_is_bool heap hog false
      have hsc0 : findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (List.drop k.val ts) =
          findScan (Memo.ofEntries es) c op Φ ce (k.val + 1)
            (T :: List.drop (k.val + 1) ts) := by rw [hdrop]
      cases o0 with
      | violation ss hs =>
        cases hog with
        | violation hne hsr =>
          simp only [hb1, hb2, Std.bind_ok, Outcome.IsBool, Bool.false_eq_true, ↓reduceIte]
          right
          refine (spec_ok _).mpr ⟨rfl, hi2, _, rfl, rfl, ?_, fun w h => nomatch h⟩
          exact .violation hne hsr
      | val y =>
        by_cases hyb : ∃ b, y = .bool b
        · obtain ⟨b, rfl⟩ := hyb
          cases b
          · -- the condition is false: the loop goes on
            simp only [hb1, hb2, Std.bind_ok, Outcome.IsBool]
            simp only [Bool.false_beq, Bool.not_true, Bool.not_false, Bool.false_eq_true,
              ↓reduceIte, Std.bind_ok]
            right
            refine (spec_ok _).mpr ?_
            exact ⟨rfl, hi2, _, rfl, rfl⟩
          · -- the condition is true: the loop stops at the element
            simp only [hb1, Std.bind_ok, Outcome.IsBool]
            simp only [beq_self_eq_true, ↓reduceIte, Std.bind_ok]
            right
            refine (spec_ok _).mpr ?_
            exact ⟨rfl, hi2, _, rfl, rfl, rfl⟩
        · left
          simp only [not_exists] at hyb
          cases hog with
          | val hv =>
            have hn1 := lc_isBool_nonbool y hyb true
            have hn2 := lc_isBool_nonbool y hyb false
            simp only [hb1, hb2, hn1, hn2, Std.bind_ok]
            simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_fail]
            refine ⟨?_, _, rfl⟩
            rw [hsc0]
            exact findScan_nonbool hM hyb

/-- The loop of `find` stopped at the element `k1`, whose condition is true: the element is forced,
and the reads are the list, the conditions up to `k1`, and what forcing reads. -/
theorem find_found {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (i i1 cond v n : Usize) (p : eval.outcome.Place) (Φ : Frame) (op le ce : Expr) (x : Value)
    (ts : List Ir.Thunk)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap i.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val i1.val op)
    (hce : ExprRep ctx.program.exprs.nodes.val cond.val ce)
    (hx : ValueRep ctx.program.exprs.nodes.val heap v.val x) (hts : x.asList? = some ts)
    (h30 : ts.length ≤ 2 ^ 30)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p ⟨Φ, le⟩)
    (k1 k' : Usize) (hk : k1.val < ts.length)
    (hM : Memo.ofEntries es ⟨Φ.extend op ts[k1.val] (k1.val + 1), ce⟩ = some (.val (.bool true)))
    (hall : ∀ j (hj : j < ts.length), j < k1.val →
      Memo.ofEntries es ⟨Φ.extend op ts[j] (j + 1), ce⟩ ≠ none) :
    eval.steps_lists.step_find_loop0.body ctx.program ctx.annotations ctx.tables ctx.request memo i i1 cond p v n
        (eval.steps_lists.FindStop.Found k1) heap k' ⦃ r =>
      match r with
      | .done z => ScanPost ctx.program.exprs.nodes.val heap
          (⟨Φ, le⟩ :: (elementPlaces op Φ ts ce).take k1.val)
          (findScan (Memo.ofEntries es) c op Φ ce (k1.val + 1) (ts.drop k1.val)) z
      | .cont _ => False ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := lc_parts hE
  have hroom := listRoom_of_env hE
  have hlen2 : heap.cells.val.length + 2 < Usize.max := hroom.len 2 (by omega)
  have hdrop : ts.drop k1.val = ts[k1.val] :: ts.drop (k1.val + 1) := List.drop_eq_getElem_cons hk
  unfold eval.steps_lists.step_find_loop0.body
  obtain ⟨f0, hf0⟩ := lc_memo_frame hmemo hM
  obtain ⟨⟨t, heap1⟩, hr1, hg1, hT1, hf1⟩ :=
    spec_imp_exists (lc_element heap v k1 x ts hwf hlen2 hx hts hk)
  dsimp only at hg1 hT1 hf1
  have e1 : heap1 = heap := hf1 (lc_thunk_of_frame hf0)
  rw [e1] at hr1 hT1
  obtain ⟨i2, hr2, hi2⟩ : ∃ i2, k1 + 1#usize = ok i2 ∧ i2.val = k1.val + 1 := by
    obtain ⟨i2, h, h2⟩ :=
      spec_imp_exists (Usize.add_spec (x := k1) (y := 1#usize) (by scalar_tac))
    exact ⟨i2, h, by simpa using h2⟩
  have hall' : ∀ j (hj : j < ts.length), j < i2.val →
      Memo.ofEntries es ⟨Φ.extend op ts[j] (j + 1), ce⟩ ≠ none := by
    intro j hj hji
    by_cases hjk : j < k1.val
    · exact hall j hj hjk
    · have : j = k1.val := by omega
      subst this
      rw [hM]; simp
  obtain ⟨⟨reads, heap2⟩, hrr, hh2, hreads⟩ := spec_imp_exists
    (find_reads_spec heap memo es ⟨i, i1⟩ p v i2 cond Φ op ce ⟨Φ, le⟩ x ts hmemo hwf hprog hroom
      hΦ hop hce hx hts h30 hp (by omega) hall')
  dsimp only at hh2 hreads
  rw [hh2] at hrr
  rw [hi2, lb_elementPlaces_take_succ op Φ ts ce k1.val hk] at hreads
  have hsc0 : findScan (Memo.ofEntries es) c op Φ ce (k1.val + 1) (List.drop k1.val ts) =
      findScan (Memo.ofEntries es) c op Φ ce (k1.val + 1)
        (ts[k1.val] :: List.drop (k1.val + 1) ts) := by rw [hdrop]
  obtain ⟨hgot, hcomp, hneed, ⟨g, hgr⟩, hgn⟩ :=
    helper_force ctx heap c L memo es t ts[k1.val] hE.core hT1
  have hpush : ∀ (rt : alloc.vec.Vec eval.outcome.Place) (rs : List Place)
      (hrt : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) rt.val rs),
      rs.length ≤ 2 →
      ∃ reads2, eval.steps_lists.step_find_loop0_loop0 rt reads 0#usize = ok reads2 ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) reads2.val
          ((⟨Φ, le⟩ :: ((elementPlaces op Φ ts ce).take k1.val ++
            [(⟨Φ.extend op ts[k1.val] (k1.val + 1), ce⟩ : Place)])) ++ rs) := by
    intro rt rs hrt hrs
    have hcap : reads.val.length + rt.val.length ≤ Usize.max := by
      have h1 := hrt.length_eq
      have h2 := hroom.1
      have h4 := hreads.length_eq
      rw [List.length_cons, List.length_append, List.length_take_of_le
        (by rw [lb_elementPlaces_length]; omega)] at h4
      simp only [List.length_singleton] at h4
      omega
    have hloop : eval.steps_lists.step_find_loop0_loop0 rt reads 0#usize ⦃ r =>
        r.val = reads.val ++ rt.val ⦄ := by
      unfold eval.steps_lists.step_find_loop0_loop0
      exact lcPushBody_loop_spec rt reads.val reads 0#usize (by simp) hcap (by simp)
    obtain ⟨reads2, hl2, hr2'⟩ := spec_imp_exists hloop
    refine ⟨reads2, hl2, ?_⟩
    rw [hr2']
    exact List.rel_append hreads hrt
  generalize hTe : ts[k1.val] = T at hT1 hf0 hM hsc0 hgot hcomp hneed hgn hpush hreads hall'
  cases T with
  | ready w =>
    obtain ⟨rt, ot, hfr, hdr⟩ := hcomp [] (.val w) Forces.ready
    obtain ⟨reads2, hl2, hrd2⟩ := hpush rt [] hdr.1 (by simp)
    simp only [hr1, hfr, hr2, hrr, hl2, Std.bind_ok, uncurry]
    refine (spec_ok _).mpr ?_
    have hsc : findScan (Memo.ofEntries es) c op Φ ce (k1.val + 1) (List.drop k1.val ts) =
        .done [⟨Φ.extend op (.ready w) (k1.val + 1), ce⟩] (.val w) := by
      rw [hsc0]; simp [findScan, hM]
    show ScanPost _ heap _ _ (eval.outcome.Stepped.Done reads2 ot, heap)
    rw [hsc]
    exact ⟨(Grew.refl hwf).mono (by omega), by simpa using hrd2, hdr.2⟩
  | pending e Ψ =>
    cases hM2 : Memo.ofEntries es ⟨Ψ, e⟩ with
    | some o2 =>
      obtain ⟨rt, ot, hfr, hdr⟩ := hcomp [⟨Ψ, e⟩] o2 (Forces.pending hM2)
      obtain ⟨reads2, hl2, hrd2⟩ := hpush rt [⟨Ψ, e⟩] hdr.1 (by simp)
      simp only [hr1, hfr, hr2, hrr, hl2, Std.bind_ok, uncurry]
      refine (spec_ok _).mpr ?_
      have hsc : findScan (Memo.ofEntries es) c op Φ ce (k1.val + 1) (List.drop k1.val ts) =
          .done [⟨Φ.extend op (.pending e Ψ) (k1.val + 1), ce⟩, ⟨Ψ, e⟩] o2 := by
        rw [hsc0]; simp [findScan, hM, hM2]
      show ScanPost _ heap _ _ (eval.outcome.Stepped.Done reads2 ot, heap)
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
        simp only [hr1, hgr, Std.bind_ok, uncurry]
        refine (spec_ok _).mpr ?_
        have hsc : findScan (Memo.ofEntries es) c op Φ ce (k1.val + 1) (List.drop k1.val ts) =
            .need ⟨Ψ, e⟩ := by
          rw [hsc0]; simp [findScan, hM, hM2]
        show ScanPost _ heap _ _ (eval.outcome.Stepped.Need q k1, heap)
        rw [hsc]
        exact ⟨(Grew.refl hwf).mono (by omega), hπq⟩

/-- The loop of `find` stopped at the element `k1`, whose condition is no value: that is the
outcome, and the reads are the list and the conditions up to `k1`. -/
theorem find_noValue {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (i i1 cond v n : Usize) (p : eval.outcome.Place) (Φ : Frame) (op le ce : Expr) (x : Value)
    (ts : List Ir.Thunk)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap i.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val i1.val op)
    (hce : ExprRep ctx.program.exprs.nodes.val cond.val ce)
    (hx : ValueRep ctx.program.exprs.nodes.val heap v.val x) (hts : x.asList? = some ts)
    (h30 : ts.length ≤ 2 ^ 30)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p ⟨Φ, le⟩)
    (k1 k' : Usize) (hk : k1.val < ts.length) (o : eval.outcome.Outcome) (o0 : Outcome)
    (hM : Memo.ofEntries es ⟨Φ.extend op ts[k1.val] (k1.val + 1), ce⟩ = some o0)
    (ho : OutcomeRep ctx.program.exprs.nodes.val heap o o0) (hnv : ∀ w, o0 ≠ .val w)
    (hall : ∀ j (hj : j < ts.length), j < k1.val →
      Memo.ofEntries es ⟨Φ.extend op ts[j] (j + 1), ce⟩ ≠ none) :
    eval.steps_lists.step_find_loop0.body ctx.program ctx.annotations ctx.tables ctx.request memo i i1 cond p v n
        (eval.steps_lists.FindStop.NoValue k1 o) heap k' ⦃ r =>
      match r with
      | .done z => ScanPost ctx.program.exprs.nodes.val heap
          (⟨Φ, le⟩ :: (elementPlaces op Φ ts ce).take k1.val)
          (findScan (Memo.ofEntries es) c op Φ ce (k1.val + 1) (ts.drop k1.val)) z
      | .cont _ => False ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := lc_parts hE
  have hroom := listRoom_of_env hE
  have hdrop : ts.drop k1.val = ts[k1.val] :: ts.drop (k1.val + 1) := List.drop_eq_getElem_cons hk
  unfold eval.steps_lists.step_find_loop0.body
  obtain ⟨i2, hr2, hi2⟩ : ∃ i2, k1 + 1#usize = ok i2 ∧ i2.val = k1.val + 1 := by
    obtain ⟨i2, h, h2⟩ :=
      spec_imp_exists (Usize.add_spec (x := k1) (y := 1#usize) (by scalar_tac))
    exact ⟨i2, h, by simpa using h2⟩
  have hall' : ∀ j (hj : j < ts.length), j < i2.val →
      Memo.ofEntries es ⟨Φ.extend op ts[j] (j + 1), ce⟩ ≠ none := by
    intro j hj hji
    by_cases hjk : j < k1.val
    · exact hall j hj hjk
    · have : j = k1.val := by omega
      subst this
      rw [hM]; simp
  obtain ⟨⟨reads, heap2⟩, hrr, hh2, hreads⟩ := spec_imp_exists
    (find_reads_spec heap memo es ⟨i, i1⟩ p v i2 cond Φ op ce ⟨Φ, le⟩ x ts hmemo hwf hprog hroom
      hΦ hop hce hx hts h30 hp (by omega) hall')
  dsimp only at hh2 hreads
  subst hh2
  rw [hi2, lb_elementPlaces_take_succ op Φ ts ce k1.val hk] at hreads
  simp only [hr2, hrr, Std.bind_ok, uncurry]
  refine (spec_ok _).mpr ?_
  cases o0 with
  | val w => exact absurd rfl (hnv w)
  | violation ss hs =>
    have hsc : findScan (Memo.ofEntries es) c op Φ ce (k1.val + 1) (List.drop k1.val ts) =
        .done [⟨Φ.extend op ts[k1.val] (k1.val + 1), ce⟩] (.violation ss hs) := by
      rw [hdrop]; simp [findScan, hM]
    show ScanPost _ heap2 _ _ (eval.outcome.Stepped.Done reads o, heap2)
    rw [hsc]
    refine ⟨(Grew.refl hwf).mono (by omega), ?_, ho⟩
    simpa using hreads

/-- The loop of `find`, at the end of the list: no element has a true condition. -/
theorem find_end {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (i i1 cond v n : Usize) (p : eval.outcome.Place) (Φ : Frame) (op le ce : Expr) (x : Value)
    (ts : List Ir.Thunk)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap i.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val i1.val op)
    (hce : ExprRep ctx.program.exprs.nodes.val cond.val ce)
    (hx : ValueRep ctx.program.exprs.nodes.val heap v.val x) (hts : x.asList? = some ts)
    (hn : n.val = ts.length) (h30 : ts.length ≤ 2 ^ 30)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p ⟨Φ, le⟩)
    (k : Usize) (hk : k.val = ts.length)
    (hall : ∀ j (hj : j < ts.length), j < k.val →
      Memo.ofEntries es ⟨Φ.extend op ts[j] (j + 1), ce⟩ ≠ none) :
    eval.steps_lists.step_find_loop0.body ctx.program ctx.annotations ctx.tables ctx.request memo i i1 cond p v n
        eval.steps_lists.FindStop.Nothing heap k ⦃ r =>
      match r with
      | .done z => ScanPost ctx.program.exprs.nodes.val heap
          (⟨Φ, le⟩ :: (elementPlaces op Φ ts ce).take k.val)
          (.done [] (c.raise Φ (.match_ []))) z
      | .cont _ => False ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := lc_parts hE
  have hroom := listRoom_of_env hE
  have hnk : ¬ k < n := by scalar_tac
  unfold eval.steps_lists.step_find_loop0.body
  simp only [hnk, ↓reduceIte]
  obtain ⟨⟨reads, heap2⟩, hrr, hh2, hreads⟩ := spec_imp_exists
    (find_reads_spec heap memo es ⟨i, i1⟩ p v n cond Φ op ce ⟨Φ, le⟩ x ts hmemo hwf hprog hroom
      hΦ hop hce hx hts h30 hp (by omega) (fun j hj hjn => hall j hj (by omega)))
  dsimp only at hh2 hreads
  subst hh2
  have hroom2 : heap2.cells.val.length + 4 ≤ Usize.max := by have := hroom.1; omega
  have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap2
      (eval.heap.Requirement.Match (alloc.vec.Vec.new Usize)) (.match_ []) := by
    simp [Lists.RequirementRep, ids, alloc.vec.Vec.new]
  obtain ⟨o, heap1, hr, hext, hwf1, hlen1, hsm1, hout⟩ := s1_spec_exists_pair
    (s1_raise hE.1.1 hE.2.1.2.2.2.2 rfl hwf hprog hroom2 hE.2.2.2.2.2.2.2.2 hΦ hreq
      (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens]))
  simp only [hrr, hr, Std.bind_ok, uncurry]
  refine (spec_ok _).mpr ?_
  show ScanPost _ heap2 _ _ (eval.outcome.Stepped.Done reads o, heap1)
  refine ⟨⟨hext, hwf1, hlen1, fun _ => hsm1⟩, ?_, hout⟩
  rw [hn] at hreads
  rw [hk]
  simpa using placesMono hext hreads

/-- The loop of `find`, from the element `k` (before it stops): it is `findScan` of the elements
from there, and it panics when `findScan` is stuck. The conditions of the elements before `k` have
outcomes, and the reads are the list and the conditions up to where the loop stops. -/
theorem find_loop {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (i i1 cond v n : Usize) (p : eval.outcome.Place) (Φ : Frame) (op le ce : Expr) (x : Value)
    (ts : List Ir.Thunk)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap i.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val i1.val op)
    (hce : ExprRep ctx.program.exprs.nodes.val cond.val ce)
    (hx : ValueRep ctx.program.exprs.nodes.val heap v.val x) (hts : x.asList? = some ts)
    (hn : n.val = ts.length) (h30 : ts.length ≤ 2 ^ 30)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p ⟨Φ, le⟩) :
    ∀ (m : Nat) (k : Usize),
      ts.length - k.val = m → k.val ≤ ts.length →
      (∀ j (hj : j < ts.length), j < k.val →
        Memo.ofEntries es ⟨Φ.extend op ts[j] (j + 1), ce⟩ ≠ none) →
      (findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (ts.drop k.val) = .stuck ∧
        ∃ e, eval.steps_lists.step_find_loop0 eval.steps_lists.FindStop.Nothing ctx.program ctx.annotations ctx.tables ctx.request heap memo i i1
          cond p v n k = .fail e) ∨
      eval.steps_lists.step_find_loop0 eval.steps_lists.FindStop.Nothing ctx.program ctx.annotations ctx.tables ctx.request heap memo i i1 cond
          p v n k ⦃ r =>
        ScanPost ctx.program.exprs.nodes.val heap
          (⟨Φ, le⟩ :: (elementPlaces op Φ ts ce).take k.val)
          (findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (ts.drop k.val)) r ⦄ := by
  intro m
  induction m with
  | zero =>
    intro k hm hkle hall
    have hk : k.val = ts.length := by omega
    right
    have hb := find_end hE i i1 cond v n p Φ op le ce x ts hΦ hop hce hx hts hn h30 hp k hk hall
    obtain ⟨r, hrb, hpost⟩ := spec_imp_exists hb
    cases r with
    | cont st => exact hpost.elim
    | done z =>
      have hl : eval.steps_lists.step_find_loop0 eval.steps_lists.FindStop.Nothing ctx.program ctx.annotations ctx.tables ctx.request heap memo
          i i1 cond p v n k = ok z := by
        unfold eval.steps_lists.step_find_loop0
        exact lc_loop_done hrb
      rw [hl]
      refine (spec_ok _).mpr ?_
      have hd : ts.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd]
      simpa [findScan] using hpost
  | succ m ih =>
    intro k hm hkle hall
    have hk : k.val < ts.length := by omega
    have hdrop : ts.drop k.val = ts[k.val] :: ts.drop (k.val + 1) := List.drop_eq_getElem_cons hk
    rcases find_body hE i i1 cond v n p Φ op ce x ts hΦ hop hce hx hts hn h30 k
      (⟨Φ, le⟩ :: (elementPlaces op Φ ts ce).take k.val) hk with ⟨hstuck, e, he⟩ | hb
    · left
      refine ⟨hstuck, e, ?_⟩
      unfold eval.steps_lists.step_find_loop0
      exact lc_loop_fail he
    · obtain ⟨r, hrb, hpost⟩ := spec_imp_exists hb
      cases r with
      | done z =>
        right
        have hl : eval.steps_lists.step_find_loop0 eval.steps_lists.FindStop.Nothing ctx.program ctx.annotations ctx.tables ctx.request heap memo
            i i1 cond p v n k = ok z := by
          unfold eval.steps_lists.step_find_loop0
          exact lc_loop_done hrb
        rw [hl]
        exact (spec_ok _).mpr hpost
      | cont st =>
        obtain ⟨s, heap', k'⟩ := st
        obtain ⟨hh, hk', o0, hM, hs⟩ := hpost
        subst heap'
        have hl : eval.steps_lists.step_find_loop0 eval.steps_lists.FindStop.Nothing ctx.program ctx.annotations ctx.tables ctx.request heap memo
            i i1 cond p v n k =
            eval.steps_lists.step_find_loop0 s ctx.program ctx.annotations ctx.tables ctx.request heap memo i i1 cond p v n k' := by
          unfold eval.steps_lists.step_find_loop0
          exact lc_loop_cont hrb
        rw [hl]
        have hall1 : ∀ j (hj : j < ts.length), j < k.val + 1 →
            Memo.ofEntries es ⟨Φ.extend op ts[j] (j + 1), ce⟩ ≠ none := by
          intro j hj hjk
          by_cases hjk' : j < k.val
          · exact hall j hj hjk'
          · have : j = k.val := by omega
            subst this
            rw [hM]; simp
        cases s with
        | Nothing =>
          have hs' : o0 = .val (.bool false) := hs
          subst hs'
          have hsc : findScan (Memo.ofEntries es) c op Φ ce (k.val + 1) (ts.drop k.val) =
              (findScan (Memo.ofEntries es) c op Φ ce (k.val + 1 + 1)
                (ts.drop (k.val + 1))).prepend ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ := by
            rw [hdrop]; simp [findScan, hM]
          rcases ih k' (by omega) (by omega) (by rw [hk']; exact hall1) with ⟨hs, e, he⟩ | hpost'
          · left
            refine ⟨?_, e, he⟩
            rw [hsc]
            rw [hk'] at hs
            simp only [Scan.prepend]
            rw [hs]
          · right
            rw [hsc]
            rw [hk'] at hpost'
            refine spec_mono hpost' (fun r hr => scanPost_prepend ?_)
            rw [lb_elementPlaces_take_succ op Φ ts ce k.val hk] at hr
            simpa using hr
        | Found j =>
          obtain ⟨hj, hs'⟩ := hs
          subst hs'
          have hj' : j = k := UScalar.eq_of_val_eq hj
          subst hj'
          right
          have hb2 := find_found hE i i1 cond v n p Φ op le ce x ts hΦ hop hce hx hts h30 hp j k'
            hk hM hall
          obtain ⟨r2, hrb2, hpost2⟩ := spec_imp_exists hb2
          cases r2 with
          | cont st => exact hpost2.elim
          | done z =>
            have hl2 : eval.steps_lists.step_find_loop0 (eval.steps_lists.FindStop.Found j) ctx.program ctx.annotations ctx.tables ctx.request
                heap memo i i1 cond p v n k' = ok z := by
              unfold eval.steps_lists.step_find_loop0
              exact lc_loop_done hrb2
            rw [hl2]
            exact (spec_ok _).mpr hpost2
        | NoValue j o =>
          obtain ⟨hj, ho, hnv⟩ := hs
          have hj' : j = k := UScalar.eq_of_val_eq hj
          subst hj'
          right
          have hb2 := find_noValue hE i i1 cond v n p Φ op le ce x ts hΦ hop hce hx hts h30 hp j k'
            hk o o0 hM ho hnv hall
          obtain ⟨r2, hrb2, hpost2⟩ := spec_imp_exists hb2
          cases r2 with
          | cont st => exact hpost2.elim
          | done z =>
            have hl2 : eval.steps_lists.step_find_loop0 (eval.steps_lists.FindStop.NoValue j o) ctx.program ctx.annotations ctx.tables ctx.request
                heap memo i i1 cond p v n k' = ok z := by
              unfold eval.steps_lists.step_find_loop0
              exact lc_loop_done hrb2
            rw [hl2]
            exact (spec_ok _).mpr hpost2

end Lemma.Link.Lists
