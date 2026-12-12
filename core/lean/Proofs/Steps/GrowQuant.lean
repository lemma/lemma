module
public import Proofs.Steps.GrowMap
public import Proofs.Steps.GrowJunction
public import Proofs.Steps.ListsCQuantRule

/-! sl-run-16: the cells of `any` and `all` (`StepRefinesGrow.anyAll`), relative to the objects
they intern: the elements of the list (`element`), the frame of each element that the condition is
read in (`element_place`), and the objects of the outcome (`junction`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1 Lemma.Link.Lists Lemma.Link.Apply
open Lemma.Link.RoomLedger (SObj ObjRep)

/-- **The element `k` and the place of an expression in its frame add no cell besides the element
and the frame.** -/
theorem elem_place_growS {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (v k operator frame expr : Usize) (x : Value) (ts : List Ir.Thunk) (Φ : Frame) (op : Expr)
    (hwf : WfHeap nodes heap) (hprog : WfExprs nodes) (hroom : ListRoom heap)
    (hΦ : FrameRep nodes heap frame.val Φ) (hop : ExprRep nodes operator.val op)
    (hx : ValueRep nodes heap v.val x) (hts : x.asList? = some ts) (hk : k.val < ts.length)
    (h30 : ts.length ≤ 2 ^ 30) {S : List SObj} (hSe : ∀ y ∈ GrowObjs.elems ts, y ∈ S)
    (hSf : SObj.frame (Φ.extend op ts[k.val] (k.val + 1)) ∈ S)
    {t : Usize} {heap1 : eval.heap.Heap} {i : Usize} {q : eval.outcome.Place}
    {heap2 : eval.heap.Heap} (he1 : eval.cells.element heap v k = ok (t, heap1))
    (hi : i.val = k.val + 1)
    (he2 : eval.reads.element_place heap1 operator frame t i expr = ok (q, heap2)) :
    Grow nodes S 0 heap heap2 := by
  have hlen2 : heap.cells.val.length + 2 < Usize.max := hroom.len 2 (by omega)
  have h1 := element_grow heap v k x ts hwf hlen2 hx hts hk hSe
  rw [he1] at h1
  obtain ⟨hg1, ht1, hgr1⟩ := (spec_ok _).1 h1
  simp only at hg1 ht1 hgr1
  have hroom1 : heap1.cells.val.length + 2 ≤ Usize.max := by
    have := hg1.2.2.1
    have := hroom.1
    omega
  have h2 : eval.reads.element_place heap1 operator frame t i expr ⦃ r =>
      Grow nodes S 0 heap1 r.2 ⦄ := by
    unfold eval.reads.element_place
    step with frame_extend_growS heap1 frame operator t i Φ op ts[k.val] (k.val + 1) hg1.2.1 hprog
      hroom1 (frameMono hg1.1 hΦ) hop ht1 ⟨hi, by unfold nameLimit; omega⟩ hSf as
      ⟨f, h2', hg, hfr, hgr⟩
    exact hgr
  rw [he2] at h2
  have h3 := (spec_ok _).1 h2
  simp only at h3
  exact grow_trans hgr1 h3

/-- The loop of `any` and `all` (`junction_stop_loop`), from the element `k`: it adds no cell
besides the elements and their frames. -/
theorem jstop_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (place : eval.outcome.Place) (list : eval.steps_lists.ListAt) (body : eval.steps_lists.Body)
    (absorbing : Bool) (Φ : Frame) (op ce : Expr) (x : Value) (ts : List Ir.Thunk)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val op)
    (hce : ExprRep ctx.program.exprs.nodes.val body.expr.val ce)
    (hx : ValueRep ctx.program.exprs.nodes.val heap list.v.val x) (hts : x.asList? = some ts)
    (hn : list.n.val = ts.length) (h30 : ts.length ≤ 2 ^ 30) {S : List SObj}
    (hSe : ∀ y ∈ GrowObjs.elems ts, y ∈ S)
    (hSf : ∀ Φ' ∈ GrowObjs.extFrames op Φ ts, SObj.frame Φ' ∈ S) :
    ∀ (m : Nat) (k : Usize), ts.length - k.val = m → k.val ≤ ts.length →
      eval.steps_lists.junction_stop_loop heap memo place list body absorbing k ⦃ r =>
        Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := lc_parts hE
  have hroom := listRoom_of_env hE
  intro m
  induction m with
  | zero =>
    intro k hm hkle
    have hnk : ¬ k < list.n := by scalar_tac
    have hl : eval.steps_lists.junction_stop_loop heap memo place list body absorbing k =
        ok (.Ok list.n, heap) := by
      unfold eval.steps_lists.junction_stop_loop
      apply lc_loop_done
      unfold eval.steps_lists.junction_stop_loop.body
      simp only [hnk, ↓reduceIte]
    rw [hl]
    exact (spec_ok _).mpr (grow_refl _ _ _)
  | succ m ih =>
    intro k hm hkle
    have hk : k.val < ts.length := by omega
    have hkn : k < list.n := by scalar_tac
    obtain ⟨t, heap1, i, q, heap2, he1, hri, hi, he2, hg, hqr, hm2, hsame⟩ :=
      lb_elem_place heap memo es place list.v k body.expr Φ op ce x ts hmemo hwf hprog hroom hΦ
        hop hce hx hts h30 hk
    obtain ⟨og, hrg, hog⟩ := spec_imp_exists (s1_get_spec hg.2.1 hprog hm2 hqr)
    have hbody : eval.steps_lists.junction_stop_loop.body memo place list body absorbing heap k =
        (do
          let o ← eval.reads.get memo q
          match o with
          | none => ok (done (core.result.Result.Err (q, k), heap2))
          | some o1 =>
            let b ← eval.outcomes.is_bool heap2 absorbing o1
            if b then ok (done (core.result.Result.Ok i, heap2)) else ok (cont (heap2, i))) := by
      unfold eval.steps_lists.junction_stop_loop.body
      simp only [hkn, ↓reduceIte, he1, hri, he2, Std.bind_ok, uncurry]
      rfl
    rw [hrg, Std.bind_ok] at hbody
    cases hM : Memo.ofEntries es ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ with
    | none =>
      rw [hM] at hog
      cases og with
      | some o1 => exact hog.elim
      | none =>
        have hl : eval.steps_lists.junction_stop_loop heap memo place list body absorbing k =
            ok (.Err (q, k), heap2) := by
          unfold eval.steps_lists.junction_stop_loop
          exact lc_loop_done hbody
        rw [hl]
        refine (spec_ok _).mpr ?_
        exact elem_place_growS heap list.v k place.expr place.frame body.expr x ts Φ op hwf hprog
          hroom hΦ hop hx hts hk h30 hSe (hSf _ (extFrames_mem hk)) he1 hi he2
    | some o0 =>
      rw [hM] at hog
      obtain ⟨-, hh2, -⟩ := hsame (by rw [hM]; simp)
      subst hh2
      cases og with
      | none => exact hog.elim
      | some o1 =>
        have hb := s1_is_bool heap2 hog absorbing
        simp only [hb, Std.bind_ok] at hbody
        by_cases hd : o0.IsBool absorbing = true
        · simp only [hd, ↓reduceIte] at hbody
          have hl : eval.steps_lists.junction_stop_loop heap2 memo place list body absorbing k =
              ok (.Ok i, heap2) := by
            unfold eval.steps_lists.junction_stop_loop
            exact lc_loop_done hbody
          rw [hl]
          exact (spec_ok _).mpr (grow_refl _ _ _)
        · simp only [hd] at hbody
          have hl : eval.steps_lists.junction_stop_loop heap2 memo place list body absorbing k =
              eval.steps_lists.junction_stop_loop heap2 memo place list body absorbing i := by
            unfold eval.steps_lists.junction_stop_loop
            exact lc_loop_cont hbody
          rw [hl]
          exact ih i (by omega) (by omega)

/-- The rule of `any` and `all` adds no cell besides the elements of the list, their frames and the
objects of its outcome. -/
theorem quant_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (place : eval.outcome.Place) (l cond : Usize) (b : Bool) (Φ : Frame) (op le ce : Expr)
    (hq : QOp b op le ce)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hl : ExprRep ctx.program.exprs.nodes.val l.val le)
    (hc : ExprRep ctx.program.exprs.nodes.val cond.val ce)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val op) {S : List SObj}
    (hSe : ∀ y ∈ GrowObjs.elems (GrowObjs.listOf (Memo.ofEntries es) Φ le), y ∈ S)
    (hSf : ∀ Φ' ∈ GrowObjs.extFrames op Φ (GrowObjs.listOf (Memo.ofEntries es) Φ le),
      SObj.frame Φ' ∈ S)
    (hSo : ∀ y ∈ stepObjs c (Memo.ofEntries es) ⟨Φ, op⟩, y ∈ S) :
    ∀ s heap', eval.steps_lists.step_quantifier heap memo place { l, expr := cond } b 0#usize =
      .ok (s, heap') → Grow ctx.program.exprs.nodes.val S 0 heap heap' := by
  intro s heap' hstep
  obtain ⟨hmemo, hwf, hprog⟩ := lc_parts hE
  have hroom := listRoom_of_env hE
  have hlo := list_operand_spec heap memo es place.frame l Φ le hmemo hwf hprog hΦ hl hroom
  rcases hlo with ⟨v, hv, hn, e, he⟩ | hlo
  · unfold eval.steps_lists.step_quantifier at hstep
    rw [he] at hstep
    exact absurd hstep (by simp)
  refine spec_at (P := fun r => Grow ctx.program.exprs.nodes.val S 0 heap r.2) ?_ hstep
  unfold eval.steps_lists.step_quantifier
  obtain ⟨⟨lr, heap1⟩, hr, hr2, hmatch⟩ := spec_imp_exists hlo
  simp only at hr2
  subst heap1
  simp only [hr, Std.bind_ok, uncurry]
  cases lr with
  | Need p => exact (spec_ok _).mpr (grow_refl _ _ _)
  | Pass p o =>
    obtain ⟨rv, hrv, -⟩ := spec_imp_exists (lc_one_read_spec p)
    simp only [hrv, Std.bind_ok]
    exact (spec_ok _).mpr (grow_refl _ _ _)
  | Elements p v n =>
    cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
    | none => rw [hm] at hmatch; exact hmatch.elim
    | some om =>
      cases om with
      | violation ss hs => rw [hm] at hmatch; exact hmatch.elim
      | val x =>
        rw [hm] at hmatch
        obtain ⟨hpp, hx, ts, hts, hn, h30⟩ := hmatch
        have hlist : GrowObjs.listOf (Memo.ofEntries es) Φ le = ts := by
          rw [listOf_of hm, asTs_of hts]
        rw [hlist] at hSe hSf
        have hloop := quant_loop hE place { v, n } { l, expr := cond } b Φ op ce x ts hΦ hop hc
          hx hts hn h30 ts.length 0#usize (by simp) (by simp)
        have hgl := jstop_grow hE place { v, n } { l, expr := cond } b Φ op ce x ts hΦ hop hc
          hx hts hn h30 hSe hSf ts.length 0#usize (by simp) (by simp)
        obtain ⟨⟨r, heap2⟩, hrj, hjp⟩ := spec_imp_exists hloop
        have hgr2 : Grow ctx.program.exprs.nodes.val S 0 heap heap2 := by
          rw [hrj] at hgl
          have h3 := (spec_ok _).1 hgl
          exact h3
        simp only [hrj, Std.bind_ok, uncurry]
        have h0 : (0#usize).val = 0 := rfl
        simp only [h0, List.drop_zero, Nat.zero_add] at hjp
        cases r with
        | Err qk =>
          obtain ⟨q, k⟩ := qk
          simp only []
          exact (spec_ok _).mpr hgr2
        | Ok stop =>
          simp only []
          cases hsc : quantScan (Memo.ofEntries es) b op Φ ce 1 ts with
          | need q0 => rw [hsc] at hjp; exact hjp.elim
          | done rs os =>
            rw [hsc] at hjp
            obtain ⟨hh, hstop⟩ := hjp
            simp only at hh hstop
            subst heap2
            obtain ⟨hrs, hgets⟩ := quantScan_done_places ts 1 rs os hsc
            rw [← elementPlaces_eq] at hrs
            have hlen := quantScan_len ts 1 rs os hsc
            have hall : ∀ j (hj : j < ts.length), j < stop.val →
                Memo.ofEntries es ⟨Φ.extend op ts[j] (j + 1), ce⟩ ≠ none := by
              intro j hj hjs
              apply s1_gets_mem hgets
              rw [hrs]
              have hjl : j < ((elementPlaces op Φ ts ce).take rs.length).length := by
                rw [List.length_take, lb_elementPlaces_length]; omega
              have := List.getElem_mem hjl
              rw [List.getElem_take] at this
              have hg := lb_elementPlaces_get op Φ ts ce j hj
              rw [List.getElem?_eq_getElem (by rw [lb_elementPlaces_length]; exact hj)] at hg
              rw [Option.some.inj hg] at this
              exact this
            obtain ⟨⟨⟨tsr, rds, ods⟩, heap3⟩, hre, hpost⟩ := spec_imp_exists
              (lb_element_reads_spec heap memo es place v stop cond Φ op ce x ts hmemo hwf hprog
                hroom hΦ hop hc hx hts (by omega) h30 hall)
            obtain ⟨hh3, -, hrds, os', hods, hgets'⟩ := hpost
            subst heap3
            have hrs' : (elementPlaces op Φ ts ce).take stop.val = rs := by
              rw [hstop, Nat.zero_add]; exact hrs.symm
            rw [hrs'] at hrds hgets'
            have hos : os' = os := s1_gets_fun hgets' hgets
            subst os'
            simp only [hre, Std.bind_ok, uncurry]
            obtain ⟨rv, hrv, hrv'⟩ := spec_imp_exists (lc_one_read_spec p)
            simp only [hrv, Std.bind_ok]
            have hreadsP : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap)
                rv.val [(⟨Φ, le⟩ : Place)] := by
              rw [hrv']; exact .cons hpp .nil
            have hcap : rv.val.length + rds.val.length ≤ Usize.max := by
              have h1 := hroom.1
              have h2 := hrds.length_eq
              have h3 := quantScan_len ts 1 rs os hsc
              have h4 := hreadsP.length_eq
              simp only [List.length_singleton] at h2 h4
              omega
            have hloop2 : eval.steps_lists.step_quantifier_loop rds rv 0#usize ⦃ r =>
                r.val = rv.val ++ rds.val ⦄ := by
              unfold eval.steps_lists.step_quantifier_loop
              exact lcPushBody_loop_spec rds rv.val rv 0#usize (by simp) hcap (by simp)
            obtain ⟨reads1, hl1, -⟩ := spec_imp_exists hloop2
            have penv := lc_pureEnv hE
            obtain ⟨o, heap3, hj, -⟩ := pure_junction_room ctx heap c b
              (alloc.vec.Vec.deref ods) ([] ++ os) penv penv.2.2.2.2.1
              (by rw [deref_val]; exact hods)
            simp only [hl1, hj, Std.bind_ok]
            refine (spec_ok _).mpr ?_
            refine junction_grow ctx heap c Φ b (alloc.vec.Vec.deref ods) ([] ++ os) penv
              penv.2.2.2.2.1 (by rw [deref_val]; exact hods) o heap3 hj S fun y hy => hSo y ?_
            cases hjo : Ir.junction b ([] ++ os) with
            | none => rw [hjo] at hy; simp [optObjs] at hy
            | some o1 =>
              rw [hjo] at hy
              have hjn' : junction b os = some o1 := by simpa using hjo
              rw [stepObjs_of_step (quant_step_mk hq hm hts (quantScan_gets ts 1 rs os hsc) hjn')]
              exact hy

/-- **`StepRefinesGrow.anyAll`**: `any` and `all` add no cell besides the elements of the list,
their frames and the objects of their outcome. -/
theorem stepGrow_anyAll : StepRefinesGrow.anyAll := by
  rintro ctx heap c L memo es place ⟨Φ, e⟩ henv ⟨hΦ, hop⟩ hfam - - - s heap' hstep S hS
  simp only at hΦ hop
  cases e <;> simp only [Fam.anyAll] at hfam
  case any le ce =>
    have hop' := hop
    cases hop
    rename_i a b hn hle hce
    rw [step_eq_any hn] at hstep
    have hin : ∀ y ∈ GrowObjs.anyAll (Memo.ofEntries es) ⟨Φ, .any le ce⟩, y ∈ S :=
      fun y hy => hS y (List.mem_append_left _ hy)
    simp only [GrowObjs.anyAll] at hin
    exact quant_grow henv place a b true Φ (.any le ce) le ce (Or.inl ⟨rfl, rfl⟩) hΦ hle hce hop'
      (fun y hy => hin y (List.mem_append_left _ hy))
      (fun Φ' h => hin _ (List.mem_append_right _ (List.mem_map.mpr ⟨Φ', h, rfl⟩)))
      (fun y hy => hS y (List.mem_append_right _ hy)) s heap' hstep
  case all le ce =>
    have hop' := hop
    cases hop
    rename_i a b hn hle hce
    rw [step_eq_all hn] at hstep
    have hin : ∀ y ∈ GrowObjs.anyAll (Memo.ofEntries es) ⟨Φ, .all le ce⟩, y ∈ S :=
      fun y hy => hS y (List.mem_append_left _ hy)
    simp only [GrowObjs.anyAll] at hin
    exact quant_grow henv place a b false Φ (.all le ce) le ce (Or.inr ⟨rfl, rfl⟩) hΦ hle hce hop'
      (fun y hy => hin y (List.mem_append_left _ hy))
      (fun Φ' h => hin _ (List.mem_append_right _ (List.mem_map.mpr ⟨Φ', h, rfl⟩)))
      (fun y hy => hS y (List.mem_append_right _ hy)) s heap' hstep

end Lemma.Link
