module
public import Generated.Funs
public import Proofs.Steps.ListsDispatch
public import Proofs.CommonRust

/-! The rule of `map`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir


abbrev directMap := plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsMapBuffer

theorem step_map_loop_spec {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (frame operator body v n : Usize) (x : Value) (ts : List Ir.Thunk) (op be : Expr) (Φ : Frame)
    (hprog : WfExprs nodes)
    (hlen : heap0.cells.val.length + 4 * ts.length < Usize.max)
    (hΦ : FrameRep nodes heap0 frame.val Φ) (hop : ExprRep nodes operator.val op)
    (hbody : ExprRep nodes body.val be)
    (hx : ValueRep nodes heap0 v.val x) (hts : x.asList? = some ts)
    (hn : n.val = ts.length)
    (heap : eval.heap.Heap) (thunks : alloc.vec.Vec Usize) (j : Usize)
    (hj : j.val ≤ ts.length) (hg : Grew nodes heap0 heap (4 * j.val))
    (hth : List.Forall₂ (ThunkRep nodes heap) (ids thunks)
      ((ts.mapIdx fun k t => Ir.Thunk.pending be (Φ.extend op t (k + 1))).take j.val)) :
    eval.steps_lists.map_items_loop directMap heap ⟨frame,operator⟩ body v n thunks () j ⦃ r =>
      ∃ dst items, r = (.Ok items, dst, ()) ∧ Grew nodes heap0 dst (4 * ts.length) ∧
      List.Forall₂ (ThunkRep nodes dst) (ids items)
        (ts.mapIdx fun k t => Ir.Thunk.pending be (Φ.extend op t (k + 1))) ⦄ := by
  unfold eval.steps_lists.map_items_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × plan.occurrences.Direct × Usize) =>
      ts.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ ts.length ∧ Grew nodes heap0 q.1 (4 * q.2.2.2.val) ∧
      List.Forall₂ (ThunkRep nodes q.1) (ids q.2.1)
        ((ts.mapIdx fun k t => Ir.Thunk.pending be (Φ.extend op t (k + 1))).take q.2.2.2.val))
  · rintro ⟨hp, c, host, k⟩ ⟨hk, hgp, hc⟩
    simp only at hk hgp hc ⊢
    unfold eval.steps_lists.map_items_loop.body
    split_ifs with hlt
    · have eq : k.val = ts.length := by scalar_tac
      rw [eq, List.take_of_length_le (by simp [List.length_mapIdx])] at hc
      rw [eq] at hgp
      exact (spec_ok _).mpr ⟨_,_,rfl,hgp,hc⟩
    · have hlt' : k.val < ts.length := by
        have : k.val < n.val := by scalar_tac
        omega
      have hxp : ValueRep nodes hp v.val x := Lemma.Link.HeapSpec.heapExtends_value hgp.1 hx
      have hl1 : hp.cells.val.length + 2 < Usize.max := by have := hgp.2.2.1; omega
      obtain ⟨⟨t,h1⟩,pick,hg1,hT⟩ := spec_imp_exists (element_spec hp v k x ts hgp.2.1
        hl1 hxp hts hlt')
      dsimp only at hg1
      simp only [direct_element pick,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨k', hk'⟩
      have hΦ' := Lemma.Link.HeapSpec.heapExtends_frame (HeapSpec.heapExtends_trans hgp.1 hg1.1) hΦ
      have hl2 : h1.cells.val.length + 2 ≤ Usize.max := by
        have := hg1.2.2.1; have := hgp.2.2.1; omega
      have hfe := frame_extend_spec h1 frame operator t k' Φ op ts[k.val] (k.val + 1)
        hg1.2.1 hprog hl2 hΦ' hop hT (hk' ▸ WordRep.of_val k')
      obtain ⟨⟨f,h2⟩,runbind,hg2, hfr⟩ := spec_imp_exists hfe
      dsimp only at hg2
      simp only [plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsMapBuffer.bind,runbind,
        uncurry,bind_ok]
      have hl3 : h2.cells.val.length + 2 ≤ Usize.max := by
        have := hg2.2.2.1; have := hg1.2.2.1; have := hgp.2.2.1; omega
      have hpd := thunk_pending_spec h2 body f be (Φ.extend op ts[k.val] (k.val + 1)) hg2.2.1 hprog
        hl3 hbody hfr
      obtain ⟨⟨i5,h3⟩,runpending,hg3, hpt⟩ := spec_imp_exists hpd
      simp only [plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer.pending,runpending,
        uncurry,bind_ok]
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
      refine ⟨by omega, hg4, ?_, by omega⟩
      have hmono := Lemma.Link.HeapSpec.heapExtends_thunks (h' := h3)
        (HeapSpec.heapExtends_trans hg1.1 (HeapSpec.heapExtends_trans hg2.1 hg3.1)) hc
      have hs := Lemma.Ir.AbsStep.f2_append_one hmono hpt
      have hids : ids c' = ids c ++ [i5.val] := by simp [ids, hc']
      have hkts : k.val < ts.length := hlt'
      have hL : (ts.mapIdx fun k t => Ir.Thunk.pending be (Φ.extend op t (k + 1)))[k.val]? =
          some (.pending be (Φ.extend op ts[k.val] (k.val + 1))) := by
        simp [List.getElem?_mapIdx, List.getElem?_eq_getElem hkts]
      rw [hids, hk', List.take_add_one, hL]
      simpa using hs
  · exact ⟨hj, hg, hth⟩

theorem direct_one_read (p : eval.outcome.Place) :
    ∃ rs : alloc.vec.Vec eval.outcome.Place, eval.steps_lists.try_one_read
      directMap.planpremisesTableBufferSelfPlaceInst p () = ok (.Ok rs,()) ∧ rs.val = [p] := by
  simp only [eval.steps_lists.try_one_read,plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨rs,hr,eq⟩ := spec_imp_exists (lb_one_read p)
  unfold eval.steps_lists.one_read eval.copies.one_place alloc.vec.Vec.with_capacity at hr
  exact ⟨rs,by simp [hr],eq⟩

theorem step_map_char {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (a b : Usize)
    (Φ : Frame) (le be : Expr) (hmemo : MemoReads nodes heap memo es)
    (hwf : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hΦ : FrameRep nodes heap place.frame.val Φ) (hle : ExprRep nodes a.val le)
    (hbe : ExprRep nodes b.val be) (hop : ExprRep nodes place.expr.val (.map le be))
    (hroom : ListRoom heap) :
    (∃ v, Memo.ofEntries es ⟨Φ, le⟩ = some (.val v) ∧ v.asList? = none ∧
      ∃ e, eval.steps_lists.step_map heap memo place a b = .fail e) ∨
    eval.steps_lists.step_map heap memo place a b ⦃ r =>
      Grew nodes heap r.2 (match Memo.ofEntries es ⟨Φ, le⟩ with
        | some (.val v) => 4 * ((v.asList?).getD []).length + 1 | _ => 0) ∧
      match Memo.ofEntries es ⟨Φ, le⟩, r.1 with
      | none, .Need p _ => PlaceRep nodes r.2 p ⟨Φ, le⟩
      | some (.violation ss hs), .Done rs o =>
        DoneRep nodes r.2 rs o [⟨Φ, le⟩] (.violation ss hs)
      | some (.val v), .Done rs o => ∃ ts, v.asList? = some ts ∧
        DoneRep nodes r.2 rs o [⟨Φ, le⟩]
          (.val (.list (ts.mapIdx fun j t => Ir.Thunk.pending be (Φ.extend (.map le be) t (j + 1)))))
      | _, _ => False ⦄ := by
  have hlo := list_operand_spec heap memo es place.frame a Φ le hmemo hwf hprog hΦ hle hroom
  unfold eval.steps_lists.step_map eval.steps_lists.try_step_map
  rcases hlo with ⟨v, hv, hn, e, he⟩ | hlo
  · left
    exact ⟨v, hv, hn, e, by simp [he]⟩
  · right
    obtain ⟨⟨lr, heap1⟩, hr, hh1, hmatch⟩ := spec_imp_exists hlo
    have hh1' : heap1 = heap := hh1
    subst hh1'
    simp only [hr, Std.bind_ok,uncurry]
    have hg0 : Grew nodes heap1 heap1 0 := Grew.refl hwf
    cases lr with
    | Need p =>
      cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
      | none =>
        rw [hm] at hmatch
        simp only [uncurry,bind_ok,spec_ok]
        exact ⟨hg0,hmatch⟩
      | some om => rw [hm] at hmatch; cases om <;> exact hmatch.elim
    | Pass p o =>
      obtain ⟨v,run,hv⟩ := direct_one_read p
      simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
      cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
      | none => rw [hm] at hmatch; exact hmatch.elim
      | some om =>
        cases om with
        | val x => rw [hm] at hmatch; exact hmatch.elim
        | violation ss hs =>
          rw [hm] at hmatch
          have hv' : v.val = [p] := hv
          exact ⟨hg0, by rw [hv']; exact .cons hmatch.1 .nil, hmatch.2⟩
    | Elements p v n =>
      cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
      | none => rw [hm] at hmatch; exact hmatch.elim
      | some om =>
        cases om with
        | violation ss hs => rw [hm] at hmatch; exact hmatch.elim
        | val x =>
          rw [hm] at hmatch
          obtain ⟨hpp, hvx, ts', hx', hn, hlts⟩ := hmatch
          have hlen1 : heap1.cells.val.length + 4 * ts'.length < Usize.max := by
            have := hroom.traversal hvx hx'
            omega
          have hloop := step_map_loop_spec heap1 place.frame place.expr b v n x ts' (.map le be) be Φ
            hprog hlen1 hΦ hop hbe hvx hx' hn heap1
            (alloc.vec.Vec.new Usize) 0#usize (by simp) ((Grew.refl hwf).mono (by simp))
            (by simp [ids])
          obtain ⟨_,loopRun,heap2,thunks,rfl,hg2,hth⟩ := spec_imp_exists hloop
          obtain ⟨v1,run,hv1⟩ := direct_one_read p
          have hl2 : heap2.cells.val.length + 2 ≤ Usize.max := by
            have := hroom.traversal hvx hx'; have := hg2.2.2.1
            omega
          have hlt2 := hth.length_eq
          simp only [ids, List.length_map, List.length_mapIdx] at hlt2
          have hl30 : thunks.val.length ≤ stepRoom := by omega
          have hvl := value_list_spec heap2 thunks _ hg2.2.1 hl2 hl30 hth
          unfold eval.cells.value_list at hvl
          obtain ⟨⟨i,heap3⟩,value,hg3,hvr⟩ := spec_imp_exists hvl
          simp only [run,eval.steps_lists.map_items,
            plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
            plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer.list,loopRun,
            core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry,value,spec_ok]
          have hg4 : Grew nodes heap1 heap3 (4 * ((x.asList?).getD []).length + 1) := by
            rw [hx']
            have := (hg2.trans hg3).mono (k := 4 * ts'.length + 1)
              (l := 4 * ts'.length + 1) (by omega)
            exact this
          refine ⟨hg4, ts', hx', ?_, .val hvr⟩
          have hv' : v1.val = [p] := hv1
          rw [hv']
          exact .cons (Lemma.Link.HeapSpec.heapExtends_place (HeapSpec.heapExtends_trans hg2.1 hg3.1) hpp) .nil


/-- The memo, the heap and the table of a rule's environment. -/
theorem stepEnv_parts {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es) :
    MemoReads ctx.program.exprs.nodes.val heap memo es ∧
    WfHeap ctx.program.exprs.nodes.val heap ∧ WfExprs ctx.program.exprs.nodes.val :=
  ⟨hE.memoReads, hE.2.1.2.2.1, hE.2.1.1.1⟩

/-- A rule that returns `ok` ends in a heap that extends the heap, with the result of the rule. -/
theorem stepAt_map : StepRefines.map := by
  rintro ctx heap c memo es place π hE hpl hfam - - -
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  obtain ⟨Φ, e⟩ := π
  cases e <;> simp only [Fam.map] at hfam
  rename_i le be
  have hop := hpl.2
  simp only at hop
  cases hop
  rename_i a b hn hle hbe
  have hΦ := hpl.1
  simp only at hΦ
  have hch := step_map_char heap memo es place a b Φ le be hmemo hwf hprog hΦ hle hbe hpl.2
    (listRoom_of_env hE)
  rw [step_eq_map hn]
  constructor
  · intro s heap' hok
    rcases hch with ⟨v, hv, hnone, e', he⟩ | hspec
    · rw [he] at hok; simp at hok
    · obtain ⟨r, hr, hg, hpost⟩ := spec_imp_exists hspec
      rw [hr] at hok
      have hrr : r = (s, heap') := by simpa using hok
      subst hrr
      have hsm : CellsSmall heap := hE.2.2.2.2.2.2.2.2
      refine ⟨hg.1, hg.2.1, hg.2.2.2 hsm, ?_⟩
      cases s with
      | Done rs o =>
        cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
        | none => rw [hm] at hpost; exact hpost.elim
        | some om =>
          cases om with
          | violation ss hs =>
            rw [hm] at hpost hg
            refine ⟨⟨_, _, hpost⟩, ?_⟩
            intro rs' o' hd
            have e1 := placesFun hd.1 hpost.1
            have e2 := outcomeFun hd.2 hpost.2
            subst e1; subst e2
            have h0 : heap'.cells.val.length ≤ heap.cells.val.length := hg.2.2.1
            exact ⟨Step.mapNone hm (by simp [Outcome.NoValue]), by simp [Outcome.listLen]; omega⟩
          | val v =>
            rw [hm] at hpost hg
            obtain ⟨ts, hts, hd0⟩ := hpost
            refine ⟨⟨_, _, hd0⟩, ?_⟩
            intro rs' o' hd
            have e1 := placesFun hd.1 hd0.1
            have e2 := outcomeFun hd.2 hd0.2
            subst e1; subst e2
            have h0 : heap'.cells.val.length ≤ heap.cells.val.length + (4 * ts.length + 1) := by
              have h := hg.2.2.1
              simp only [hts] at h
              exact h
            exact ⟨Step.map hm hts, by simp [Outcome.listLen, List.length_mapIdx]; omega⟩
      | Need q =>
        cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
        | none =>
          rw [hm] at hpost hg
          have h0 : heap'.cells.val.length ≤ heap.cells.val.length := hg.2.2.1
          exact ⟨⟨_, hpost⟩, by omega⟩
        | some om => rw [hm] at hpost; cases om <;> exact hpost.elim
  · intro M' rs' o' hext hstep _
    cases hstep with
    | map hl hv =>
      rcases hch with ⟨v', hv', hnone, e', he⟩ | hspec
      · exfalso
        have h1 := hext _ _ hv'
        rw [hl] at h1
        have h2 := Option.some.inj h1
        cases h2
        rw [hv] at hnone
        cases hnone
      · obtain ⟨⟨s, heap'⟩, hr, hg, hpost⟩ := spec_imp_exists hspec
        constructor
        · intro hall
          have hm : Memo.ofEntries es ⟨Φ, le⟩ ≠ none := hall _ (by simp)
          obtain ⟨o0, hm0⟩ := Option.ne_none_iff_exists'.mp hm
          have h1 := hext _ _ hm0
          rw [hl] at h1
          have h2 := Option.some.inj h1
          subst h2
          cases s with
          | Done rs o =>
            rw [hm0] at hpost
            obtain ⟨ts0, hts0, hd0⟩ := hpost
            rw [hv] at hts0
            have := Option.some.inj hts0
            subst this
            exact ⟨rs, o, heap', hr, hd0⟩
          | Need q => rw [hm0] at hpost; exact hpost.elim
        · intro hnot
          have hm : Memo.ofEntries es ⟨Φ, le⟩ = none := by
            by_contra hne
            exact hnot (by intro r hr; simp at hr; subst hr; exact hne)
          cases s with
          | Done rs o => rw [hm] at hpost; exact hpost.elim
          | Need q k =>
            rw [hm] at hpost
            exact ⟨q, k, heap', _, hr, hpost, [], [], rfl, hm, by simp⟩
    | mapNone hl hn' =>
      rcases hch with ⟨v', hv', hnone, e', he⟩ | hspec
      · exfalso
        have h1 := hext _ _ hv'
        rw [hl] at h1
        have h2 := Option.some.inj h1
        exact hn' v' h2
      · obtain ⟨⟨s, heap'⟩, hr, hg, hpost⟩ := spec_imp_exists hspec
        constructor
        · intro hall
          have hm : Memo.ofEntries es ⟨Φ, le⟩ ≠ none := hall _ (by simp)
          obtain ⟨o0, hm0⟩ := Option.ne_none_iff_exists'.mp hm
          have h1 := hext _ _ hm0
          rw [hl] at h1
          have h2 := Option.some.inj h1
          subst h2
          cases s with
          | Done rs o =>
            cases o' with
            | val x => exact absurd rfl (hn' x)
            | violation ss hs =>
              rw [hm0] at hpost
              exact ⟨rs, o, heap', hr, hpost⟩
          | Need q => rw [hm0] at hpost; cases o' <;> exact hpost.elim
        · intro hnot
          have hm : Memo.ofEntries es ⟨Φ, le⟩ = none := by
            by_contra hne
            exact hnot (by intro r hr; simp at hr; subst hr; exact hne)
          cases s with
          | Done rs o => rw [hm] at hpost; exact hpost.elim
          | Need q k =>
            rw [hm] at hpost
            exact ⟨q, k, heap', _, hr, hpost, [], [], rfl, hm, by simp⟩


end Lemma.Link.Lists
