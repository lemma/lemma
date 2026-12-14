module
public import Proofs.Steps.ListsDispatch

/-! Package S3: the rule of `map`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir


theorem step_map_loop_spec {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (frame operator body v n : Usize) (x : Value) (ts : List Ir.Thunk) (op be : Expr) (Φ : Frame)
    (hprog : WfExprs nodes)
    (hlen : heap0.cells.val.length + 4 * ts.length < Usize.max)
    (hnl : ts.length < nameLimit)
    (hΦ : FrameRep nodes heap0 frame.val Φ) (hop : ExprRep nodes operator.val op)
    (hbody : ExprRep nodes body.val be)
    (hx : ValueRep nodes heap0 v.val x) (hts : x.asList? = some ts)
    (hn : n.val = ts.length)
    (heap : eval.heap.Heap) (thunks : alloc.vec.Vec Usize) (j : Usize)
    (hj : j.val ≤ ts.length) (hg : Grew nodes heap0 heap (4 * j.val))
    (hth : List.Forall₂ (ThunkRep nodes heap) (ids thunks)
      ((ts.mapIdx fun k t => Ir.Thunk.pending be (Φ.extend op t (k + 1))).take j.val)) :
    eval.steps_lists.step_map_loop heap frame operator body v n thunks j ⦃ r =>
      Grew nodes heap0 r.1 (4 * ts.length) ∧
      List.Forall₂ (ThunkRep nodes r.1) (ids r.2)
        (ts.mapIdx fun k t => Ir.Thunk.pending be (Φ.extend op t (k + 1))) ⦄ := by
  unfold eval.steps_lists.step_map_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) =>
      ts.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ ts.length ∧ Grew nodes heap0 q.1 (4 * q.2.2.val) ∧
      List.Forall₂ (ThunkRep nodes q.1) (ids q.2.1)
        ((ts.mapIdx fun k t => Ir.Thunk.pending be (Φ.extend op t (k + 1))).take q.2.2.val))
  · rintro ⟨hp, c, k⟩ ⟨hk, hgp, hc⟩
    simp only at hk hgp hc ⊢
    unfold eval.steps_lists.step_map_loop.body
    split_ifs with hlt
    · have hlt' : k.val < ts.length := by
        have : k.val < n.val := by scalar_tac
        omega
      have hxp : ValueRep nodes hp v.val x := repMono hgp.1 hx
      have hl1 : hp.cells.val.length + 2 < Usize.max := by have := hgp.2.2.1; omega
      step with element_spec hp v k x ts hgp.2.1 hl1 hxp hts hlt' as ⟨t, h1, hg1, hT⟩
      step as ⟨k', hk'⟩
      have hΦ' := frameMono (HeapSpec.heapExtends_trans hgp.1 hg1.1) hΦ
      have hl2 : h1.cells.val.length + 2 ≤ Usize.max := by
        have := hg1.2.2.1; have := hgp.2.2.1; omega
      have hfe := frame_extend_spec h1 frame operator t k' Φ op ts[k.val] (k.val + 1)
        hg1.2.1 hprog hl2 hΦ' hop hT ⟨hk', by show k.val + 1 < 4294967296; unfold nameLimit at hnl; omega⟩
      step with hfe as ⟨f, h2, hg2, hfr⟩
      have hl3 : h2.cells.val.length + 2 ≤ Usize.max := by
        have := hg2.2.2.1; have := hg1.2.2.1; have := hgp.2.2.1; omega
      have hpd := thunk_pending_spec h2 body f be (Φ.extend op ts[k.val] (k.val + 1)) hg2.2.1 hprog
        hl3 hbody hfr
      step with hpd as ⟨i5, h3, hg3, hpt⟩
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
      refine ⟨by rw [← this]; exact hgp, ?_⟩
      rw [this, List.take_of_length_le (by simp [List.length_mapIdx])] at hc
      exact hc
  · exact ⟨hj, hg, hth⟩

theorem one_place_spec (p : eval.outcome.Place) :
    eval.copies.one_place p ⦃ r => r.val = [p] ⦄ := by
  unfold eval.copies.one_place alloc.vec.Vec.with_capacity
  step*

theorem one_read_spec (p : eval.outcome.Place) :
    eval.steps_lists.one_read p ⦃ r => r.val = [p] ⦄ := by
  unfold eval.steps_lists.one_read
  exact one_place_spec p

/-- The initial map lookup returns its operand and exactly the original heap. -/
theorem step_map_empty_memo {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap}
    {memo : eval.outcome.Memo} {place : eval.outcome.Place} {a b : Usize} {s : eval.outcome.Stepped}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Map a b))
    (hm : MemoEntriesRep ctx.program.exprs.nodes.val heap memo [])
    (hs : eval.steps.step ctx heap memo place 0#usize = .ok (s, heap')) : heap' = heap := by
  obtain ⟨idx, hi, hfind⟩ := spec_imp_exists (MemoSpec.index_of_spec memo
    { frame := place.frame, expr := a } hm.2)
  have he := List.forall₂_nil_right_iff.mp hm.1
  cases idx with
  | none =>
    rw [step_eq_map hn] at hs
    simp [eval.steps_lists.step_map, eval.steps_lists.list_operand, eval.reads.get, hi,
      core.option.Option.map] at hs
    exact hs.2.symm
  | some i =>
    obtain ⟨e, he', -⟩ := hfind
    simp [he] at he'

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
  unfold eval.steps_lists.step_map
  rcases hlo with ⟨v, hv, hn, e, he⟩ | hlo
  · left
    exact ⟨v, hv, hn, e, by simp [he]⟩
  · right
    obtain ⟨⟨lr, heap1⟩, hr, hh1, hmatch⟩ := spec_imp_exists hlo
    have hh1' : heap1 = heap := hh1
    subst hh1'
    simp only [hr, Std.bind_ok]
    have hg0 : Grew nodes heap1 heap1 0 := Grew.refl hwf
    cases lr with
    | Need p =>
      cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
      | none =>
        rw [hm] at hmatch
        exact (spec_ok _).mpr ⟨hg0, hmatch⟩
      | some om => rw [hm] at hmatch; cases om <;> exact hmatch.elim
    | Pass p o =>
      step with one_read_spec p as ⟨v, hv⟩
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
            have := hroom.1
            have : 4 * ts'.length ≤ 2 ^ 32 := by omega
            omega
          have hloop := step_map_loop_spec heap1 place.frame place.expr b v n x ts' (.map le be) be Φ
            hprog hlen1 (by unfold nameLimit; omega) hΦ hop hbe hvx hx' hn heap1
            (alloc.vec.Vec.new Usize) 0#usize (by simp) ((Grew.refl hwf).mono (by simp))
            (by simp [ids])
          step with hloop as ⟨heap2, thunks, hg2, hth⟩
          step with one_read_spec p as ⟨v1, hv1⟩
          have hl2 : heap2.cells.val.length + 2 ≤ Usize.max := by
            have := hroom.1; have := hg2.2.2.1
            have : 4 * ts'.length ≤ 2 ^ 32 := by omega
            omega
          have hlt2 := hth.length_eq
          simp only [ids, List.length_map, List.length_mapIdx] at hlt2
          have hl30 : thunks.val.length ≤ 2 ^ 30 := by omega
          have hvl := value_list_spec heap2 thunks _ hg2.2.1 hl2 hl30 hth
          step with hvl as ⟨i, heap3, hg3, hvr⟩
          have hg4 : Grew nodes heap1 heap3 (4 * ((x.asList?).getD []).length + 1) := by
            rw [hx']
            have := (hg2.trans hg3).mono (k := 4 * ts'.length + 1)
              (l := 4 * ts'.length + 1) (by omega)
            exact this
          refine ⟨hg4, ts', hx', ?_, .val hvr⟩
          have hv' : v1.val = [p] := hv1
          rw [hv']
          exact .cons (placeMono (HeapSpec.heapExtends_trans hg2.1 hg3.1) hpp) .nil


/-- The memo, the heap and the table of a rule's environment. -/
theorem stepEnv_parts {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es) :
    MemoReads ctx.program.exprs.nodes.val heap memo es ∧
    WfHeap ctx.program.exprs.nodes.val heap ∧ WfExprs ctx.program.exprs.nodes.val :=
  ⟨hE.memoReads, hE.2.1.2.2.1, hE.2.1.1.1⟩

/-- A rule that returns `ok` ends in a heap that extends the heap, with the result of the rule. -/
theorem stepAt_map : StepRefines.map := by
  rintro ctx heap c L memo es place π hE hpl hfam - - -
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
