module
public import Proofs.Steps.GrowLists
public import Proofs.Steps.ListsATop

/-! sl-run-16: the cells of `top` (`StepRefinesGrow.top`), relative to the objects it interns: the
elements of the list that it keeps (`as_list_prefix`, `element`), and the objects of the outcome
(the list, or the raise of `countWhole`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1 Lemma.Link.Lists
open Lemma.Link.RoomLedger (SObj ObjRep)

/-- The loop of `as_list_prefix`, with the objects of taking the elements. -/
theorem as_list_prefix_loop_grow {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (value count n : Usize) (x : Value) (ts : List Ir.Thunk)
    (hlen : heap0.cells.val.length + 2 * ts.length + 2 < Usize.max)
    (hx : ValueRep nodes heap0 value.val x) (hts : x.asList? = some ts)
    (hn : n.val = ts.length) {S : List SObj} (hS : ∀ y ∈ GrowObjs.elems ts, y ∈ S)
    (heap : eval.heap.Heap) (thunks : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ min count.val ts.length) (hg : Grew nodes heap0 heap (2 * i.val))
    (hgr : Grow nodes S 0 heap0 heap)
    (hth : List.Forall₂ (ThunkRep nodes heap) (ids thunks) (ts.take i.val)) :
    eval.cells.as_list_prefix_loop heap value count n thunks i ⦃ r =>
      Grew nodes heap0 r.2 (2 * (min count.val ts.length)) ∧ Grow nodes S 0 heap0 r.2 ∧
      List.Forall₂ (ThunkRep nodes r.2) (ids r.1) (ts.take count.val) ⦄ := by
  unfold eval.cells.as_list_prefix_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) => n.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ min count.val ts.length ∧ Grew nodes heap0 q.1 (2 * q.2.2.val) ∧
      Grow nodes S 0 heap0 q.1 ∧
      List.Forall₂ (ThunkRep nodes q.1) (ids q.2.1) (ts.take q.2.2.val))
  · rintro ⟨hp, c, j⟩ ⟨hj, hgp, hgrp, hc⟩
    simp only at hj hgp hgrp hc ⊢
    unfold eval.cells.as_list_prefix_loop.body
    split_ifs with hlt hlt2
    · have hjn : j.val < n.val := by scalar_tac
      have hjc : j.val < count.val := by scalar_tac
      have hjts : j.val < ts.length := by omega
      have hxp : ValueRep nodes hp value.val x := repMono hgp.1 hx
      have hl1 : hp.cells.val.length + 2 < Usize.max := by have := hgp.2.2.1; omega
      step with element_grow hp value j x ts hgp.2.1 hl1 hxp hts hjts hS as ⟨i1, h1, hg1, ht1, hgr1⟩
      have hl3 : c.val.length < Usize.max := by
        have := hc.length_eq
        simp only [ids, List.length_map, List.length_take] at this
        have := c.property
        omega
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      have hg3 : Grew nodes heap0 h1 (2 * j'.val) := by
        have := (hgp.trans hg1).mono (k := 2 * j.val + 2) (l := 2 * j'.val) (by omega)
        exact this
      refine ⟨by omega, hg3, grow_trans hgrp hgr1, ?_, by omega⟩
      have hmono := thunksMono (h' := h1) hg1.1 hc
      have hs := forall₂_snoc hmono ht1
      have hids : ids c' = ids c ++ [i1.val] := by simp [ids, hc']
      rw [hids, hj', List.take_add_one, List.getElem?_eq_getElem hjts]
      simpa using hs
    · simp only [spec_ok]
      have hjn : j.val < n.val := by scalar_tac
      have hjc : ¬ j.val < count.val := by scalar_tac
      have hjm : j.val = min count.val ts.length := by omega
      refine ⟨?_, hgrp, ?_⟩
      · have := hgp.mono (k := 2 * j.val) (l := 2 * (min count.val ts.length)) (by omega)
        exact this
      · have : ts.take count.val = ts.take j.val := by
          rw [hjm, take_min_length]
        rw [this]; exact hc
    · simp only [spec_ok]
      have hjn : ¬ j.val < n.val := by scalar_tac
      have hjm : j.val = min count.val ts.length := by omega
      refine ⟨?_, hgrp, ?_⟩
      · have := hgp.mono (k := 2 * j.val) (l := 2 * (min count.val ts.length)) (by omega)
        exact this
      · have : ts.take count.val = ts.take j.val := by
          rw [hjm, take_min_length]
        rw [this]; exact hc
  · exact ⟨hi, hg, hgr, hth⟩

/-- **`as_list_prefix` adds no cell besides the objects of taking the elements.** -/
theorem as_list_prefix_grow {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (value count : Usize) (x : Value) (ts : List Ir.Thunk) (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 2 * ts.length + 2 < Usize.max)
    (hx : ValueRep nodes heap value.val x) (hts : x.asList? = some ts) {S : List SObj}
    (hS : ∀ y ∈ GrowObjs.elems ts, y ∈ S) :
    eval.cells.as_list_prefix heap value count ⦃ r =>
      Grew nodes heap r.2 (2 * (min count.val ts.length)) ∧ Grow nodes S 0 heap r.2 ∧
      List.Forall₂ (ThunkRep nodes r.2) (ids r.1) (ts.take count.val) ⦄ := by
  unfold eval.cells.as_list_prefix
  obtain ⟨o, ho, hlm⟩ := spec_imp_exists (list_len_spec heap value x hx)
  rw [ho]
  simp only [Std.bind_ok]
  cases o with
  | none => rw [hts] at hlm; exact hlm.elim
  | some n =>
    rw [hts] at hlm
    exact as_list_prefix_loop_grow heap value count n x ts hlen hx hts hlm hS heap
      (alloc.vec.Vec.new Usize) 0#usize (by simp) ((Grew.refl hwf).mono (by simp))
      (grow_refl _ _ _) (by simp [ids])

/-- The objects of taking the elements of the list of `top`. -/
def topElems : List Value → List SObj
  | [x, _] => GrowObjs.elems (asTs x)
  | _ => []

/-- **`top_out` adds no cell besides the elements of the list and the objects of its outcome.** -/
theorem top_out_grow (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (frame : Usize) (Φ : Frame) (vs : Slice Usize) (xs : List Value) (henv : PureEnv ctx heap c)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) (S : List SObj)
    (hS : ∀ y ∈ topElems xs ++ optObjs c Φ (Ir.topOut c Φ xs), y ∈ S) :
    eval.lists.top_out ctx heap frame vs ⦃ r => Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  obtain ⟨hP, hWP, hwf, hδ, hroom, hsm, hT⟩ := henv
  have hRoom : ListRoom heap := ⟨by unfold HeapRoom at hroom; omega, hsm⟩
  have hroom' : heap.cells.val.length + 2 ^ 45 ≤ Usize.max := hroom
  have h64 : UScalarTy.Usize.numBits = 64 := usize_numBits_64 (by omega)
  unfold eval.lists.top_out
  by_cases h2 : vs.val.length = 2
  · obtain ⟨a, b, x, y, hvab, rfl, hx, hy⟩ := valuesRep_two hvs h2
    have hc : (Slice.len vs = 2#usize) := (slice_len_eq vs 2#usize).mpr (by simpa using h2)
    have hb : (Slice.len vs != 2#usize) = false := by simp [hc]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [slice_index_ok vs 1#usize b (by simp [hvab])]
    simp only [Std.bind_ok]
    cases hy with
    | bool h =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, spec_ok]
      exact grow_refl _ _ _
    | amt h hv hq hm =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, spec_ok]
      exact grow_refl _ _ _
    | text h _ hp =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, spec_ok]
      exact grow_refl _ _ _
    | inst h hj =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, spec_ok]
      exact grow_refl _ _ _
    | list h _ ht =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, spec_ok]
      exact grow_refl _ _ _
    | keyed h _ _ hr =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, spec_ok]
      exact grow_refl _ _ _
    | range h hl hh =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, spec_ok]
      exact grow_refl _ _ _
    | @num _ xn r q h hr hv hq =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok]
      obtain ⟨r', hr', hrr⟩ := spec_imp_exists (rational_spec heap hr)
      rw [hr']
      simp only [Std.bind_ok]
      subst r'
      rw [slice_index_ok vs 0#usize a (by simp [hvab])]
      simp only [Std.bind_ok]
      obtain ⟨o, ho, hlm⟩ := spec_imp_exists (list_len_spec heap a x hx)
      rw [ho]
      simp only [Std.bind_ok]
      cases o with
      | none =>
        simp only [spec_ok]
        exact grow_refl _ _ _
      | some len =>
        cases hxa : x.asList? with
        | none => rw [hxa] at hlm; exact hlm.elim
        | some ts =>
          rw [hxa] at hlm
          have hlts : ts.length ≤ 2 ^ 30 := hRoom.asList_len hx hxa
          have hSe : ∀ z ∈ GrowObjs.elems ts, z ∈ S := fun z hz => hS z
            (List.mem_append_left _ (by simpa [topElems, asTs_of hxa] using hz))
          obtain ⟨cnt, hcnt, hcm⟩ := spec_imp_exists (count_of_spec r hv h64)
          rw [hcnt]
          simp only [Std.bind_ok]
          have hqx : Rational.toQ r = q := hq
          have hyr : ValueRep ctx.program.exprs.nodes.val heap b.val (.num q) :=
            .num h hr hv hq
          cases cnt with
          | Not =>
            have hnex : ¬ ∃ n : ℕ, (n : ℚ) = q := by rw [← hqx]; exact hcm
            have hreq : RequirementRep ctx.program.exprs.nodes.val heap
                (eval.heap.Requirement.CountWhole b) (.countWhole (.num q)) := hyr
            have hout : Ir.topOut c Φ [x, .num q] = some (c.raise Φ (.countWhole (.num q))) := by
              simp [Ir.topOut, hxa, hnex]
            step with s1_raise_grow (c := c) hP hT rfl hwf hWP.1 (by omega) hΦ hreq as
              ⟨o1, heap1, hg⟩
            exact hg S fun z hz => hS z (List.mem_append_right _ (by
              rw [hout]; simpa [optObjs, outObjs_raise] using hz))
          | Some n =>
            have hnq : (n.val : ℚ) = q := by rw [← hqx]; exact hcm
            have hex : ∃ m : ℕ, (m : ℚ) = q := ⟨n.val, hnq⟩
            have hpre := as_list_prefix_grow heap a n x ts hwf (by
              have := hRoom.len (2 * 2 ^ 30 + 2) (by norm_num); omega) hx hxa hSe
            step with hpre as ⟨first, heap1, hg1, hgr1, hth1⟩
            have hl30 : first.val.length ≤ 2 ^ 30 := by
              have := hth1.length_eq
              simp only [ids, List.length_map, List.length_take] at this
              omega
            have hl1 : heap1.cells.val.length + 2 ≤ Usize.max := by
              have := hg1.2.2.1; have := hRoom.len (2 * 2 ^ 30 + 2) (by norm_num); omega
            have hout : Ir.topOut c Φ [x, .num q] = some (.val (.list (ts.take n.val))) := by
              simp [Ir.topOut, hxa, hex, rat_natCast_take hnq]
            have hvl := value_list_grow heap1 first _ hg1.2.1 hl1 hl30 hth1
              (hS _ (List.mem_append_right _ (by simp [hout, optObjs, outObjs])))
            unfold eval.cells.value_list at hvl
            step with hvl as ⟨v, heap2, hg2, hvr, hgr2⟩
            exact grow_trans hgr1 hgr2
          | More =>
            obtain ⟨N, hNq, hN⟩ := hcm
            have hNq' : (N : ℚ) = q := by rw [← hqx]; exact hNq
            have hex : ∃ m : ℕ, (m : ℚ) = q := ⟨N, hNq'⟩
            have hlenv : len.val = ts.length := hlm
            have hpre := as_list_prefix_grow heap a len x ts hwf (by
              have := hRoom.len (2 * 2 ^ 30 + 2) (by norm_num); omega) hx hxa hSe
            step with hpre as ⟨first, heap1, hg1, hgr1, hth1⟩
            have hl30 : first.val.length ≤ 2 ^ 30 := by
              have := hth1.length_eq
              simp only [ids, List.length_map, List.length_take] at this
              omega
            have hl1 : heap1.cells.val.length + 2 ≤ Usize.max := by
              have := hg1.2.2.1; have := hRoom.len (2 * 2 ^ 30 + 2) (by norm_num); omega
            have htake : ts.take len.val = ts := List.take_of_length_le (by omega)
            have htake2 : ts.take N = ts := List.take_of_length_le (by omega)
            have hout : Ir.topOut c Φ [x, .num q] = some (.val (.list ts)) := by
              simp [Ir.topOut, hxa, hex, rat_natCast_take hNq', htake2]
            have hvl := value_list_grow heap1 first _ hg1.2.1 hl1 hl30 hth1
              (hS _ (List.mem_append_right _ (by simp [hout, optObjs, outObjs, htake])))
            unfold eval.cells.value_list at hvl
            step with hvl as ⟨v, heap2, hg2, hvr, hgr2⟩
            exact grow_trans hgr1 hgr2
  · have hc : ¬ (Slice.len vs = 2#usize) := fun h => h2 (by simpa using (slice_len_eq vs 2#usize).mp h)
    have hb : (Slice.len vs != 2#usize) = true := by simpa using hc
    simp only [hb, ↓reduceIte, spec_ok]
    exact grow_refl _ _ _

/-- **`StepRefinesGrow.top`**: `top` adds no cell besides the elements of the list it keeps and
the objects of its outcome. -/
theorem stepGrow_top : StepRefinesGrow.top := by
  rintro ctx heap c L memo es place ⟨Φ, e⟩ henv ⟨hΦ, hop⟩ hfam - - - s heap' hstep S hS
  simp only at hΦ hop
  cases e <;> simp only [Fam.top] at hfam
  case top xl xn =>
    cases hop
    rename_i a b hn ha hb
    obtain ⟨v, hv, hvv⟩ := s1_spec_exists (two_ids_spec a b)
    have hx : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val)
        ((alloc.vec.Vec.deref v).val.map (·.val)) [xl, xn] := by
      rw [deref_val, hvv]; exact .cons ha (.cons hb .nil)
    obtain ⟨reads, hreads, hrr⟩ := s1_spec_exists
      (places_of_rep place.frame Φ (alloc.vec.Vec.deref v) [xl, xn] hΦ hx)
    have hreads2 : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap)
        reads.val [(⟨Φ, xl⟩ : Place), ⟨Φ, xn⟩] := by simpa using hrr
    have hexec : eval.steps.step ctx heap memo place 0#usize = F1Phase memo reads heap
        (fun h vs => eval.lists.top_out ctx h place.frame (alloc.vec.Vec.deref vs)) := by
      rw [step_eq_top hn]
      unfold eval.steps_lists.step_top F1Phase
      rw [hv]
      simp only [bind_ok]
      rw [hreads]
      simp only [bind_ok]
      rfl
    refine f1_phase_grow_ext henv reads hreads2
      (GrowObjs.top (Memo.ofEntries es) ⟨Φ, .top xl xn⟩) (topOut c Φ)
      (fun h vs => eval.lists.top_out ctx h place.frame (alloc.vec.Vec.deref vs)) hexec ?_ ?_
      s heap' hstep S hS
    · intro vs xs os' hgets hmap hvs r heap2 hr S' hS'
      obtain ⟨x, y, rfl, hmx, -⟩ := gets_two_vals hgets hmap
      have hvs' : ValuesRep ctx.program.exprs.nodes.val heap (alloc.vec.Vec.deref vs) [x, y] := by
        rw [ValuesRep, deref_val]; exact hvs
      have hg := top_out_grow ctx heap c place.frame Φ (alloc.vec.Vec.deref vs) [x, y]
        (pureEnv_self henv) hΦ hvs' S' (by
          intro z hz
          apply hS'
          simpa [topElems, GrowObjs.top, listOf_of hmx] using hz)
      exact spec_at (P := fun r => Grow ctx.program.exprs.nodes.val S' 0 heap r.2) hg hr
    · intro M os o hgets ho
      exact Step.top hgets ho

end Lemma.Link
