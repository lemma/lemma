module
public import Proofs.Steps.ListsAPure
public import Proofs.Steps.ListsOperand
public import Proofs.Steps.ListsElement

/-! `append_out` (`engine/src/core/eval/lists.rs`), the concatenation of two lists. It
reads both operands in place, the thunk of each element with `element` (two cells for each row of a
table), and makes one list cell. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

/-- `value_list` when the list may be large: the heap extends, is well formed and has one cell
more at most, and stays small when the list has at most `2^30` thunks. -/
theorem value_list_ext {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (thunks : alloc.vec.Vec Usize) (ts : List Ir.Thunk) (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 2 ≤ Usize.max)
    (hts : List.Forall₂ (ThunkRep nodes heap) (ids thunks) ts) :
    eval.cells.value_list heap thunks ⦃ r =>
      HeapExtends heap r.2 ∧ WfHeap nodes r.2 ∧
        r.2.cells.val.length ≤ heap.cells.val.length + 1 ∧
        (thunks.val.length ≤ (Usize.max / 64) → CellsSmall heap → CellsSmall r.2) ∧
        ValueRep nodes r.2 r.1.val (.list ts) ⦄ := by
  unfold eval.cells.value_list
  obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf (.List (alloc.vec.Vec.deref thunks))
    (fun h => False.elim h)
    (fun j hj => forall₂_lt (fun _ _ h => thunk_lt h) hts j
      (by simpa [HeapSpec.draftParts, ids, alloc.vec.Vec.deref] using hj)) trivial trivial trivial hlen
  simp only [hi, spec_ok]
  obtain ⟨c, hc, hv⟩ := hint.2.2.1
  refine ⟨hint.1, hint.2.1, hint.2.2.2.1,
    fun h30 hs => s1_small_of_interned hs hint (by simpa [HeapSpec.DraftSmall, alloc.vec.Vec.deref] using h30),
    (HeapSpec.valueRep_iff_view hc hv).mpr ?_⟩
  simpa [HeapSpec.ValueDraftRep, ids, alloc.vec.Vec.deref] using thunksMono hint.1 hts

theorem forall₂_append' {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {t1 t2 : List β}
    (h1 : List.Forall₂ R l1 t1) (h2 : List.Forall₂ R l2 t2) :
    List.Forall₂ R (l1 ++ l2) (t1 ++ t2) := by
  induction h1 with
  | nil => simpa using h2
  | cons hr _ ih => exact .cons hr ih

/-- The step of the loops of `append_out`: the thunk of the element `j` of the operand `a`, after
the thunks `pre` and the first `j` of its own. -/
theorem append_step {nodes : List ir.program.Node} (heap0 : eval.heap.Heap) (a : Usize)
    (x : Value) (ts : List Ir.Thunk) (pre : List Ir.Thunk)
    (hlen : heap0.cells.val.length + 2 * ts.length + 2 < Usize.max)
    (hcap : pre.length + ts.length < Usize.max)
    (hx : ValueRep nodes heap0 a.val x) (hts : x.asList? = some ts)
    (heap : eval.heap.Heap) (thunks : alloc.vec.Vec Usize) (j : Usize) (hj : j.val < ts.length)
    (hg : Grew nodes heap0 heap (2 * j.val))
    (hth : List.Forall₂ (ThunkRep nodes heap) (ids thunks) (pre ++ ts.take j.val)) :
    (do
      let (i1, heap1) ← eval.cells.element heap a j
      let thunks1 ← alloc.vec.Vec.push thunks i1
      let j1 ← j + 1#usize
      ok (ControlFlow.cont (heap1, thunks1, j1) :
        ControlFlow (eval.heap.Heap × alloc.vec.Vec Usize × Usize)
          (eval.heap.Heap × alloc.vec.Vec Usize))) ⦃ r =>
      ∃ heap1 thunks1 j1, r = .cont (heap1, thunks1, j1) ∧ j1.val = j.val + 1 ∧
          Grew nodes heap0 heap1 (2 * j1.val) ∧
          List.Forall₂ (ThunkRep nodes heap1) (ids thunks1) (pre ++ ts.take j1.val) ⦄ := by
  have hxp : ValueRep nodes heap a.val x := repMono hg.1 hx
  have hl1 : heap.cells.val.length + 2 < Usize.max := by have := hg.2.2.1; omega
  step with element_spec heap a j x ts hg.2.1 hl1 hxp hts hj as ⟨i1, h1, hg1, ht1⟩
  have hl3 : thunks.val.length < Usize.max := by
    have := hth.length_eq
    simp only [ids, List.length_map, List.length_append, List.length_take] at this
    omega
  step as ⟨c', hc'⟩
  step as ⟨j', hj'⟩
  refine ⟨_, _, _, rfl, hj', ?_, ?_⟩
  · have := (hg.trans hg1).mono (k := 2 * j.val + 2) (l := 2 * j'.val) (by omega)
    exact this
  · have hs := forall₂_snoc (thunksMono (h' := h1) hg1.1 hth) ht1
    have hids : ids c' = ids thunks ++ [i1.val] := by simp [ids, hc']
    rw [hids, hj', List.take_add_one, List.getElem?_eq_getElem hj]
    simpa using hs

/-- The first loop of `append_out`: the thunks of the first operand. -/
theorem append_out_loop0_spec {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (vs : Slice Usize) (m a : Usize) (hva : vs.val[0]? = some a) (x : Value)
    (ts : List Ir.Thunk) (hlen : heap0.cells.val.length + 2 * ts.length + 2 < Usize.max)
    (hcap : ts.length < Usize.max)
    (hx : ValueRep nodes heap0 a.val x) (hts : x.asList? = some ts) (hm : m.val = ts.length)
    (hwf : WfHeap nodes heap0) :
    eval.lists.append_out_loop0 heap0 vs m (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      Grew nodes heap0 r.1 (2 * ts.length) ∧ List.Forall₂ (ThunkRep nodes r.1) (ids r.2) ts ⦄ := by
  unfold eval.lists.append_out_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) => m.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ ts.length ∧ Grew nodes heap0 q.1 (2 * q.2.2.val) ∧
      List.Forall₂ (ThunkRep nodes q.1) (ids q.2.1) ([] ++ ts.take q.2.2.val))
  · rintro ⟨hp, c, j⟩ ⟨hj, hgp, hc⟩
    simp only at hj hgp hc ⊢
    unfold eval.lists.append_out_loop0.body
    by_cases hlt : j < m
    · rw [ite_eq_left hlt]
      have hjm : j.val < ts.length := by scalar_tac
      rw [slice_index_ok vs 0#usize a hva, bind_ok]
      apply spec_mono (append_step heap0 a x ts [] hlen (by simpa using hcap) hx hts hp c j hjm
        hgp hc)
      rintro r ⟨hp1, c1, j1, rfl, hj1, hg1, hc1⟩
      refine ⟨⟨?_, hg1, hc1⟩, ?_⟩ <;> simp only <;> omega
    · rw [ite_eq_right hlt]
      simp only [spec_ok]
      have hjm : j.val = ts.length := by
        have : ¬ j.val < m.val := fun h => hlt (by scalar_tac)
        omega
      rw [hjm, List.take_length] at hc
      rw [hjm] at hgp
      exact ⟨hgp, by simpa using hc⟩
  · exact ⟨by simp, (Grew.refl hwf).mono (by simp), by simp [ids, alloc.vec.Vec.new]⟩

/-- The second loop of `append_out`: the thunks of the second operand after those of the first. -/
theorem append_out_loop1_spec {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (vs : Slice Usize) (n b : Usize) (hvb : vs.val[1]? = some b) (y : Value)
    (ts pre : List Ir.Thunk) (hlen : heap0.cells.val.length + 2 * ts.length + 2 < Usize.max)
    (hcap : pre.length + ts.length < Usize.max)
    (hy : ValueRep nodes heap0 b.val y) (hts : y.asList? = some ts) (hn : n.val = ts.length)
    (hwf : WfHeap nodes heap0) (thunks : alloc.vec.Vec Usize)
    (hth : List.Forall₂ (ThunkRep nodes heap0) (ids thunks) pre) :
    eval.lists.append_out_loop1 heap0 vs n thunks 0#usize ⦃ r =>
      Grew nodes heap0 r.1 (2 * ts.length) ∧
      List.Forall₂ (ThunkRep nodes r.1) (ids r.2) (pre ++ ts) ⦄ := by
  unfold eval.lists.append_out_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) => n.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ ts.length ∧ Grew nodes heap0 q.1 (2 * q.2.2.val) ∧
      List.Forall₂ (ThunkRep nodes q.1) (ids q.2.1) (pre ++ ts.take q.2.2.val))
  · rintro ⟨hp, c, j⟩ ⟨hj, hgp, hc⟩
    simp only at hj hgp hc ⊢
    unfold eval.lists.append_out_loop1.body
    by_cases hlt : j < n
    · rw [ite_eq_left hlt]
      have hjm : j.val < ts.length := by scalar_tac
      rw [slice_index_ok vs 1#usize b hvb, bind_ok]
      apply spec_mono (append_step heap0 b y ts pre hlen hcap hy hts hp c j hjm hgp hc)
      rintro r ⟨hp1, c1, j1, rfl, hj1, hg1, hc1⟩
      refine ⟨⟨?_, hg1, hc1⟩, ?_⟩ <;> simp only <;> omega
    · rw [ite_eq_right hlt]
      simp only [spec_ok]
      have hjm : j.val = ts.length := by
        have : ¬ j.val < n.val := fun h => hlt (by scalar_tac)
        omega
      rw [hjm, List.take_length] at hc
      rw [hjm] at hgp
      exact ⟨hgp, hc⟩
  · exact ⟨by simp, (Grew.refl hwf).mono (by simp), by simpa using hth⟩

/-- `append_out` with what it adds: at most `2` cells for each element and the list, and the list is
small when it has at most `2^30` elements. -/
theorem append_out_char (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (vs : Slice Usize) (xs : List Value) (henv : PureEnv ctx heap c)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) :
    eval.lists.append_out heap vs ⦃ r =>
      HeapExtends heap r.2 ∧ WfHeap ctx.program.exprs.nodes.val r.2 ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (Ir.appendOut xs) ∧
      ∀ o', Ir.appendOut xs = some o' →
        r.2.cells.val.length ≤ heap.cells.val.length + 1 + 2 * o'.listLen ∧
        (o'.listLen ≤ (Usize.max / 64) → CellsSmall r.2) ⦄ := by
  obtain ⟨hP, hWP, hwf, hδ, hroom, hsm, -⟩ := henv
  have hRoom := ListRoom.of_stepRoom hroom hsm
  unfold eval.lists.append_out
  by_cases h2 : vs.val.length = 2
  · obtain ⟨a, b, x, y, hvab, rfl, hx, hy⟩ := valuesRep_two hvs h2
    have hc : (Slice.len vs = 2#usize) := (slice_len_eq vs 2#usize).mpr (by simpa using h2)
    have hb : (Slice.len vs != 2#usize) = false := by simp [hc]
    have ha0 : vs.val[0]? = some a := by simp [hvab]
    have hb1 : vs.val[1]? = some b := by simp [hvab]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [slice_index_ok vs 0#usize a ha0]
    simp only [Std.bind_ok]
    step with list_len_spec heap a x hx as ⟨o1, hm1⟩
    rw [slice_index_ok vs 1#usize b hb1]
    simp only [Std.bind_ok]
    step with list_len_spec heap b y hy as ⟨o2, hm2⟩
    cases o1 with
    | none =>
      simp only [spec_ok]
      cases hxa : x.asList? with
      | none =>
        refine ⟨HeapSpec.heapExtends_refl _, hwf, ?_, ?_⟩
        · simp [OptOutcomeRep, Ir.appendOut, hxa]
        · intro o' h; simp [Ir.appendOut, hxa] at h
      | some _ => rw [hxa] at hm1; exact hm1.elim
    | some m =>
      cases hxa : x.asList? with
      | none => rw [hxa] at hm1; exact hm1.elim
      | some tx =>
        rw [hxa] at hm1
        cases o2 with
        | none =>
          simp only [spec_ok]
          cases hya : y.asList? with
          | none =>
            refine ⟨HeapSpec.heapExtends_refl _, hwf, ?_, ?_⟩
            · simp [OptOutcomeRep, Ir.appendOut, hxa, hya]
            · intro o' h; simp [Ir.appendOut, hxa, hya] at h
          | some _ => rw [hya] at hm2; exact hm2.elim
        | some n =>
          cases hya : y.asList? with
          | none => rw [hya] at hm2; exact hm2.elim
          | some ty =>
            rw [hya] at hm2
            simp only
            have hlx : tx.length ≤ (Usize.max / 64) := hRoom.asList_len hx hxa
            have hly : ty.length ≤ (Usize.max / 64) := hRoom.asList_len hy hya
            have xroom := hRoom.traversal hx hxa
            have yroom := hRoom.traversal hy hya
            step with append_out_loop0_spec heap vs m a ha0 x tx (by omega) (by omega) hx hxa hm1
              hwf as ⟨heap1, t1, hg1, ht1⟩
            step with append_out_loop1_spec heap1 vs n b hb1 y ty tx
              (by have := hg1.2.2.1; omega) (by omega) (repMono hg1.1 hy) hya hm2 hg1.2.1 t1 ht1
              as ⟨heap2, t2, hg2, ht2⟩
            have hlen3 : heap2.cells.val.length + 2 ≤ Usize.max := by
              have := hg1.2.2.1; have := hg2.2.2.1; omega
            have hvl := value_list_ext heap2 t2 _ hg2.2.1 hlen3 ht2
            unfold eval.cells.value_list at hvl
            simp only [alloc.vec.Vec.deref] at hvl ⊢
            step with hvl as ⟨v, heap3, hext3, hw3, hlen3', hsm3, hvr3⟩
            have hlent2 : t2.val.length = tx.length + ty.length := by
              have := ht2.length_eq
              simp only [ids, List.length_map, List.length_append] at this
              omega
            refine ⟨HeapSpec.heapExtends_trans hg1.1 (HeapSpec.heapExtends_trans hg2.1 hext3), hw3, ?_, ?_⟩
            · simp only [Ir.appendOut, hxa, hya, Option.bind_some, Option.map_some, OptOutcomeRep]
              exact .val hvr3
            · intro o' h
              simp only [Ir.appendOut, hxa, hya, Option.bind_some, Option.map_some,
                Option.some.injEq] at h
              subst h
              simp only [Outcome.listLen, List.length_append]
              have e1 := hg1.2.2.1
              have e2 := hg2.2.2.1
              refine ⟨by omega, fun h30 => ?_⟩
              exact hsm3 (by omega) (hg2.2.2.2 (hg1.2.2.2 hsm))
  · have hc : ¬ (Slice.len vs = 2#usize) := fun h => h2 (by simpa using (slice_len_eq vs 2#usize).mp h)
    have hb : (Slice.len vs != 2#usize) = true := by simpa using hc
    simp only [hb, ↓reduceIte, spec_ok]
    have hlen := valuesRep_length hvs
    refine ⟨HeapSpec.heapExtends_refl _, hwf, ?_, ?_⟩
    · have : xs.length ≠ 2 := by omega
      match xs, this with
      | [], _ => simp [OptOutcomeRep, Ir.appendOut]
      | [_], _ => simp [OptOutcomeRep, Ir.appendOut]
      | [_, _], h => exact absurd rfl h
      | _ :: _ :: _ :: _, _ => simp [OptOutcomeRep, Ir.appendOut]
    · intro o' h
      have : xs.length ≠ 2 := by omega
      match xs, this with
      | [], _ => simp [Ir.appendOut] at h
      | [_], _ => simp [Ir.appendOut] at h
      | [_, _], h => exact absurd rfl h
      | _ :: _ :: _ :: _, _ => simp [Ir.appendOut] at h

theorem pure_appendOut : Pure.appendOut := by
  intro ctx heap c vs xs henv hvs
  obtain ⟨⟨r, heap'⟩, hr, hext, hw, hrep, -⟩ := spec_imp_exists (append_out_char ctx heap c vs xs henv hvs)
  exact ⟨r, heap', hr, hext, hw, hrep⟩

end Lemma.Link.Lists
