module
public import Proofs.Steps.ListsAPure
public import Proofs.Steps.ListsOperand
public import Proofs.Steps.ListsElement
public import Proofs.Math.Naturals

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
        (thunks.val.length ≤ stepRoom → CellsSmall heap → CellsSmall r.2) ∧
        ValueRep nodes r.2 r.1.val (.list ts) ⦄ := by
  unfold eval.cells.value_list
  obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf (.List (alloc.vec.Vec.deref thunks))
    (fun h => False.elim h)
    (fun j hj => forall₂_lt (fun _ _ h => Lemma.Link.ThunkRep.lt h) hts j
      (by simpa [HeapSpec.draftParts, ids, alloc.vec.Vec.deref] using hj)) trivial trivial trivial hlen
  simp only [hi, spec_ok]
  obtain ⟨c, hc, hv⟩ := hint.2.2.1
  refine ⟨hint.1, hint.2.1, hint.2.2.2.1,
    fun h30 hs => s1_small_of_interned hs hint (by simpa [HeapSpec.DraftSmall, alloc.vec.Vec.deref] using h30),
    (HeapSpec.valueRep_iff_view hc hv).mpr ?_⟩
  simpa [HeapSpec.ValueDraftRep, ids, alloc.vec.Vec.deref] using Lemma.Link.HeapSpec.heapExtends_thunks hint.1 hts

/-- Each iteration extends the previous prefix by the original thunk of
a list or by a ready reference to the instance of a keyed row. -/
theorem prefix_items_spec {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (n a : Usize) (x : Value) (ts pre : List Ir.Thunk)
    (hlen : heap0.cells.val.length + 2 * n.val + 2 < Usize.max)
    (hcap : pre.length + n.val < Usize.max)
    (hx : ValueRep nodes heap0 a.val x) (hts : x.asList? = some ts) (hn : n.val ≤ ts.length)
    (hwf : WfHeap nodes heap0) (thunks : alloc.vec.Vec Usize)
    (hth : List.Forall₂ (ThunkRep nodes heap0) (ids thunks) pre) :
    eval.lists.append_items directRows heap0 a n thunks () ⦃ r =>
      ∃ dst items, r = (.Ok items, dst, ()) ∧ Grew nodes heap0 dst (2 * n.val) ∧
        List.Forall₂ (ThunkRep nodes dst) (ids items) (pre ++ ts.take n.val) ⦄ := by
  unfold eval.lists.append_items eval.lists.append_items_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × plan.occurrences.Direct × Usize) =>
      n.val - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ n.val ∧ Grew nodes heap0 q.1 (2 * q.2.2.2.val) ∧
      List.Forall₂ (ThunkRep nodes q.1) (ids q.2.1) (pre ++ ts.take q.2.2.2.val))
  · rintro ⟨heap, items, host, k⟩ ⟨hk, grew, stored⟩
    simp only at hk grew stored ⊢
    unfold eval.lists.append_items_loop.body
    split_ifs with endAt
    · have eq : k.val = n.val := by scalar_tac
      rw [eq] at stored
      rw [eq] at grew
      simp only [spec_ok]
      exact ⟨_,_,rfl,grew,stored⟩
    have within : k.val < n.val := by scalar_tac
    have below : k.val < ts.length := by scalar_tac
    have room : heap.cells.val.length + 2 < Usize.max := by have := grew.2.2.1; omega
    obtain ⟨⟨id,dst⟩,pick,added,rep⟩ := spec_imp_exists (element_spec heap a k x ts grew.2.1
      room (HeapSpec.heapExtends_value grew.1 hx) hts below)
    simp only [direct_element pick,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    have space : items.val.length < Usize.max := by
      have := stored.length_eq
      simp only [ids,List.length_map,List.length_append,List.length_take] at this
      omega
    step as ⟨row,pushed⟩
    step as ⟨j,inc⟩
    refine ⟨by omega,(grew.trans added).mono (by omega),?_,by omega⟩
    have moved := HeapSpec.heapExtends_thunks added.1 stored
    have final := AbsStep.f2_append_one moved rep
    have data : ids row = ids items ++ [id.val] := by simp [ids,pushed]
    rw [data,inc,List.take_add_one,List.getElem?_eq_getElem below]
    simpa using final
  · exact ⟨by simp, (Grew.refl hwf).mono (by simp), by simpa using hth⟩

theorem append_items_spec {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (n a : Usize) (x : Value) (ts pre : List Ir.Thunk)
    (hlen : heap0.cells.val.length + 2 * ts.length + 2 < Usize.max)
    (hcap : pre.length + ts.length < Usize.max)
    (hx : ValueRep nodes heap0 a.val x) (hts : x.asList? = some ts) (hn : n.val = ts.length)
    (hwf : WfHeap nodes heap0) (thunks : alloc.vec.Vec Usize)
    (hth : List.Forall₂ (ThunkRep nodes heap0) (ids thunks) pre) :
    eval.lists.append_items directRows heap0 a n thunks () ⦃ r =>
      ∃ dst items, r = (.Ok items, dst, ()) ∧ Grew nodes heap0 dst (2 * ts.length) ∧
        List.Forall₂ (ThunkRep nodes dst) (ids items) (pre ++ ts) ⦄ := by
  have portion := prefix_items_spec heap0 n a x ts pre (by omega) (by omega) hx hts
    hn.le hwf thunks hth
  simpa only [hn,List.take_length] using portion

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
        (o'.listLen ≤ stepRoom → CellsSmall r.2) ⦄ := by
  obtain ⟨hP, hWP, hwf, hδ, hroom, hsm, -⟩ := henv
  have hRoom := ListRoom.of_stepRoom hroom hsm
  simp only [eval.lists.append_out,eval.lists.try_append_out]
  by_cases h2 : vs.val.length = 2
  · obtain ⟨a, b, x, y, hvab, rfl, hx, hy⟩ := valuesRep_two hvs h2
    have hc : (Slice.len vs = 2#usize) := (slice_len_eq vs 2#usize).mpr (by simpa using h2)
    have hb : (Slice.len vs != 2#usize) = false := by simp [hc]
    have ha0 : vs.val[0]? = some a := by simp [hvab]
    have hb1 : vs.val[1]? = some b := by simp [hvab]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [Lemma.Link.typ_slice_index vs 0#usize a ha0]
    simp only [Std.bind_ok]
    rw [Lemma.Link.typ_slice_index vs 1#usize b hb1]
    simp only [Std.bind_ok]
    step with list_len_spec heap a x hx as ⟨o1, hm1⟩
    step with list_len_spec heap b y hy as ⟨o2, hm2⟩
    cases o1 with
    | none =>
      simp only [uncurry,bind_ok,spec_ok]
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
          simp only [uncurry,bind_ok,spec_ok]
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
            have hlx : tx.length ≤ stepRoom := hRoom.asList_len hx hxa
            have hly : ty.length ≤ stepRoom := hRoom.asList_len hy hya
            have xroom := hRoom.traversal hx hxa
            have yroom := hRoom.traversal hy hya
            have slack := hroom.slack
            obtain ⟨capacity,add,_⟩ := limb_capacity m n (by omega)
            obtain ⟨_,left,heap1,t1,rfl,hg1,ht1⟩ := spec_imp_exists
              (append_items_spec heap m a x tx [] (by omega) (by simp; omega) hx hxa hm1
                hwf (alloc.vec.Vec.new _) .nil)
            rw [List.nil_append] at ht1
            obtain ⟨_,right,heap2,t2,rfl,hg2,ht2⟩ := spec_imp_exists
              (append_items_spec heap1 n b y ty tx (by have := hg1.2.2.1; omega) (by omega)
                (HeapSpec.heapExtends_value hg1.1 hy) hya hm2 hg1.2.1 t1 ht1)
            have hlen3 : heap2.cells.val.length + 2 ≤ Usize.max := by
              have := hg1.2.2.1; have := hg2.2.2.1; omega
            obtain ⟨⟨v,heap3⟩,make,hext3,hw3,hlen3',hsm3,hvr3⟩ :=
              spec_imp_exists (value_list_ext heap2 t2 _ hg2.2.1 hlen3 ht2)
            unfold eval.cells.value_list at make
            simp only [add,lift,directRows,
              plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
              plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer.list,
              core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok] at left right ⊢
            simp only [left,right,bind_ok,uncurry,make,spec_ok]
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
              dsimp only at hlen3'
              refine ⟨by omega, fun h30 => ?_⟩
              exact hsm3 (by omega) (hg2.2.2.2 (hg1.2.2.2 hsm))
  · have hc : ¬ (Slice.len vs = 2#usize) := fun h => h2 (by simpa using (slice_len_eq vs 2#usize).mp h)
    have hb : (Slice.len vs != 2#usize) = true := by simpa using hc
    simp only [hb, ↓reduceIte, uncurry, bind_ok, spec_ok]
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

end Lemma.Link.Lists
