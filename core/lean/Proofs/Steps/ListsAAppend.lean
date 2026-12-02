module
public import Proofs.Steps.ListsAPure
public import Proofs.Steps.ListsOperand

/-! Package S3 (part A): `append_out` (`core/src/eval/lists.rs`), the concatenation of two lists. It
takes the thunks of its operands with `as_list` (two cells for each row of a table) and makes one
list cell. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

/-- `Heap::intern`, when the heap may get a cell that is not small: the heap extends, is well formed and
has one cell more at most, and the cell is at the id. -/
theorem intern_ext {nodes : List ir.program.Node} (heap : eval.heap.Heap) (cell : eval.heap.Cell)
    (hlen : heap.cells.val.length < Usize.max)
    (hsame : ∀ c ∈ heap.cells.val, eval.heap.same_cell c cell ⦃ r => r = true ↔ c = cell ⦄)
    (hnew : (∀ c ∈ heap.cells.val, c ≠ cell) → WfHeap nodes (heap.cells.val ++ [cell]))
    (hwf : WfHeap nodes heap.cells.val) :
    eval.heap.Heap.intern heap cell ⦃ r =>
      HeapExtends heap r.2 ∧ WfHeap nodes r.2.cells.val ∧
        r.2.cells.val.length ≤ heap.cells.val.length + 1 ∧ r.2.cells.val[r.1.val]? = some cell ∧
        (r.2 = heap ∨ r.2.cells.val = heap.cells.val ++ [cell]) ⦄ := by
  apply spec_mono (intern_cases heap cell hlen hsame)
  intro r hr
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · subst h2
    exact ⟨List.prefix_refl _, hwf, by omega, h1, Or.inl rfl⟩
  · refine ⟨⟨[cell], h2.symm⟩, ?_, ?_, ?_, Or.inr h2⟩
    · rw [h2]; exact hnew h3
    · rw [h2]; simp
    · rw [h2, h1]; simp

theorem value_list_ext {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (thunks : alloc.vec.Vec Usize) (ts : List Ir.Thunk) (hwf : WfHeap nodes heap.cells.val)
    (hlen : heap.cells.val.length < Usize.max)
    (hts : List.Forall₂ (ThunkRep nodes heap.cells.val) (ids thunks) ts) :
    eval.cells.value_list heap thunks ⦃ r =>
      HeapExtends heap r.2 ∧ WfHeap nodes r.2.cells.val ∧
        r.2.cells.val.length ≤ heap.cells.val.length + 1 ∧
        (thunks.val.length ≤ 2 ^ 30 → CellsSmall heap → CellsSmall r.2) ∧
        ValueRep nodes r.2.cells.val r.1.val (.list ts) ⦄ := by
  unfold eval.cells.value_list
  have hlt : ∀ j ∈ cellParts (.List thunks), j < heap.cells.val.length := by
    intro j hj
    exact forall₂_lt (fun i x h => thunk_lt h) hts j (by simpa [cellParts] using hj)
  have hnew : (∀ c ∈ heap.cells.val, c ≠ eval.heap.Cell.List thunks) →
      WfHeap nodes (heap.cells.val ++ [eval.heap.Cell.List thunks]) := by
    intro hne
    refine wf_push_val hwf (by simp [ValKind]) hlt trivial trivial ?_
    intro j v hj hn hj'
    cases hn
    case list ht h =>
      rw [getElem_new] at h
      cases h
      have hts' := thunksMono (cs' := heap.cells.val ++ [.List thunks]) ⟨[.List thunks], rfl⟩ hts
      have e1 := thunksFun ht hts'
      subst e1
      have hj'' := repDown hwf.2.1 hj' hj
      cases hj'' with
      | list h2 ht2 =>
        have hts'' : List.Forall₂ (ThunkRep nodes heap.cells.val) (ids thunks) _ := hts
        have := forall₂_inj (fun a b x ha hb' => hwf.2.2.2.2.1 a b x ha hb') ht2 hts''
        exact hne _ (List.mem_of_getElem? h2) (by rw [ids_inj this])
    all_goals simp_all
  apply spec_mono (intern_ext heap (.List thunks) hlen (fun c _ => same_cell_list c thunks) hnew hwf)
  intro r ⟨hext, hw, hl, hc, hcase⟩
  refine ⟨hext, hw, hl, ?_, .list hc (thunksMono hext hts)⟩
  intro h30 hs
  rcases hcase with h | h
  · rw [h]; exact hs
  · exact cellsSmall_push hs h (by simpa [CellSmallAt] using h30)

theorem append_out_loop_spec (x y : alloc.vec.Vec Usize)
    (hcap : x.val.length + y.val.length ≤ Usize.max) :
    eval.lists.append_out_loop x y 0#usize ⦃ r => r.val = x.val ++ y.val ⦄ := by
  unfold eval.lists.append_out_loop
  exact pushBody_loop_spec y x.val x 0#usize (by simp) hcap (by simp)

theorem forall₂_append' {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {t1 t2 : List β}
    (h1 : List.Forall₂ R l1 t1) (h2 : List.Forall₂ R l2 t2) :
    List.Forall₂ R (l1 ++ l2) (t1 ++ t2) := by
  induction h1 with
  | nil => simpa using h2
  | cons hr _ ih => exact .cons hr ih

/-- `append_out` with what it adds: at most `2` cells for each element and the list, and the list is
small when it has at most `2^30` elements. -/
theorem append_out_char (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (vs : Slice Usize) (xs : List Value) (henv : PureEnv ctx heap c)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs) :
    eval.lists.append_out heap vs ⦃ r =>
      HeapExtends heap r.2 ∧ WfHeap ctx.program.exprs.nodes.val r.2.cells.val ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2.cells.val r.1 (Ir.appendOut xs) ∧
      ∀ o', Ir.appendOut xs = some o' →
        r.2.cells.val.length ≤ heap.cells.val.length + 1 + 2 * o'.listLen ∧
        (o'.listLen ≤ 2 ^ 30 → CellsSmall r.2) ⦄ := by
  obtain ⟨hP, hWP, hwf, hδ, hroom, hsm⟩ := henv
  have hRoom : ListRoom heap := ⟨by unfold HeapRoom at hroom; omega, hsm⟩
  have hroom' : heap.cells.val.length + 2 ^ 45 ≤ Usize.max := hroom
  unfold eval.lists.append_out
  by_cases h2 : vs.val.length = 2
  · obtain ⟨a, b, x, y, hvab, rfl, hx, hy⟩ := valuesRep_two hvs h2
    have hc : (Slice.len vs = 2#usize) := (slice_len_eq vs 2#usize).mpr (by simpa using h2)
    have hb : (Slice.len vs != 2#usize) = false := by simp [hc]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [slice_index_ok vs 0#usize a (by simp [hvab])]
    simp only [Std.bind_ok]
    have has := as_list_spec heap a x hwf (2 ^ 30) (hRoom.len _ (by norm_num))
      (fun rows h => hRoom.keyed h) (fun v h => hRoom.list h) hx
    step with has as ⟨o1, heap1, hg1, hlen1, hm1⟩
    cases o1 with
    | none =>
      simp only [spec_ok]
      cases hxa : x.asList? with
      | none =>
        refine ⟨hg1.1, hg1.2.1, ?_, ?_⟩
        · simp [OptOutcomeRep, Ir.appendOut, hxa]
        · intro o' h; simp [Ir.appendOut, hxa] at h
      | some _ => rw [hxa] at hm1; exact hm1.elim
    | some tx =>
      cases hxa : x.asList? with
      | none => rw [hxa] at hm1; exact hm1.elim
      | some tx' =>
        rw [hxa] at hm1
        rw [slice_index_ok vs 1#usize b (by simp [hvab])]
        simp only [Std.bind_ok]
        have hg1' : Grew ctx.program.exprs.nodes.val heap heap1 (2 * tx.val.length) := hg1
        have hRoom1 : ListRoom heap1 := by
          refine ⟨?_, hg1.2.2.2 hsm⟩
          have := hg1'.2.2.1; have := hlen1 tx rfl; omega
        have has2 := as_list_spec heap1 b y hg1.2.1 (2 ^ 30) (hRoom1.len _ (by norm_num))
          (fun rows h => hRoom1.keyed h) (fun v h => hRoom1.list h) (repMono hg1.1 hy)
        step with has2 as ⟨o2, heap2, hg2, hlen2, hm2⟩
        cases o2 with
        | none =>
          simp only [spec_ok]
          cases hya : y.asList? with
          | none =>
            refine ⟨hg1.1.trans hg2.1, hg2.2.1, ?_, ?_⟩
            · simp [OptOutcomeRep, Ir.appendOut, hxa, hya]
            · intro o' h; simp [Ir.appendOut, hxa, hya] at h
          | some _ => rw [hya] at hm2; exact hm2.elim
        | some ty =>
          cases hya : y.asList? with
          | none => rw [hya] at hm2; exact hm2.elim
          | some ty' =>
            rw [hya] at hm2
            have hg2' : Grew ctx.program.exprs.nodes.val heap1 heap2 (2 * ty.val.length) := hg2
            have hl1 := hlen1 tx rfl
            have hl2 := hlen2 ty rfl
            have hcap : tx.val.length + ty.val.length ≤ Usize.max := by omega
            step with append_out_loop_spec tx ty hcap as ⟨x1, hx1v⟩
            have hids : ids x1 = ids tx ++ ids ty := by simp [ids, hx1v]
            have hthunks : List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap2.cells.val)
                (ids x1) (tx' ++ ty') := by
              rw [hids]
              exact forall₂_append' (thunksMono hg2.1 hm1) hm2
            have hlen3 : heap2.cells.val.length < Usize.max := by
              have := hg1'.2.2.1; have := hg2'.2.2.1; omega
            have hvl := value_list_ext heap2 x1 _ hg2.2.1 hlen3 hthunks
            unfold eval.cells.value_list at hvl
            step with hvl as ⟨v, heap3, hext3, hw3, hlen3', hsm3, hvr3⟩
            have hlenx1 : x1.val.length = tx.val.length + ty.val.length := by simp [hx1v]
            have hlenl : tx'.length + ty'.length = tx.val.length + ty.val.length := by
              have e1 := hm1.length_eq
              have e2 := hm2.length_eq
              simp only [ids, List.length_map] at e1 e2
              omega
            refine ⟨hg1.1.trans (hg2.1.trans hext3), hw3, ?_, ?_⟩
            · simp only [Ir.appendOut, hxa, hya, Option.bind_some, Option.map_some, OptOutcomeRep]
              exact .val hvr3
            · intro o' h
              simp only [Ir.appendOut, hxa, hya, Option.bind_some, Option.map_some,
                Option.some.injEq] at h
              subst h
              simp only [Outcome.listLen, List.length_append]
              have e1 := hg1'.2.2.1
              have e2 := hg2'.2.2.1
              refine ⟨by omega, fun h30 => ?_⟩
              exact hsm3 (by omega) (hg2.2.2.2 (hg1.2.2.2 hsm))
  · have hc : ¬ (Slice.len vs = 2#usize) := fun h => h2 (by simpa using (slice_len_eq vs 2#usize).mp h)
    have hb : (Slice.len vs != 2#usize) = true := by simpa using hc
    simp only [hb, ↓reduceIte, spec_ok]
    have hlen := valuesRep_length hvs
    refine ⟨List.prefix_refl _, hwf, ?_, ?_⟩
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
