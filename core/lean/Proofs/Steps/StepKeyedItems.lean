module
public import Proofs.Steps.StepKeyedElement

/-! Package K2: `item_outcomes` of `core/src/eval/steps_lists.rs`: the outcomes that `unique` and
`index` read, from the items of the elements. The value of the instance of a row of a table is made
there: a cell for each distinct instance of a row that the heap does not have. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

/-- The instances of the rows that the items hold, in order. -/
def rowIds (items : List eval.steps_lists.Item) : List Usize :=
  items.filterMap fun it => match it with
    | .Row i _ => some i
    | _ => none

theorem rowIds_take_succ (items : List eval.steps_lists.Item) (j : Nat) (it : eval.steps_lists.Item)
    (h : items[j]? = some it) :
    rowIds (items.take (j + 1)) = rowIds (items.take j) ++ rowIds [it] := by
  rw [List.take_add_one, h]
  simp only [rowIds, Option.toList_some, List.filterMap_append]

theorem rowIds_take_sub (items : List eval.steps_lists.Item) (j : Nat) :
    ∀ i ∈ rowIds (items.take j), i ∈ rowIds items := by
  intro i hi
  unfold rowIds at hi ⊢
  exact ((List.take_sublist j items).filterMap _).subset hi

theorem rowIds_card_take_le (items : List eval.steps_lists.Item) (j : Nat) :
    (rowIds (items.take j)).toFinset.card ≤ (rowIds items).toFinset.card :=
  Finset.card_le_card fun i hi => by
    rw [List.mem_toFinset] at hi ⊢
    exact rowIds_take_sub items j i hi

theorem rowIds_card_le_length (items : List eval.steps_lists.Item) :
    (rowIds items).toFinset.card ≤ items.length :=
  (List.toFinset_card_le _).trans (by unfold rowIds; exact List.length_filterMap_le _ _)

theorem item_copy_loop_spec (outcomes os : alloc.vec.Vec eval.outcome.Outcome) (k : Usize)
    (hk : k.val ≤ outcomes.val.length)
    (hcap : os.val.length + (outcomes.val.length - k.val) ≤ Usize.max) :
    eval.steps_lists.item_outcomes_loop0_loop0 os outcomes k ⦃ r =>
      r.val = os.val ++ outcomes.val.drop k.val ⦄ := by
  unfold eval.steps_lists.item_outcomes_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.outcome.Outcome × Usize) =>
      outcomes.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ outcomes.val.length ∧
      q.1.val.length + (outcomes.val.length - q.2.val) ≤ Usize.max ∧
      q.1.val ++ outcomes.val.drop q.2.val = os.val ++ outcomes.val.drop k.val)
  · rintro ⟨c, j⟩ ⟨hj, hcp, hc⟩
    simp only at hj hcp hc ⊢
    unfold eval.steps_lists.item_outcomes_loop0_loop0.body
    simp only [alloc.vec.Vec.len]
    split_ifs with hlt
    · have hlt' : j.val < outcomes.val.length := by simpa using hlt
      rw [vec_index_ok outcomes j _ (List.getElem?_eq_getElem hlt')]
      simp only [Std.bind_ok]
      obtain ⟨o2, h2, h2'⟩ := spec_imp_exists (s1_copy_outcome outcomes.val[j.val])
      rw [h2]
      simp only [Std.bind_ok]
      subst h2'
      have hl : c.val.length < Usize.max := by omega
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [hc', hj']; simp only [List.length_append, List.length_singleton]; omega
      · rw [hc', hj', ← hc, List.drop_eq_getElem_cons hlt']
        simp
    · simp only [spec_ok]
      have : j.val = outcomes.val.length := by
        have : ¬ j.val < outcomes.val.length := by simpa using hlt
        omega
      rw [← hc, this]; simp
  · exact ⟨hk, hcap, rfl⟩

theorem item_copy_loop1_spec (outcomes os : alloc.vec.Vec eval.outcome.Outcome) (k : Usize)
    (hk : k.val ≤ outcomes.val.length)
    (hcap : os.val.length + (outcomes.val.length - k.val) ≤ Usize.max) :
    eval.steps_lists.item_outcomes_loop0_loop1 os outcomes k ⦃ r =>
      r.val = os.val ++ outcomes.val.drop k.val ⦄ := by
  have : eval.steps_lists.item_outcomes_loop0_loop1 = eval.steps_lists.item_outcomes_loop0_loop0 := rfl
  rw [this]
  exact item_copy_loop_spec outcomes os k hk hcap

theorem flatten_take_succ_len {α : Type} (iss : List (List α)) (i : Nat) (os : List α)
    (h : iss[i]? = some os) : ((iss.take i).flatten ++ os).length ≤ iss.flatten.length := by
  have h1 : iss.take (i + 1) = iss.take i ++ [os] := by
    rw [List.take_add_one, h]; rfl
  have h3 : iss.flatten.length =
      (iss.take (i + 1)).flatten.length + (iss.drop (i + 1)).flatten.length := by
    conv_lhs => rw [← List.take_append_drop (i + 1) iss]
    simp
  rw [h1] at h3
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append] at h3 ⊢
  omega

theorem item_outcomes_loop_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (items : Slice eval.steps_lists.Item) (iss : List (List Outcome))
    (hwf : WfHeap nodes heap.cells.val)
    (hlen : heap.cells.val.length + (rowIds items.val).toFinset.card < Usize.max)
    (hit : List.Forall₂ (ItemRep nodes heap.cells.val) items.val iss)
    (hcap : iss.flatten.length < Usize.max) :
    eval.steps_lists.item_outcomes_loop0 heap items (alloc.vec.Vec.new eval.outcome.Outcome)
        0#usize ⦃ r =>
      Grew nodes heap r.2 (rowIds items.val).toFinset.card ∧
        List.Forall₂ (OutcomeRep nodes r.2.cells.val) r.1.val iss.flatten ⦄ := by
  have hl : items.val.length = iss.length := hit.length_eq
  unfold eval.steps_lists.item_outcomes_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec eval.outcome.Outcome × Usize) =>
      items.val.length - q.2.2.val)
    (inv := fun q => ∃ k, Grew nodes heap q.1 k ∧
      k ≤ (rowIds (items.val.take q.2.2.val)).toFinset.card ∧
      (∀ i ∈ rowIds (items.val.take q.2.2.val), ∃ jj : Nat,
        q.1.cells.val[jj]? = some (eval.heap.Cell.Inst i)) ∧ q.2.2.val ≤ items.val.length ∧
      List.Forall₂ (OutcomeRep nodes q.1.cells.val) q.2.1.val (iss.take q.2.2.val).flatten)
  · rintro ⟨h1, os1, j⟩ ⟨k, hg, hk, hex, hj, hos1⟩
    simp only at hg hk hex hj hos1 ⊢
    have hwf1 := hg.2.1
    have hlen1 : h1.cells.val.length + (rowIds items.val).toFinset.card <
        Usize.max + (rowIds items.val).toFinset.card := by
      have := hg.2.2.1
      have := rowIds_card_take_le items.val j.val
      omega
    have hlen1' : h1.cells.val.length < Usize.max := by
      have := hg.2.2.1
      have := rowIds_card_take_le items.val j.val
      omega
    unfold eval.steps_lists.item_outcomes_loop0.body
    have hsl := Slice.len_val items
    by_cases hlt : j < Slice.len items
    · have hlt' : j.val < items.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [slice_index_ok items j _ (List.getElem?_eq_getElem hlt')]
      simp only [Std.bind_ok]
      obtain ⟨osj, hosj, hrep⟩ := s1_forall₂_getElem hit hlt'
      have htake : iss.take (j.val + 1) = iss.take j.val ++ [osj] := by
        rw [List.take_add_one, hosj]; rfl
      have hbound := flatten_take_succ_len iss j.val osj hosj
      have hosl := hos1.length_eq
      have hrt := rowIds_take_succ items.val j.val items.val[j.val]
        (List.getElem?_eq_getElem hlt')
      have hext := hg.1
      generalize hit' : items.val[j.val] = it at hrep hrt
      cases it with
      | Listed x outs =>
        obtain ⟨jj, oks, hx, hou, rfl⟩ := hrep
        simp only
        have hcap1 : os1.val.length < Usize.max := by
          simp only [List.length_append, List.length_cons] at hbound; omega
        step as ⟨os2, hos2⟩
        have hcap2 : os2.val.length + (outs.val.length - (0#usize).val) ≤ Usize.max := by
          have := hou.length_eq
          simp only [List.length_append, List.length_cons] at hbound
          rw [hos2]; simp only [List.length_append, List.length_singleton]; simp; omega
        obtain ⟨os3, h3, h3'⟩ := spec_imp_exists (item_copy_loop_spec outs os2 0#usize (by simp) hcap2)
        rw [h3]
        simp only [Std.bind_ok]
        step as ⟨j', hj'⟩
        refine ⟨⟨k, hg, ?_, ?_, by scalar_tac, ?_⟩, by scalar_tac⟩
        · rw [hj', hrt]; simp only [rowIds, List.filterMap_cons, List.filterMap_nil,
            List.append_nil]
          exact hk
        · rw [hj', hrt]; simp only [rowIds, List.filterMap_cons, List.filterMap_nil,
            List.append_nil]
          exact hex
        · rw [h3', hos2, hj', htake]
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
            List.append_nil]
          have : List.Forall₂ (OutcomeRep nodes h1.cells.val) ([eval.outcome.Outcome.Val x] ++ outs.val)
              (Outcome.val (Value.inst jj) :: oks) :=
            .cons (.val (repMono hext hx)) (hou.imp fun _ _ ho => outcomeMono hext ho)
          have hh := List.rel_append hos1 this
          simpa [List.append_assoc] using hh
      | Row ii outs =>
        obtain ⟨jj, oks, hI, hou, rfl⟩ := hrep
        simp only
        have hI1 : InstanceRep nodes h1.cells.val ii.val jj := instanceMono hext hI
        have hcap1 : os1.val.length < Usize.max := by
          simp only [List.length_append, List.length_cons] at hbound; omega
        have hrid : rowIds [eval.steps_lists.Item.Row ii outs] = [ii] := rfl
        rw [hrid] at hrt
        have hsame : ∀ c ∈ h1.cells.val, eval.heap.same_cell c (eval.heap.Cell.Inst ii) ⦃ r => r = true ↔ c = eval.heap.Cell.Inst ii ⦄ :=
          fun c _ => same_cell_inst c ii
        by_cases hfound : ∃ jc : Nat, h1.cells.val[jc]? = some (eval.heap.Cell.Inst ii)
        · unfold eval.cells.value_inst
          obtain ⟨⟨vi, hp⟩, hv, hvpost⟩ := spec_imp_exists
            (intern_found h1 (eval.heap.Cell.Inst ii) hlen1' hsame hfound)
          rw [hv]
          simp only [Std.bind_ok, uncurry]
          dsimp only at hvpost
          obtain ⟨hh2, hc⟩ := hvpost
          subst hh2
          have hvr : ValueRep nodes hp.cells.val vi.val (.inst jj) := .inst hc hI1
          step as ⟨os2, hos2⟩
          have hcap2 : os2.val.length + (outs.val.length - (0#usize).val) ≤ Usize.max := by
            have := hou.length_eq
            simp only [List.length_append, List.length_cons] at hbound
            rw [hos2]; simp only [List.length_append, List.length_singleton]; simp; omega
          obtain ⟨os3, h3, h3'⟩ := spec_imp_exists (item_copy_loop1_spec outs os2 0#usize (by simp) hcap2)
          rw [h3]
          simp only [Std.bind_ok]
          step as ⟨j', hj'⟩
          refine ⟨⟨k, hg, ?_, ?_, by scalar_tac, ?_⟩, by scalar_tac⟩
          · rw [hj', hrt]
            have : (rowIds (items.val.take j.val)).toFinset.card ≤
                (rowIds (items.val.take j.val) ++ [ii]).toFinset.card :=
              Finset.card_le_card (fun a ha => by simp only [List.mem_toFinset, List.mem_append] at ha ⊢; exact Or.inl ha)
            omega
          · rw [hj', hrt]
            intro i hi
            rcases List.mem_append.mp hi with hi | hi
            · exact hex i hi
            · simp only [List.mem_singleton] at hi
              subst hi
              exact hfound
          · rw [h3', hos2, hj', htake]
            simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
              List.append_nil]
            have : List.Forall₂ (OutcomeRep nodes hp.cells.val) ([eval.outcome.Outcome.Val vi] ++ outs.val)
                (Outcome.val (Value.inst jj) :: oks) :=
              .cons (.val hvr) (hou.imp fun _ _ ho => outcomeMono hext ho)
            have hh := List.rel_append hos1 this
            simpa [List.append_assoc] using hh
        · obtain ⟨⟨vi, hp⟩, hv, hgv, hvr⟩ := spec_imp_exists
            (value_inst_spec h1 ii jj hwf1 hlen1' hI1)
          rw [hv]
          simp only [Std.bind_ok, uncurry]
          have hnot : ii ∉ rowIds (items.val.take j.val) := fun hm => hfound (hex ii hm)
          have hhp := hgv.1
          have hcard : (rowIds (items.val.take j.val) ++ [ii]).toFinset.card =
              (rowIds (items.val.take j.val)).toFinset.card + 1 := by
            have hins : (rowIds (items.val.take j.val) ++ [ii]).toFinset =
                insert ii (rowIds (items.val.take j.val)).toFinset := by
              ext a; simp
            rw [hins, Finset.card_insert_of_notMem (by simpa using hnot)]
          have hg' : Grew nodes heap hp (k + 1) := by
            have := hg.trans hgv
            exact this
          step as ⟨os2, hos2⟩
          have hcap2 : os2.val.length + (outs.val.length - (0#usize).val) ≤ Usize.max := by
            have := hou.length_eq
            simp only [List.length_append, List.length_cons] at hbound
            rw [hos2]; simp only [List.length_append, List.length_singleton]; simp; omega
          obtain ⟨os3, h3, h3'⟩ := spec_imp_exists (item_copy_loop1_spec outs os2 0#usize (by simp) hcap2)
          rw [h3]
          simp only [Std.bind_ok]
          step as ⟨j', hj'⟩
          refine ⟨⟨k + 1, hg', ?_, ?_, by scalar_tac, ?_⟩, by scalar_tac⟩
          · rw [hj', hrt, hcard]; omega
          · rw [hj', hrt]
            intro i hi
            rcases List.mem_append.mp hi with hi | hi
            · obtain ⟨jc, hjc⟩ := hex i hi
              exact ⟨jc, getElem?_ext hhp hjc⟩
            · simp only [List.mem_singleton] at hi
              rw [hi]
              cases hvr with
              | @inst _ jv _ hcv hjv =>
                have hI2 : InstanceRep nodes hp.cells.val ii.val jj := instanceMono hhp hI1
                have := hg'.2.1.2.2.2.2.2.1 _ _ _ hjv hI2
                have e1 : jv = ii := UScalar.eq_of_val_eq this
                subst e1
                exact ⟨_, hcv⟩
          · rw [h3', hos2, hj', htake]
            simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
              List.append_nil]
            have hmono : HeapExtends h1 hp := hhp
            have : List.Forall₂ (OutcomeRep nodes hp.cells.val) ([eval.outcome.Outcome.Val vi] ++ outs.val)
                (Outcome.val (Value.inst jj) :: oks) :=
              .cons (.val hvr) (hou.imp fun _ _ ho => outcomeMono (hext.trans hhp) ho)
            have hh := List.rel_append (hos1.imp fun _ _ ho => outcomeMono hhp ho) this
            simpa [List.append_assoc] using hh
      | NoValue o =>
        obtain ⟨o', hor, rfl⟩ := hrep
        simp only
        obtain ⟨o2, h2, h2'⟩ := spec_imp_exists (s1_copy_outcome o)
        rw [h2]
        simp only [Std.bind_ok]
        subst h2'
        have hcap1 : os1.val.length < Usize.max := by
          simp only [List.length_append, List.length_singleton] at hbound; omega
        step as ⟨os2, hos2⟩
        step as ⟨j', hj'⟩
        refine ⟨⟨k, hg, ?_, ?_, by scalar_tac, ?_⟩, by scalar_tac⟩
        · rw [hj', hrt]; simp only [rowIds, List.filterMap_cons, List.filterMap_nil,
            List.append_nil]
          exact hk
        · rw [hj', hrt]; simp only [rowIds, List.filterMap_cons, List.filterMap_nil,
            List.append_nil]
          exact hex
        · rw [hos2, hj', htake]
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
          have hh := List.rel_append hos1 (List.Forall₂.cons (outcomeMono hext hor) List.Forall₂.nil)
          simpa using hh
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hj2 : j.val = items.val.length := by scalar_tac
      refine ⟨(Grew.mono hg ?_), ?_⟩
      · have := hk
        rw [hj2, List.take_length] at this
        exact this
      · rw [hj2, hl, List.take_length] at hos1
        exact hos1
  · refine ⟨0, Grew.refl hwf, ?_, ?_, by simp, ?_⟩
    · simp
    · simp [rowIds]
    · simp [alloc.vec.Vec.new]

theorem item_outcomes_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (items : Slice eval.steps_lists.Item) (iss : List (List Outcome))
    (hwf : WfHeap nodes heap.cells.val)
    (hlen : heap.cells.val.length + (rowIds items.val).toFinset.card < Usize.max)
    (hit : List.Forall₂ (ItemRep nodes heap.cells.val) items.val iss)
    (hcap : iss.flatten.length < Usize.max) :
    eval.steps_lists.item_outcomes heap items ⦃ r =>
      Grew nodes heap r.2 (rowIds items.val).toFinset.card ∧
        List.Forall₂ (OutcomeRep nodes r.2.cells.val) r.1.val iss.flatten ⦄ := by
  unfold eval.steps_lists.item_outcomes
  exact item_outcomes_loop_spec heap items iss hwf hlen hit hcap

end Lemma.Link.Lists
