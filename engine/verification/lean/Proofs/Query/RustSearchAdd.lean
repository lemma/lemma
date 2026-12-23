module

public import Proofs.Query.RustSearchFold
public import Proofs.Query.RustSearchChoices
public import Proofs.Query.RustOutcome

/-! `Gathered::add` of `astep.rs`, a branch that gives an
outcome from the places it read: the rep joined with the outcome, the reads added each once in the
order read (`readsAdd`), and `any` set. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir

open Classical in
/-- **`Gathered::add`**. -/
theorem gathered_add_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {g : eval.query.astep.Gathered} {a : ARep}
    {rs : List Place} {any : Bool} (h : GatheredRep nodes heap g a rs any)
    {reads : Slice eval.outcome.Place} {πs : List Place}
    (hr : List.Forall₂ (PlaceRep nodes heap) reads.val πs)
    {o : eval.outcome.Outcome} {O : Outcome} (ho : OutcomeRep nodes heap o O)
    (hroom : a.size + 3 ≤ Usize.max) (hroomr : (readsAdd rs πs).length + 2 ≤ Usize.max) :
    eval.query.astep.Gathered.add g heap reads o ⦃ g' => ∃ C,
      GatheredRep nodes heap g' C (readsAdd rs πs) true ∧
      ARep.Same C (ARep.join (fun x y => @decide (x = y) (Classical.propDecidable _)) a
        (ARep.ofOutcome O)) ⦄ := by
  obtain ⟨r, hrr, C, hC, hCs⟩ := spec_imp_exists (rep_add_spec hw
    (fun x y => @decide (x = y) (Classical.propDecidable _)) (fun i j x y hx hy => by
      simp only [decide_eq_true_eq]
      constructor
      · rintro rfl
        exact usize_ext (valueRep_inj hw _ _ _ hx hy)
      · rintro rfl
        exact valueRep_fun' _ _ _ hx hy) h.1 ho hroom)
  have call := direct_copy_result (call := eval.query.table.Rep.try_add directIds heap g.rep o ()) hrr
  have h0 : GatheredRep nodes heap { g with rep := r } C rs any := ⟨hC, h.2.1, h.2.2⟩
  obtain ⟨_,read,g1,rfl,hg1,-⟩ := spec_imp_exists (try_read_places_exact hn hw hr h0 hroomr)
  simp only [eval.query.astep.Gathered.add,eval.query.astep.Gathered.try_add,call,read,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied,spec_ok]
  exact ⟨C, ⟨hg1.1, hg1.2.1, rfl⟩, hCs⟩

end Lemma.Link.QuerySearch

namespace Lemma.Link.QuerySearch

open Lemma.Link.MemoSpec Lemma.Link.HeapSpec

/-- **The fixed entries of `search`** (its first loop): pushed in order on the new memo, which then
holds them and no frame. -/
theorem fixed_entries {M : Type} (b : eval.query.astep.ChoiceBuffer M)
    (fixed : Slice eval.outcome.Entry)
    (active : M → Prop) (denied : M → eval.storage.Stop → Prop)
    (publish : ∀ s (m : eval.outcome.Memo) (e : eval.outcome.Entry) out,
      active s → m.entries.val.length < fixed.val.length → MemoOrd m →
      (∀ (k : Nat) (x : eval.outcome.Entry), m.entries.val[k]? = some x → x.place ≠ e.place) → m.push e = ok out →
      ∃ next, (b.publish s m e = ok (.Ok (),next,out) ∧ active next) ∨
        ∃ reason, b.publish s m e = ok (.Err reason,next,m) ∧ denied next reason)
    (hnd : (fixed.val.map (·.place)).Nodup) (hroom : fixed.val.length + 2 ≤ Usize.max)
    {m0 : eval.outcome.Memo} (h0 : m0.entries.val = [] ∧ MemoOrd m0)
    (state : M) (start : active state) :
    eval.query.astep.search_memo_loop b fixed state m0 0#usize ⦃ r => match r.1 with
      | .Ok memo => active r.2 ∧
        eval.query.astep.search_memo_loop plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepChoiceBuffer
          fixed () m0 0#usize = ok (.Ok memo,()) ∧ MemoAt memo fixed.val []
      | .Err reason => denied r.2 reason ⦄ := by
  generalize first : eval.query.astep.search_memo_loop
    plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepChoiceBuffer fixed () m0 0#usize = direct
  unfold eval.query.astep.search_memo_loop
  apply loop.spec_decr_nat
    (measure := fun q : M × eval.outcome.Memo × Usize => fixed.val.length - q.2.2.val)
    (inv := fun q => active q.1 ∧
      eval.query.astep.search_memo_loop plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepChoiceBuffer
        fixed () q.2.1 q.2.2 = direct ∧ q.2.2.val ≤ fixed.val.length ∧ q.2.1.entries.val = fixed.val.take q.2.2.val ∧
      MemoOrd q.2.1)
  · rintro ⟨s, m, k⟩ ⟨ready,same,hk, he, ho⟩
    dsimp only at ready hk he ho ⊢
    unfold eval.query.astep.search_memo_loop at same
    rw [loop.eq_1] at same
    dsimp only [uncurry,eval.query.astep.search_memo_loop.body] at same
    unfold eval.query.astep.search_memo_loop.body
    by_cases hlt : ¬ k ≥ Slice.len fixed
    · have hlt' : k.val < fixed.val.length := by
        have := Slice.len_val fixed
        scalar_tac
      obtain ⟨e, hee⟩ : ∃ e, fixed.val[k.val]? = some e := ⟨_, List.getElem?_eq_getElem hlt'⟩
      simp only [hlt, ↓reduceIte, Lemma.Link.typ_slice_index _ _ _ hee, bind_ok]
      have htake : fixed.val.take (k.val + 1) = fixed.val.take k.val ++ [e] := by
        rw [List.take_add_one, hee]; rfl
      have hnew : ∀ (i : Nat) (e' : eval.outcome.Entry), m.entries.val[i]? = some e' →
          e'.place ≠ e.place := by
        intro i e' hi hpl
        have hd : ((fixed.val.take k.val).map (·.place) ++
            (fixed.val.drop k.val).map (·.place)).Nodup := by
          rw [← List.map_append, List.take_append_drop]; exact hnd
        have hx : e'.place ∈ (fixed.val.take k.val).map (·.place) :=
          List.mem_map.mpr ⟨e', by rw [← he]; exact List.mem_of_getElem? hi, rfl⟩
        have h0' : (fixed.val.drop k.val)[0]? = some e := by
          rw [List.getElem?_drop]; simpa using hee
        have hy : e.place ∈ (fixed.val.drop k.val).map (·.place) :=
          List.mem_map.mpr ⟨e, List.mem_of_getElem? h0', rfl⟩
        rw [hpl] at hx
        exact List.disjoint_of_nodup_append hd hx hy
      have hml : m.entries.val.length = k.val := by
        rw [he]; simp only [List.length_take]; omega
      obtain ⟨m1, hm1, hm1e, hm1o⟩ := spec_imp_exists (push_ord_spec m e ho hnew (by
        omega))
      obtain ⟨next,⟨call,live⟩ | ⟨reason,call,stop⟩⟩ := publish s m e m1 ready (by omega) ho hnew hm1
      case inr =>
        simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,spec_ok,stop]
      simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      rw [hk1, bind_ok, spec_ok]
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      dsimp only
      rw [hk1', htake, hm1e, he]
      simp only [hlt,↓reduceIte,Lemma.Link.typ_slice_index _ _ _ hee,bind_ok,
        plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepChoiceBuffer.publish,
        hm1,uncurry,core.result.Result.Insts.CoreOpsTry.branch,hk1] at same
      exact ⟨⟨live,same,by omega, rfl, hm1o⟩, by omega⟩
    · simp only [not_not.mp hlt, ↓reduceIte, spec_ok]
      have hge : fixed.val.length ≤ k.val := by
        have := Slice.len_val fixed
        scalar_tac
      rw [List.take_of_length_le hge] at he
      simp only [not_not.mp hlt,↓reduceIte,bind_ok] at same
      exact ⟨ready,same.symm,ho, by rw [he]; exact hnd, [], by rw [he, List.append_nil], .nil⟩
  · exact ⟨start,first,by simp, by rw [h0.1]; simp, h0.2⟩

theorem search_memo_loop_spec (fixed : Slice eval.outcome.Entry)
    (hnd : (fixed.val.map (·.place)).Nodup) (hroom : fixed.val.length + 2 ≤ Usize.max)
    {m0 : eval.outcome.Memo} (h0 : m0.entries.val = [] ∧ MemoOrd m0) :
    eval.query.astep.search_memo_loop
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepChoiceBuffer fixed () m0 0#usize ⦃ r =>
      ∃ m, r = (.Ok m,()) ∧ MemoAt m fixed.val [] ⦄ := by
  refine spec_mono (fixed_entries plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepChoiceBuffer
    fixed (fun _ => True) (fun _ _ => False) ?_ hnd hroom h0 () trivial) ?_
  · intro s m e out _ _ _ _ push
    exact ⟨s,.inl ⟨by simp [plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepChoiceBuffer.publish,
      push],trivial⟩⟩
  · rintro ⟨r,⟨⟩⟩ h
    cases r with
    | Ok m => exact ⟨m,rfl,h.2.2⟩
    | Err reason => exact False.elim h

end Lemma.Link.QuerySearch
