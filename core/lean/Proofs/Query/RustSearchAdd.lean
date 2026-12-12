module

public import Proofs.Query.RustSearchFold
public import Proofs.Query.RustSearchChoices

/-! Part C7a of goal 5 (the `search` loop): `Gathered::add` of `astep.rs`, a branch that gives an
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
  have hlen : reads.val.length = πs.length := hr.length_eq
  unfold eval.query.astep.Gathered.add
  obtain ⟨r, hrr, C, hC, hCs⟩ := spec_imp_exists (rep_add_spec hw
    (fun x y => @decide (x = y) (Classical.propDecidable _)) (fun i j x y hx hy => by
      simp only [decide_eq_true_eq]
      constructor
      · rintro rfl
        exact usize_ext (valueRep_inj hw _ _ _ hx hy)
      · rintro rfl
        exact valueRep_fun' _ _ _ hx hy) h.1 ho hroom)
  rw [hrr, bind_ok]
  have h0 : GatheredRep nodes heap { g with rep := r } C rs any := ⟨hC, h.2.1, h.2.2⟩
  have key : eval.query.astep.Gathered.add_loop { g with rep := r } reads 0#usize ⦃ g1 =>
      GatheredRep nodes heap g1 C (readsAdd rs πs) any ⦄ := by
    unfold eval.query.astep.Gathered.add_loop
    apply loop.spec_decr_nat
      (measure := fun q : eval.query.astep.Gathered × Usize => πs.length - q.2.val)
      (inv := fun q => q.2.val ≤ πs.length ∧
        GatheredRep nodes heap q.1 C (readsAdd rs (πs.take q.2.val)) any)
    · rintro ⟨g1, k⟩ ⟨hk, hg1⟩
      dsimp only at hk hg1 ⊢
      unfold eval.query.astep.Gathered.add_loop.body
      by_cases hlt : k < Slice.len reads
      · have hlt' : k.val < πs.length := by
          have := Slice.len_val reads
          rw [← hlen]; scalar_tac
        obtain ⟨ρ, hρ⟩ : ∃ ρ, πs[k.val]? = some ρ := ⟨_, List.getElem?_eq_getElem hlt'⟩
        obtain ⟨p, hpe, hpr⟩ := Lists.forall₂_getElem?_right hr hρ
        have htake : πs.take (k.val + 1) = πs.take k.val ++ [ρ] := by
          rw [List.take_add_one, hρ]; rfl
        have hrl : (readsAdd rs (πs.take k.val)).length + 2 ≤ Usize.max := by
          have := length_readsAdd_take h.2.1.2.1 πs k.val
          omega
        simp only [hlt, ↓reduceIte, Lists.slice_index_ok _ _ _ hpe, bind_ok]
        obtain ⟨g2, hg2, hg2r, -⟩ := spec_imp_exists (gathered_read_spec hn hw hg1 hpr hrl)
        rw [hg2, bind_ok]
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
        rw [hk1, bind_ok, spec_ok]
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        dsimp only
        rw [hk1', htake, readsAdd_append]
        exact ⟨⟨by omega, hg2r⟩, by omega⟩
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hge : πs.length ≤ k.val := by
          have := Slice.len_val reads
          rw [← hlen]; scalar_tac
        rw [List.take_of_length_le hge] at hg1
        exact hg1
    · exact ⟨by simp, by simpa [readsAdd] using h0⟩
  refine spec_bind key ?_
  intro g1 hg1
  rw [spec_ok]
  exact ⟨C, ⟨hg1.1, hg1.2.1, rfl⟩, hCs⟩

end Lemma.Link.QuerySearch

namespace Lemma.Link.QuerySearch

open Lemma.Link.MemoSpec Lemma.Link.HeapSpec

/-- **The fixed entries of `search`** (its first loop): pushed in order on the new memo, which then
holds them and no frame, with the mark of the fixed entries (`Lemma.Bytes.MemoHigh`). -/
theorem search_loop0_spec (fixed : Slice eval.outcome.Entry)
    (hnd : (fixed.val.map (·.place)).Nodup) (hroom : fixed.val.length + 2 ≤ Usize.max)
    {m0 : eval.outcome.Memo} (h0 : m0.entries.val = [] ∧ MemoOrd m0)
    (hH0 : Lemma.Bytes.MemoHigh m0 0) :
    eval.query.astep.search_loop0 fixed m0 0#usize ⦃ m => MemoAt m fixed.val [] ∧
      Lemma.Bytes.MemoHigh m fixed.val.length ⦄ := by
  unfold eval.query.astep.search_loop0
  apply loop.spec_decr_nat
    (measure := fun q : eval.outcome.Memo × Usize => fixed.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ fixed.val.length ∧ q.1.entries.val = fixed.val.take q.2.val ∧
      MemoOrd q.1 ∧ Lemma.Bytes.MemoHigh q.1 q.2.val)
  · rintro ⟨m, k⟩ ⟨hk, he, ho, hH⟩
    dsimp only at hk he ho hH ⊢
    unfold eval.query.astep.search_loop0.body
    by_cases hlt : k < Slice.len fixed
    · have hlt' : k.val < fixed.val.length := by
        have := Slice.len_val fixed
        scalar_tac
      obtain ⟨e, hee⟩ : ∃ e, fixed.val[k.val]? = some e := ⟨_, List.getElem?_eq_getElem hlt'⟩
      simp only [hlt, ↓reduceIte, Lists.slice_index_ok _ _ _ hee, bind_ok]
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
      obtain ⟨m1, hm1, hm1e, hm1o, hm1H⟩ := spec_imp_exists (push_high_spec m e ho hnew (by
        omega) hH)
      rw [hml, max_eq_right (by omega)] at hm1H
      rw [hm1, bind_ok]
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      rw [hk1, bind_ok, spec_ok]
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      dsimp only
      rw [hk1', htake, hm1e, he]
      exact ⟨⟨by omega, rfl, hm1o, hk1' ▸ hm1H⟩, by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : fixed.val.length ≤ k.val := by
        have := Slice.len_val fixed
        scalar_tac
      rw [List.take_of_length_le hge] at he
      refine ⟨⟨ho, by rw [he]; exact hnd, [], by rw [he, List.append_nil], .nil⟩,
        hH.mono (by omega)⟩
  · exact ⟨by simp, by rw [h0.1]; simp, h0.2, hH0⟩

end Lemma.Link.QuerySearch
