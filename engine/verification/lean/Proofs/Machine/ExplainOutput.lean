module
public import Proofs.Machine.ExplainWalk
public import Specification.Ir.ExplanationStorage

/-! Restore the reached entries to memo order without copying any read list. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Link.HeapSpec Lemma.Ir Lemma.Machine.OrderKeys

/-- The output of the explanation: each entry visited, in the order `order`, with its place, its
outcome and the places its rule reads. -/
theorem explain_out_spec {ctx : eval.context.Ctx} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} {h0 heapF : eval.heap.Heap} {named : NamedModel} {W : Nat}
    (F : WalkFix named ctx c memo es h0 W)
    (hext : HeapExtends h0 heapF) {D : List Nat} (indices : Slice Usize)
    (reads_of : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place))
    (hind : indices.val.map (·.val) = D)
    (hro : List.Forall₂ (fun (rs : alloc.vec.Vec eval.outcome.Place) j => ∃ e, es[j]? = some e ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heapF) rs.val e.reads) reads_of.val D)
    (order : Slice Usize) (hperm : (order.val.map (·.val)).Perm (List.range D.length)) :
    eval.machine.assemble memo indices reads_of order
      (alloc.vec.Vec.new eval.outcome.Explained) ⦃ xs =>
      xs.val.length = D.length ∧
      List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val heapF) xs.val
        (entriesAt es (order.val.map (keyOf indices.val))) ⦄ := by
  have nd := hperm.nodup_iff.mpr (List.nodup_range)
  have length : order.val.length = D.length := by simpa using hperm.length_eq
  unfold eval.machine.assemble
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
        alloc.vec.Vec eval.outcome.Explained × Usize => order.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ order.val.length ∧ q.2.1.val.length = q.2.2.val ∧
      (∀ j, q.2.2.val ≤ j → ∀ a, order.val[j]? = some a →
        q.1.val[a.val]? = reads_of.val[a.val]?) ∧
      List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val heapF) q.2.1.val
        (entriesAt es ((order.val.take q.2.2.val).map (keyOf indices.val))))
  · rintro ⟨remaining,xs,k⟩ ⟨hk,hcount,future,hxs⟩
    dsimp only at hk hcount future hxs ⊢
    unfold eval.machine.assemble_loop.body
    have hlen : (Slice.len order).val = order.val.length := Slice.len_val order
    by_cases hlt : k < Slice.len order
    · have hlt' : k.val < order.val.length := by rw [← hlen]; exact hlt
      simp only [hlt, ↓reduceIte]
      obtain ⟨a, hak⟩ : ∃ a, order.val[k.val]? = some a := ⟨_, List.getElem?_eq_getElem hlt'⟩
      have haD : a.val < D.length := List.mem_range.mp
        (hperm.mem_iff.mp (List.mem_map_of_mem (f := (·.val)) (List.mem_of_getElem? hak)))
      obtain ⟨i1, hi1⟩ : ∃ i1, indices.val[a.val]? = some i1 := by
        have hl : indices.val.length = D.length := by rw [← hind, List.length_map]
        exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hd : D[a.val]? = some i1.val := by rw [← hind, List.getElem?_map, hi1]; rfl
      obtain ⟨rsv, hrsv⟩ : ∃ rsv, reads_of.val[a.val]? = some rsv := by
        have hl : reads_of.val.length = D.length := List.Forall₂.length_eq hro
        exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨d,hd',e,he,hrs⟩ := Lemma.Ir.forall₂_getElem? hro hrsv
      rw [hd, Option.some.injEq] at hd'
      subst d
      obtain ⟨x,hx,hpe,hxo⟩ := Lemma.Link.forall₂_getElem?' (walk_memo F hext).1 he
      have current := (future k.val le_rfl a hak).trans hrsv
      rw [slice_index_ok hak, bind_ok, slice_index_ok hi1, bind_ok, vec_index_ok hx, bind_ok]
      simp only [alloc.vec.Vec.index_mut_slice_index]
      step with alloc.vec.Vec.index_mut_usize_spec remaining a
        (List.getElem?_eq_some_iff.mp current).1 as ⟨read,back,hread,hback⟩
      have readEq : read = rsv := by
        have someEq := List.getElem?_eq_some_iff.mp current
        exact hread.trans someEq.2
      rw [readEq]
      subst back
      have hxsl : xs.val.length < Usize.max := by have := order.property; omega
      step with alloc.vec.Vec.push_spec xs
        ({ place := x.place, outcome := x.outcome, reads := rsv } : eval.outcome.Explained) hxsl as
        ⟨xs1, hxs1⟩
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize)
        (by have := order.property; simp; omega)
      rw [hk1, bind_ok, spec_ok]
      dsimp only
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      refine ⟨by omega, by simp [hxs1, hk1', hcount], ?_, ?_, by omega⟩
      · intro j hj b hb
        have diff : b.val ≠ a.val := by
          intro same
          have bAt : (order.val.map (·.val))[j]? = some b.val := by simp [hb]
          have aAt : (order.val.map (·.val))[k.val]? = some a.val := by simp [hak]
          have first := List.getElem?_eq_some_iff.mp bAt
          have second := List.getElem?_eq_some_iff.mp aAt
          have := (nd.getElem_inj_iff).mp
            (first.2.trans (same.trans second.2.symm))
          omega
        simpa [List.getElem?_set, Ne.symm diff, diff] using future j (by omega) b hb
      rw [hxs1, hk1', List.take_add_one, hak]
      simp only [Option.toList_some, List.map_append, List.map_singleton]
      rw [keyOf_of hi1, entriesAt_snoc he]
      refine List.rel_append hxs (List.Forall₂.cons ⟨hpe, hxo, ?_⟩ List.Forall₂.nil)
      exact hrs
    · have hge : k.val = order.val.length := by
        have : ¬ k.val < (Slice.len order).val := hlt
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      rw [hge, List.take_length] at hxs
      exact ⟨by omega, hxs⟩
  · exact ⟨by simp, by simp, by intros; rfl, by simp [entriesAt]⟩

end Lemma.Machine
