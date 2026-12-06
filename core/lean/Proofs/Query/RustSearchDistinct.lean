module

public import Proofs.Query.RustSearchGather
public import Proofs.Query.RustSearchMember
public import Proofs.Query.RustSearchJunction

/-! Part C7a of goal 5 (room_parts.md R1): `distinct` of `astep.rs` gives the places of a list
each once, in the order of their first occurrences: `List.eraseDups` (`andOrPlaces` for the
operands of `and` and `or`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir
open Lemma.Ir.AbsStep

open Classical in
theorem eraseDups_snoc (l : List Place) (x : Place) :
    (l ++ [x]).eraseDups = if x ∈ l then l.eraseDups else l.eraseDups ++ [x] := by
  rw [List.eraseDups_append]
  by_cases h : x ∈ l
  · simp [h, List.removeAll]
  · simp [h, List.removeAll, List.eraseDups_cons]

open Classical in
/-- **`distinct`**: the places each once, in the order of their first occurrences. -/
theorem distinct_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {ps : Slice eval.outcome.Place}
    {πs : List Place} (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs)
    (hroom : πs.length + 2 ≤ Usize.max) :
    eval.query.astep.distinct ps ⦃ r => List.Forall₂ (PlaceRep nodes heap) r.val πs.eraseDups ⦄ := by
  have hlen : ps.val.length = πs.length := hp.length_eq
  unfold eval.query.astep.distinct
  obtain ⟨t0, ht0, he0, hw0⟩ := QueryWorld.keyTable_new_ok
  rw [ht0, bind_ok]
  unfold eval.query.astep.distinct_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.outcome.Place × eval.table.KeyTable × Usize =>
      πs.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ πs.length ∧
      SeenRep nodes heap q.1.val q.2.1 (πs.take q.2.2.val).eraseDups)
  · rintro ⟨v, t, k⟩ ⟨hk, hs⟩
    dsimp only at hk hs ⊢
    unfold eval.query.astep.distinct_loop.body
    by_cases hlt : k < Slice.len ps
    · have hlt' : k.val < πs.length := by
        have := Slice.len_val ps
        rw [← hlen]; scalar_tac
      obtain ⟨ρ, hρ⟩ : ∃ ρ, πs[k.val]? = some ρ := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨p, hpe, hpr⟩ := Lists.forall₂_getElem?_right hp hρ
      have htake : πs.take (k.val + 1) = πs.take k.val ++ [ρ] := by
        rw [List.take_add_one, hρ]; rfl
      have hel : (πs.take k.val).eraseDups.length ≤ k.val := by
        have := ((nodup_eraseDups (πs.take k.val)).subperm
          (fun x hx => List.mem_eraseDups.mp hx)).length_le
        simp only [List.length_take] at this
        omega
      have hvl : v.val.length = (πs.take k.val).eraseDups.length := hs.1.length_eq
      simp only [hlt, ↓reduceIte, Lists.slice_index_ok _ _ _ hpe, bind_ok]
      obtain ⟨⟨b, t1⟩, hins, hin, hnin⟩ := spec_imp_exists (seen_insert_spec hn hw hs hpr
        (alloc.vec.Vec.len v) (alloc.vec.Vec.len_val _) (by omega))
      simp only [hins, bind_ok, Std.uncurry_apply_pair]
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      by_cases hm : ρ ∈ (πs.take k.val).eraseDups
      · obtain ⟨rfl, rfl⟩ := hin hm
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hk1, spec_ok]
        rw [hk1']
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [htake, eraseDups_snoc, ite_eq_left (List.mem_eraseDups.mp hm)]
        exact hs
      · obtain ⟨rfl, hs'⟩ := hnin hm
        obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v p (by omega))
        simp only [↓reduceIte, hv1, bind_ok, hk1, spec_ok]
        rw [hk1']
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [htake, eraseDups_snoc, ite_eq_right (fun h => hm (List.mem_eraseDups.mpr h)), hv1v]
        exact hs'
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : πs.length ≤ k.val := by
        have := Slice.len_val ps
        rw [← hlen]; scalar_tac
      rw [List.take_of_length_le hge] at hs
      exact hs.1
  · exact ⟨by simp, seenRep_nil he0 hw0⟩

end Lemma.Link.QuerySearch
