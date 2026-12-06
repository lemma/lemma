module
public import Proofs.Steps.KeyedMarks
public import Proofs.Steps.KeyedCell

/-! The requirements that `keyed_rows` raises: the empty key parts and the keys that conflict with
the key of another row. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir

theorem kd_req_empties_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (empties : alloc.vec.Vec Usize) (L : List Value)
    (hE : List.Forall₂ (ValueRep nodes heap) (ids empties) L)
    (reqs : alloc.vec.Vec eval.heap.Requirement) (R : List Requirement)
    (hr : List.Forall₂ (RequirementRep nodes heap) reqs.val R) (i : Usize)
    (hi : i.val ≤ empties.val.length)
    (hb : reqs.val.length + (empties.val.length - i.val) ≤ Usize.max) :
    eval.keyed.keyed_rows_loop0 empties reqs i ⦃ r =>
      List.Forall₂ (RequirementRep nodes heap) r.val (R ++ (L.drop i.val).map .keyContainsValue) ⦄ := by
  have hlen : L.length = empties.val.length := by simpa [ids] using hE.length_eq.symm
  unfold eval.keyed.keyed_rows_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.heap.Requirement × Usize) => empties.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ empties.val.length ∧
      q.1.val.length + (empties.val.length - q.2.val) ≤ Usize.max ∧
      ∃ R', List.Forall₂ (RequirementRep nodes heap) q.1.val R' ∧
        R' ++ (L.drop q.2.val).map .keyContainsValue = R ++ (L.drop i.val).map .keyContainsValue)
  · rintro ⟨c, j⟩ ⟨hj, hcb, R', hc, hR'⟩
    simp only at hj hcb hc hR' ⊢
    unfold eval.keyed.keyed_rows_loop0.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < empties.val.length := by
        have h1 : j.val < (alloc.vec.Vec.len empties).val := hlt
        simpa [alloc.vec.Vec.len_val] using h1
      step as ⟨x, hx⟩
      have hxr : ValueRep nodes heap x.val L[j.val] := by
        obtain ⟨_, h⟩ := kd_forall₂_getElem hE (j := j.val) (by simpa [ids] using hlt')
        simpa [ids, hx] using h
      have hdrop : L.drop j.val = L[j.val] :: L.drop (j.val + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hcl : c.val.length < Usize.max := by omega
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      have hl' : c'.val.length = c.val.length + 1 := by simp [hc']
      refine ⟨by omega, by omega, ?_, by omega⟩
      refine ⟨R' ++ [.keyContainsValue L[j.val]], ?_, ?_⟩
      · rw [hc']
        exact List.rel_append hc (.cons hxr .nil)
      · rw [hj', ← hR', hdrop, List.map_cons]
        simp only [List.append_assoc, List.singleton_append]
    · have hlt' : ¬ j.val < empties.val.length := by
        intro h1; apply hlt
        show j.val < (alloc.vec.Vec.len empties).val
        simpa [alloc.vec.Vec.len_val] using h1
      simp only [spec_ok]
      have h0 : L.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [h0] at hR'
      simp only [List.map_nil, List.append_nil] at hR'
      rw [← hR']
      exact hc
  · exact ⟨hi, hb, R, hr, rfl⟩

theorem kd_req_keys_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (rows : alloc.vec.Vec eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (conflicting : alloc.vec.Vec Usize) (hc : ∀ i ∈ conflicting.val, i.val < rows.val.length)
    (reqs : alloc.vec.Vec eval.heap.Requirement) (R : List Requirement)
    (hr : List.Forall₂ (RequirementRep nodes heap) reqs.val R) (p : Usize)
    (hp : p.val ≤ conflicting.val.length)
    (hb : reqs.val.length + (conflicting.val.length - p.val) ≤ Usize.max) :
    eval.keyed.keyed_rows_loop1 rows vs conflicting reqs p ⦃ r =>
      List.Forall₂ (RequirementRep nodes heap) r.val
        (R ++ (conflicting.val.drop p.val).map fun i => .keysDistinct (kdKeyOf rl i.val)) ⦄ := by
  unfold eval.keyed.keyed_rows_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.heap.Requirement × Usize) =>
      conflicting.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ conflicting.val.length ∧
      q.1.val.length + (conflicting.val.length - q.2.val) ≤ Usize.max ∧
      ∃ R', List.Forall₂ (RequirementRep nodes heap) q.1.val R' ∧
        R' ++ (conflicting.val.drop q.2.val).map (fun i => .keysDistinct (kdKeyOf rl i.val)) =
          R ++ (conflicting.val.drop p.val).map (fun i => .keysDistinct (kdKeyOf rl i.val)))
  · rintro ⟨c, j⟩ ⟨hj, hcb, R', hcr, hR'⟩
    simp only at hj hcb hcr hR' ⊢
    unfold eval.keyed.keyed_rows_loop1.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < conflicting.val.length := by
        have h1 : j.val < (alloc.vec.Vec.len conflicting).val := hlt
        simpa [alloc.vec.Vec.len_val] using h1
      step as ⟨i1, hq⟩
      have hi1 : i1.val < rows.val.length := by
        rw [hq]; exact hc _ (List.getElem_mem hlt')
      obtain ⟨I1, ks1, hrl1, -, hs1, hks1⟩ := kd_rowsRep_get hrows i1.val hi1
      step as ⟨r1, hr1⟩
      subst hr1
      step with kd_key_of_spec vs rows.val[i1.val] (by simpa using hs1) as ⟨s1, hs1v⟩
      step with kd_copy_ids_spec s1 as ⟨v, hv⟩
      have hcl : c.val.length < Usize.max := by omega
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      have hl' : c'.val.length = c.val.length + 1 := by simp [hc']
      have hdrop : conflicting.val.drop j.val =
          conflicting.val[j.val] :: conflicting.val.drop (j.val + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hkey : kdKeyOf rl conflicting.val[j.val].val = ks1 := by
        rw [← hq]; simp [kdKeyOf, hrl1]
      refine ⟨by omega, by omega, ?_, by omega⟩
      refine ⟨R' ++ [.keysDistinct (kdKeyOf rl conflicting.val[j.val].val)], ?_, ?_⟩
      · rw [hc']
        refine List.rel_append hcr (.cons ?_ .nil)
        simp only [RequirementRep, ids, hv, hs1v, hkey]
        exact hks1
      · rw [hj', ← hR', hdrop, List.map_cons]
        simp only [List.append_assoc, List.singleton_append]
    · have hlt' : ¬ j.val < conflicting.val.length := by
        intro h1; apply hlt
        show j.val < (alloc.vec.Vec.len conflicting).val
        simpa [alloc.vec.Vec.len_val] using h1
      simp only [spec_ok]
      have h0 : conflicting.val.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [h0] at hR'
      simp only [List.map_nil, List.append_nil] at hR'
      rw [← hR']
      exact hcr
  · exact ⟨hp, hb, R, hr, rfl⟩

end Lemma.Proofs
