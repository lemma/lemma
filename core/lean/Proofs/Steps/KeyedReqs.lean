module
public import Proofs.Steps.KeyedPairs
public import Proofs.Steps.KeyedCell

/-! The requirements that `keyed_rows` raises: the empty key parts and the pairs of conflicting
keys. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir

theorem kd_req_empties_spec {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (empties : alloc.vec.Vec Usize) (L : List Value)
    (hE : List.Forall₂ (ValueRep nodes cells) (ids empties) L)
    (reqs : alloc.vec.Vec eval.heap.Req) (R : List Requirement)
    (hr : List.Forall₂ (ReqRep nodes cells) reqs.val R) (i : Usize)
    (hi : i.val ≤ empties.val.length)
    (hb : reqs.val.length + (empties.val.length - i.val) ≤ Usize.max) :
    eval.keyed.keyed_rows_loop0 empties reqs i ⦃ r =>
      List.Forall₂ (ReqRep nodes cells) r.val (R ++ (L.drop i.val).map .keyContainsValue) ⦄ := by
  have hlen : L.length = empties.val.length := by simpa [ids] using hE.length_eq.symm
  unfold eval.keyed.keyed_rows_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.heap.Req × Usize) => empties.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ empties.val.length ∧
      q.1.val.length + (empties.val.length - q.2.val) ≤ Usize.max ∧
      ∃ R', List.Forall₂ (ReqRep nodes cells) q.1.val R' ∧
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
      have hxr : ValueRep nodes cells x.val L[j.val] := by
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

theorem kd_req_pairs_spec {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (rows : alloc.vec.Vec eval.heap.Row) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes cells rows.val rl)
    (pairs : alloc.vec.Vec (Usize × Usize)) (P : List (List Value × List Value))
    (hP : List.Forall₂ (KdPairRel rl) pairs.val P)
    (reqs : alloc.vec.Vec eval.heap.Req) (R : List Requirement)
    (hr : List.Forall₂ (ReqRep nodes cells) reqs.val R) (p : Usize)
    (hp : p.val ≤ pairs.val.length)
    (hb : reqs.val.length + (pairs.val.length - p.val) ≤ Usize.max) :
    eval.keyed.keyed_rows_loop1 rows pairs reqs p ⦃ r =>
      List.Forall₂ (ReqRep nodes cells) r.val
        (R ++ (P.drop p.val).map fun q => .keysDistinct q.1 q.2) ⦄ := by
  have hlen : P.length = pairs.val.length := hP.length_eq.symm
  unfold eval.keyed.keyed_rows_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.heap.Req × Usize) => pairs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ pairs.val.length ∧
      q.1.val.length + (pairs.val.length - q.2.val) ≤ Usize.max ∧
      ∃ R', List.Forall₂ (ReqRep nodes cells) q.1.val R' ∧
        R' ++ (P.drop q.2.val).map (fun q => .keysDistinct q.1 q.2) =
          R ++ (P.drop p.val).map (fun q => .keysDistinct q.1 q.2))
  · rintro ⟨c, j⟩ ⟨hj, hcb, R', hc, hR'⟩
    simp only at hj hcb hc hR' ⊢
    unfold eval.keyed.keyed_rows_loop1.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < pairs.val.length := by
        have h1 : j.val < (alloc.vec.Vec.len pairs).val := hlt
        simpa [alloc.vec.Vec.len_val] using h1
      step as ⟨i1, i2, hq⟩
      have hPj : KdPairRel rl (i1, i2) P[j.val] := by
        obtain ⟨_, h⟩ := kd_forall₂_getElem hP (j := j.val) hlt'
        simpa [hq] using h
      obtain ⟨Ia, Ib, ha, hb'⟩ := hPj
      simp only at ha hb'
      have ha' : i1.val < rows.val.length := by
        have := (List.getElem?_eq_some_iff.mp ha).1; rw [kd_rowsRep_length hrows]; exact this
      have hb'' : i2.val < rows.val.length := by
        have := (List.getElem?_eq_some_iff.mp hb').1; rw [kd_rowsRep_length hrows]; exact this
      obtain ⟨I1, ks1, hrl1, -, hks1⟩ := kd_rowsRep_get hrows i1.val ha'
      obtain ⟨I2, ks2, hrl2, -, hks2⟩ := kd_rowsRep_get hrows i2.val hb''
      rw [ha] at hrl1
      rw [hb'] at hrl2
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hrl1)
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hrl2)
      step as ⟨r1, hr1⟩
      step with kd_copy_ids_spec (alloc.vec.Vec.deref r1.key) as ⟨v, hv⟩
      step as ⟨r2, hr2⟩
      step with kd_copy_ids_spec (alloc.vec.Vec.deref r2.key) as ⟨v1, hv1⟩
      have hcl : c.val.length < Usize.max := by omega
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      have hl' : c'.val.length = c.val.length + 1 := by simp [hc']
      have hdrop : P.drop j.val = P[j.val] :: P.drop (j.val + 1) :=
        List.drop_eq_getElem_cons (by omega)
      refine ⟨by omega, by omega, ?_, by omega⟩
      refine ⟨R' ++ [.keysDistinct P[j.val].1 P[j.val].2], ?_, ?_⟩
      · rw [hc']
        refine List.rel_append hc (.cons ⟨?_, ?_⟩ .nil)
        · simp only [ids, hv, s1_deref_val, hr1]
          exact hks1
        · simp only [ids, hv1, s1_deref_val, hr2]
          exact hks2
      · rw [hj', ← hR', hdrop, List.map_cons]
        simp only [List.append_assoc, List.singleton_append]
    · have hlt' : ¬ j.val < pairs.val.length := by
        intro h1; apply hlt
        show j.val < (alloc.vec.Vec.len pairs).val
        simpa [alloc.vec.Vec.len_val] using h1
      simp only [spec_ok]
      have h0 : P.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [h0] at hR'
      simp only [List.map_nil, List.append_nil] at hR'
      rw [← hR']
      exact hc
  · exact ⟨hp, hb, R, hr, rfl⟩

end Lemma.Proofs
