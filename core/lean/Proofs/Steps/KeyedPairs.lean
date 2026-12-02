module
public import Proofs.Steps.KeyedLoops

/-! `conflict_pairs` of `core/src/eval/keyed.rs`: the indexes of the pairs of rows with
conflicting keys, as `conflictPairs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link

namespace Lemma.Proofs

open Lemma.Ir

/-- A pair of indexes of rows stands for a pair of keys. -/
def KdPairRel (rl : List (Instance × List Value)) (p : Usize × Usize) (q : List Value × List Value) :
    Prop :=
  ∃ I1 I2, rl[p.1.val]? = some (I1, q.1) ∧ rl[p.2.val]? = some (I2, q.2)

open Classical in
/-- The pairs of a key with the keys of later rows that conflict with it. -/
noncomputable def KdPairsOf (k : List Value) (l : List (Instance × List Value)) :
    List (List Value × List Value) :=
  (l.filter (fun s => decide (Conflict k s.2))).map (fun s => (k, s.2))

theorem kd_conflictPairs_cons (r : Instance × List Value) (rest : List (Instance × List Value)) :
    conflictPairs (r :: rest) = KdPairsOf r.2 rest ++ conflictPairs rest := rfl

theorem kd_rows_conflict_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap.cells.val rows.val rl) (i j : Usize) (Ii Ij : Instance)
    (ki kj : List Value) (hi : rl[i.val]? = some (Ii, ki)) (hj : rl[j.val]? = some (Ij, kj)) :
    eval.keyed.rows_conflict heap rows i j ⦃ r => (r = true ↔ Conflict ki kj) ⦄ := by
  have hlen : rows.val.length = rl.length := kd_rowsRep_length hrows
  have hi' : i.val < rows.val.length := by
    have := (List.getElem?_eq_some_iff.mp hi).1; omega
  have hj' : j.val < rows.val.length := by
    have := (List.getElem?_eq_some_iff.mp hj).1; omega
  unfold eval.keyed.rows_conflict
  step as ⟨r, hr⟩
  step as ⟨r1, hr1⟩
  obtain ⟨I, ks, hrl, hI, hks⟩ := kd_rowsRep_get hrows i.val hi'
  obtain ⟨I', ks', hrl', hI', hks'⟩ := kd_rowsRep_get hrows j.val hj'
  rw [hi] at hrl
  rw [hj] at hrl'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hrl)
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hrl')
  subst hr hr1
  apply kd_conflict_spec heap _ _ ki kj nodes
  · simpa [ids, s1_deref_val] using hks
  · simpa [ids, s1_deref_val] using hks'

theorem kd_with_conflicts_loop_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap.cells.val rows.val rl) (i : Usize) (Ii : Instance)
    (ki : List Value) (hi : rl[i.val]? = some (Ii, ki))
    (pairs : alloc.vec.Vec (Usize × Usize)) (L : List (List Value × List Value))
    (hp : List.Forall₂ (KdPairRel rl) pairs.val L) (j : Usize) (hj : j.val ≤ rows.val.length)
    (hb : pairs.val.length + (rows.val.length - j.val) ≤ Usize.max) :
    eval.keyed.with_conflicts_of_loop heap rows i pairs j ⦃ r =>
      List.Forall₂ (KdPairRel rl) r.val (L ++ KdPairsOf ki (rl.drop j.val)) ∧
      r.val.length ≤ pairs.val.length + (rows.val.length - j.val) ⦄ := by
  have hlen : rows.val.length = rl.length := kd_rowsRep_length hrows
  unfold eval.keyed.with_conflicts_of_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × Usize) × Usize) => rows.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rows.val.length ∧
      q.1.val.length + (rows.val.length - q.2.val) ≤ pairs.val.length + (rows.val.length - j.val) ∧
      q.1.val.length + (rows.val.length - q.2.val) ≤ Usize.max ∧
      ∃ L', List.Forall₂ (KdPairRel rl) q.1.val L' ∧
        L' ++ KdPairsOf ki (rl.drop q.2.val) = L ++ KdPairsOf ki (rl.drop j.val))
  · rintro ⟨c, j'⟩ ⟨hj', hcb0, hcb, L', hc, hL'⟩
    simp only at hj' hcb0 hcb hc hL' ⊢
    unfold eval.keyed.with_conflicts_of_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j'.val < rows.val.length := by simpa [Slice.len_val] using hlt
      obtain ⟨Ij, kj, hrlj, -, -⟩ := kd_rowsRep_get hrows j'.val hlt'
      have hdrop : rl.drop j'.val = (Ij, kj) :: rl.drop (j'.val + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
        have : rl[j'.val] = (Ij, kj) := by
          rw [List.getElem?_eq_getElem (by omega)] at hrlj
          exact Option.some.inj hrlj
        rw [this]
      step with kd_rows_conflict_spec heap rows rl hrows i j' Ii Ij ki kj hi hrlj as ⟨b, hb'⟩
      cases b with
      | true =>
        simp only [↓reduceIte]
        have hcf : Conflict ki kj := hb'.mp rfl
        have hcl : c.val.length < Usize.max := by omega
        step as ⟨c', hc'⟩
        step as ⟨k', hk'⟩
        have hl' : c'.val.length = c.val.length + 1 := by simp [hc']
        refine ⟨by omega, by omega, by omega, ?_, by omega⟩
        refine ⟨L' ++ [(ki, kj)], ?_, ?_⟩
        · rw [hc']
          exact List.rel_append hc (.cons ⟨Ii, Ij, hi, hrlj⟩ .nil)
        · have hf : KdPairsOf ki (rl.drop j'.val) =
              (ki, kj) :: KdPairsOf ki (rl.drop (j'.val + 1)) := by
            rw [hdrop]
            simp [KdPairsOf, hcf]
          rw [hk', ← hL', hf]
          simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcf : ¬ Conflict ki kj := fun h => by simpa using hb'.mpr h
        step as ⟨k', hk'⟩
        have hf : KdPairsOf ki (rl.drop j'.val) = KdPairsOf ki (rl.drop (j'.val + 1)) := by
          rw [hdrop]
          simp [KdPairsOf, hcf]
        refine ⟨by omega, by omega, by omega, ?_, by omega⟩
        refine ⟨L', hc, ?_⟩
        rw [hk', ← hL', hf]
    · have hlt' : ¬ j'.val < rows.val.length := by simpa [Slice.len_val] using hlt
      simp only [spec_ok]
      have h0 : rl.drop j'.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [h0] at hL'
      have hnil : KdPairsOf ki [] = [] := by simp [KdPairsOf]
      rw [hnil, List.append_nil] at hL'
      refine ⟨?_, by omega⟩
      rw [← hL']
      exact hc
  · exact ⟨hj, le_rfl, hb, L, hp, rfl⟩

theorem kd_with_conflicts_of_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap.cells.val rows.val rl) (i : Usize) (Ii : Instance)
    (ki : List Value) (hi : rl[i.val]? = some (Ii, ki))
    (found : alloc.vec.Vec (Usize × Usize)) (L : List (List Value × List Value))
    (hp : List.Forall₂ (KdPairRel rl) found.val L)
    (hb : found.val.length + (rows.val.length - (i.val + 1)) ≤ Usize.max) :
    eval.keyed.with_conflicts_of heap found rows i ⦃ r =>
      List.Forall₂ (KdPairRel rl) r.val (L ++ KdPairsOf ki (rl.drop (i.val + 1))) ∧
      r.val.length ≤ found.val.length + (rows.val.length - (i.val + 1)) ⦄ := by
  have hlen : rows.val.length = rl.length := kd_rowsRep_length hrows
  have hi' : i.val < rl.length := (List.getElem?_eq_some_iff.mp hi).1
  unfold eval.keyed.with_conflicts_of
  step as ⟨j, hj⟩
  have := kd_with_conflicts_loop_spec heap rows rl hrows i Ii ki hi found L hp j (by omega)
    (by rw [hj]; exact hb)
  rw [hj] at this
  exact this

theorem kd_conflict_pairs_loop_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap.cells.val rows.val rl)
    (hsq : rows.val.length * rows.val.length ≤ Usize.max)
    (pairs : alloc.vec.Vec (Usize × Usize)) (L : List (List Value × List Value))
    (hp : List.Forall₂ (KdPairRel rl) pairs.val L) (i : Usize) (hi : i.val ≤ rows.val.length)
    (hbd : pairs.val.length ≤ i.val * rows.val.length) :
    eval.keyed.conflict_pairs_loop heap rows pairs i ⦃ r =>
      List.Forall₂ (KdPairRel rl) r.val (L ++ conflictPairs (rl.drop i.val)) ⦄ := by
  have hlen : rows.val.length = rl.length := kd_rowsRep_length hrows
  unfold eval.keyed.conflict_pairs_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × Usize) × Usize) => rows.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rows.val.length ∧ q.1.val.length ≤ q.2.val * rows.val.length ∧
      ∃ L', List.Forall₂ (KdPairRel rl) q.1.val L' ∧
        L' ++ conflictPairs (rl.drop q.2.val) = L ++ conflictPairs (rl.drop i.val))
  · rintro ⟨c, j⟩ ⟨hj, hcb, L', hc, hL'⟩
    simp only at hj hcb hc hL' ⊢
    unfold eval.keyed.conflict_pairs_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < rows.val.length := by simpa [Slice.len_val] using hlt
      obtain ⟨Ij, kj, hrlj, -, -⟩ := kd_rowsRep_get hrows j.val hlt'
      have hdrop : rl.drop j.val = (Ij, kj) :: rl.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
        have : rl[j.val] = (Ij, kj) := by
          rw [List.getElem?_eq_getElem (by omega)] at hrlj
          exact Option.some.inj hrlj
        rw [this]
      have hmul : (j.val + 1) * rows.val.length ≤ rows.val.length * rows.val.length :=
        Nat.mul_le_mul_right _ (by omega)
      have hsucc : (j.val + 1) * rows.val.length = j.val * rows.val.length + rows.val.length := by
        rw [Nat.succ_mul]
      step with kd_with_conflicts_of_spec heap rows rl hrows j Ij kj hrlj c L' hc
        (by omega) as ⟨c', hc', hcl'⟩
      step as ⟨j', hj'⟩
      refine ⟨by omega, by rw [hj']; omega, ?_, by omega⟩
      refine ⟨_, hc', ?_⟩
      rw [hj', ← hL', hdrop, kd_conflictPairs_cons]
      simp [List.append_assoc]
    · have hlt' : ¬ j.val < rows.val.length := by simpa [Slice.len_val] using hlt
      simp only [spec_ok]
      have h0 : rl.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [h0] at hL'
      have hnil : conflictPairs ([] : List (Instance × List Value)) = [] := rfl
      rw [hnil, List.append_nil] at hL'
      rw [← hL']
      exact hc
  · exact ⟨hi, hbd, L, hp, rfl⟩

theorem kd_conflict_pairs_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap.cells.val rows.val rl)
    (hsq : rows.val.length * rows.val.length ≤ Usize.max) :
    eval.keyed.conflict_pairs heap rows ⦃ r =>
      List.Forall₂ (KdPairRel rl) r.val (conflictPairs rl) ⦄ := by
  unfold eval.keyed.conflict_pairs
  have := kd_conflict_pairs_loop_spec heap rows rl hrows hsq (alloc.vec.Vec.new (Usize × Usize)) []
    .nil 0#usize (by simp) (by simp [alloc.vec.Vec.new])
  simpa using this

theorem kd_pairsOf_eq_nil (k : List Value) (l : List (Instance × List Value)) :
    KdPairsOf k l = [] ↔ ∀ s ∈ l, ¬ Conflict k s.2 := by
  classical
  unfold KdPairsOf
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  simp

theorem kd_distinct_iff (rl : List (Instance × List Value)) :
    Distinct rl ↔ conflictPairs rl = [] := by
  induction rl with
  | nil => simp [Distinct, conflictPairs]
  | cons r rest ih =>
    rw [kd_conflictPairs_cons, List.append_eq_nil_iff, kd_pairsOf_eq_nil, ← ih]
    unfold Distinct
    rw [List.pairwise_cons]

end Lemma.Proofs
