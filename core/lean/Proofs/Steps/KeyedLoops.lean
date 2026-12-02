module
public import Proofs.Steps.KeyedRows
public import Proofs.Steps.PureHas

/-! The loops of `keyed_rows` (`core/src/eval/keyed.rs`): the empty parts of the keys and the pairs
of rows with conflicting keys, as `emptyParts` and `conflictPairs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link

namespace Lemma.Proofs

open Lemma.Ir

open Classical in
/-- The test of `emptyParts`. -/
noncomputable def KdEmptyB (x : Value) : Bool := decide (EmptyPart x)

theorem kd_emptyParts_eq (rows : List (Instance × List Value)) :
    emptyParts rows = (rows.flatMap (·.2)).filter KdEmptyB := rfl

theorem kd_with_empty_parts_loop_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (key : Slice Usize) (kvs : List Value)
    (hk : List.Forall₂ (ValueRep nodes heap.cells.val) (key.val.map (·.val)) kvs)
    (parts : alloc.vec.Vec Usize) (L : List Value)
    (hp : List.Forall₂ (ValueRep nodes heap.cells.val) (ids parts) L) (k : Usize)
    (hk' : k.val ≤ key.val.length) (hb : parts.val.length + (key.val.length - k.val) ≤ Usize.max) :
    eval.keyed.with_empty_parts_loop heap key parts k ⦃ r =>
      List.Forall₂ (ValueRep nodes heap.cells.val) (ids r)
        (L ++ (kvs.drop k.val).filter KdEmptyB) ∧
      r.val.length ≤ parts.val.length + (key.val.length - k.val) ⦄ := by
  have hlk : kvs.length = key.val.length := by simpa using hk.length_eq.symm
  unfold eval.keyed.with_empty_parts_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => key.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ key.val.length ∧
      q.1.val.length + (key.val.length - q.2.val) ≤ parts.val.length + (key.val.length - k.val) ∧
      q.1.val.length + (key.val.length - q.2.val) ≤ Usize.max ∧
      ∃ L', List.Forall₂ (ValueRep nodes heap.cells.val) (ids q.1) L' ∧
        L' ++ (kvs.drop q.2.val).filter KdEmptyB = L ++ (kvs.drop k.val).filter KdEmptyB)
  · rintro ⟨c, j⟩ ⟨hj, hcb0, hcb, L', hc, hL'⟩
    simp only at hj hcb0 hcb hc hL' ⊢
    unfold eval.keyed.with_empty_parts_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < key.val.length := by simpa [Slice.len_val] using hlt
      step as ⟨x, hx⟩
      have hxr : ValueRep nodes heap.cells.val x.val kvs[j.val] := by
        obtain ⟨_, h⟩ := kd_forall₂_getElem hk (j := j.val) (by simpa using hlt')
        simpa [hx] using h
      step with kd_empty_part_spec heap x kvs[j.val] nodes hxr as ⟨b, hb'⟩
      have hdrop : kvs.drop j.val = kvs[j.val] :: kvs.drop (j.val + 1) :=
        List.drop_eq_getElem_cons (by omega)
      cases b with
      | true =>
        simp only [↓reduceIte]
        have hemp : EmptyPart kvs[j.val] := hb'.mp rfl
        have hcl : c.val.length < Usize.max := by omega
        step as ⟨c', hc'⟩
        step as ⟨j', hj'⟩
        have hl' : c'.val.length = c.val.length + 1 := by simp [hc']
        have hf : (kvs.drop j.val).filter KdEmptyB =
            kvs[j.val] :: (kvs.drop (j.val + 1)).filter KdEmptyB := by
          rw [hdrop]
          have : KdEmptyB kvs[j.val] = true := by simp [KdEmptyB, hemp]
          rw [List.filter_cons_of_pos this]
        refine ⟨by omega, by omega, by omega, ?_, by omega⟩
        refine ⟨L' ++ [kvs[j.val]], ?_, ?_⟩
        · have : ids c' = ids c ++ [x.val] := by simp [ids, hc']
          rw [this]
          exact List.rel_append hc (.cons hxr .nil)
        · rw [hj', ← hL', hf]
          simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hemp : ¬ EmptyPart kvs[j.val] := fun h => by simpa using hb'.mpr h
        step as ⟨j', hj'⟩
        have hf : (kvs.drop j.val).filter KdEmptyB = (kvs.drop (j.val + 1)).filter KdEmptyB := by
          rw [hdrop]
          have : KdEmptyB kvs[j.val] = false := by simp [KdEmptyB, hemp]
          rw [List.filter_cons_of_neg (by simp [this])]
        refine ⟨by omega, by omega, by omega, ?_, by omega⟩
        refine ⟨L', hc, ?_⟩
        rw [hj', ← hL', hf]
    · have hlt' : ¬ j.val < key.val.length := by simpa [Slice.len_val] using hlt
      simp only [spec_ok]
      have h0 : kvs.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [h0] at hL'
      simp only [List.filter_nil, List.append_nil] at hL'
      refine ⟨?_, by omega⟩
      rw [← hL']
      exact hc
  · exact ⟨hk', le_rfl, hb, L, hp, rfl⟩

theorem kd_rowsRep_get {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {rows : List eval.heap.Row} {rl : List (Instance × List Value)} (h : RowsRep nodes cells rows rl) :
    ∀ (i : Nat) (hi : i < rows.length), ∃ (I : Instance) (ks : List Value), rl[i]? = some (I, ks) ∧
      InstanceRep nodes cells rows[i].instance.val I ∧
        List.Forall₂ (ValueRep nodes cells) (ids rows[i].key) ks := by
  match h with
  | .nil => intro i hi; simp at hi
  | .cons h1 h2 hr =>
    intro i hi
    cases i with
    | zero => exact ⟨_, _, rfl, h1, h2⟩
    | succ i =>
      have := kd_rowsRep_get hr i (by simpa using hi)
      simpa using this

theorem kd_with_empty_parts_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (key : Slice Usize) (kvs : List Value)
    (hk : List.Forall₂ (ValueRep nodes heap.cells.val) (key.val.map (·.val)) kvs)
    (parts : alloc.vec.Vec Usize) (L : List Value)
    (hp : List.Forall₂ (ValueRep nodes heap.cells.val) (ids parts) L)
    (hb : parts.val.length + key.val.length ≤ Usize.max) :
    eval.keyed.with_empty_parts heap parts key ⦃ r =>
      List.Forall₂ (ValueRep nodes heap.cells.val) (ids r) (L ++ kvs.filter KdEmptyB) ∧
      r.val.length ≤ parts.val.length + key.val.length ⦄ := by
  unfold eval.keyed.with_empty_parts
  have := kd_with_empty_parts_loop_spec heap key kvs hk parts L hp 0#usize (by simp) (by simpa using hb)
  simpa using this

theorem kd_empty_parts_loop_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap.cells.val rows.val rl)
    (parts : alloc.vec.Vec Usize) (L : List Value)
    (hp : List.Forall₂ (ValueRep nodes heap.cells.val) (ids parts) L) (i : Usize)
    (hi : i.val ≤ rows.val.length)
    (hb : parts.val.length + ((rl.drop i.val).flatMap (·.2)).length ≤ Usize.max) :
    eval.keyed.empty_parts_loop heap rows parts i ⦃ r =>
      List.Forall₂ (ValueRep nodes heap.cells.val) (ids r)
        (L ++ ((rl.drop i.val).flatMap (·.2)).filter KdEmptyB) ⦄ := by
  have hlen : rows.val.length = rl.length := kd_rowsRep_length hrows
  unfold eval.keyed.empty_parts_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => rows.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rows.val.length ∧
      q.1.val.length + ((rl.drop q.2.val).flatMap (·.2)).length ≤ Usize.max ∧
      ∃ L', List.Forall₂ (ValueRep nodes heap.cells.val) (ids q.1) L' ∧
        L' ++ ((rl.drop q.2.val).flatMap (·.2)).filter KdEmptyB =
          L ++ ((rl.drop i.val).flatMap (·.2)).filter KdEmptyB)
  · rintro ⟨c, j⟩ ⟨hj, hcb, L', hc, hL'⟩
    simp only at hj hcb hc hL' ⊢
    unfold eval.keyed.empty_parts_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < rows.val.length := by simpa [Slice.len_val] using hlt
      step as ⟨r, hr⟩
      obtain ⟨I, ks, hrl, hI, hks⟩ := kd_rowsRep_get hrows j.val hlt'
      have hrr : r = rows.val[j.val] := hr
      subst hrr
      have hdrop : rl.drop j.val = (I, ks) :: rl.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
        have : rl[j.val] = (I, ks) := by
          rw [List.getElem?_eq_getElem (by omega)] at hrl
          exact Option.some.inj hrl
        rw [this]
      have hbj : c.val.length + ks.length ≤ Usize.max := by
        rw [hdrop] at hcb; simp at hcb; omega
      have hkl : rows.val[j.val].key.val.length = ks.length := by
        simpa [ids] using hks.length_eq
      have hd : (alloc.vec.Vec.deref rows.val[j.val].key).val = rows.val[j.val].key.val := s1_deref_val _
      have hbk : c.val.length + (alloc.vec.Vec.deref rows.val[j.val].key).val.length ≤ Usize.max := by
        rw [hd]; omega
      step with kd_with_empty_parts_spec heap (alloc.vec.Vec.deref rows.val[j.val].key) ks
        (by simpa [ids] using hks) c L' hc hbk as ⟨parts1, hp1, hpl1⟩
      step as ⟨j', hj'⟩
      have hflat : (rl.drop j.val).flatMap (·.2) = ks ++ (rl.drop (j.val + 1)).flatMap (·.2) := by
        rw [hdrop]; simp
      have hkl' : (alloc.vec.Vec.deref rows.val[j.val].key).val.length = ks.length := by
        rw [hd]; exact hkl
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hj']
        rw [hflat] at hcb
        simp only [List.length_append] at hcb
        omega
      · refine ⟨_, hp1, ?_⟩
        rw [hj', ← hL', hflat, List.filter_append]
        simp
    · have hlt' : ¬ j.val < rows.val.length := by simpa [Slice.len_val] using hlt
      simp only [spec_ok]
      have h0 : rl.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [h0] at hL'
      simp only [List.flatMap_nil, List.filter_nil, List.append_nil] at hL'
      rw [← hL']
      exact hc
  · exact ⟨hi, hb, L, hp, rfl⟩

theorem kd_empty_parts_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap.cells.val rows.val rl)
    (hb : (rl.flatMap (·.2)).length ≤ Usize.max) :
    eval.keyed.empty_parts heap rows ⦃ r =>
      List.Forall₂ (ValueRep nodes heap.cells.val) (ids r) (emptyParts rl) ⦄ := by
  unfold eval.keyed.empty_parts
  have := kd_empty_parts_loop_spec heap rows rl hrows (alloc.vec.Vec.new Usize) []
    (by simp [ids, alloc.vec.Vec.new]) 0#usize (by simp) (by simpa [alloc.vec.Vec.new] using hb)
  simpa [kd_emptyParts_eq] using this

end Lemma.Proofs
