module
public import Proofs.Steps.KeyedOrders

/-! `parts_conflict`, `conflict` and `empty_part` of `core/src/eval/orders.rs` against the Lean
`Conflict` and `EmptyPart` (`Pure.conflict`, `Pure.emptyPart`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link

namespace Lemma.Proofs

open Lemma.Ir

theorem kd_partsConflict_plain {x y : Value} (hx : ∀ a b, x ≠ .range a b)
    (hy : ∀ a b, y ≠ .range a b) :
    PartsConflict x y ↔ ∃ s, scOf x = some s ∧ scOf y = some s := by
  unfold PartsConflict
  constructor
  · rintro ⟨s, h1, h2⟩
    exact ⟨s, (kd_partMatches_plain hx s).mp h1, (kd_partMatches_plain hy s).mp h2⟩
  · rintro ⟨s, h1, h2⟩
    exact ⟨s, (kd_partMatches_plain hx s).mpr h1, (kd_partMatches_plain hy s).mpr h2⟩

theorem kd_partsConflict_range_plain {a b : Value} {y : Value} (hy : ∀ c d, y ≠ .range c d) :
    PartsConflict (.range a b) y ↔ ∃ s, scOf y = some s ∧ Ir.partMatches (.range a b) s := by
  unfold PartsConflict
  constructor
  · rintro ⟨s, h1, h2⟩
    exact ⟨s, (kd_partMatches_plain hy s).mp h2, h1⟩
  · rintro ⟨s, h1, h2⟩
    exact ⟨s, h2, (kd_partMatches_plain hy s).mpr h1⟩

theorem kd_partsConflict_plain_range {a b : Value} {x : Value} (hx : ∀ c d, x ≠ .range c d) :
    PartsConflict x (.range a b) ↔ ∃ s, scOf x = some s ∧ Ir.partMatches (.range a b) s := by
  unfold PartsConflict
  constructor
  · rintro ⟨s, h1, h2⟩
    exact ⟨s, (kd_partMatches_plain hx s).mp h1, h2⟩
  · rintro ⟨s, h1, h2⟩
    exact ⟨s, (kd_partMatches_plain hx s).mpr h1, h2⟩

theorem kd_partsConflict_ranges {a b c d : Value} :
    PartsConflict (.range a b) (.range c d) ↔
      ∃ l1 h1 l2 h2, scOf a = some l1 ∧ scOf b = some h1 ∧ scOf c = some l2 ∧ scOf d = some h2 ∧
        OverlapSc l1 h1 l2 h2 := by
  unfold PartsConflict
  constructor
  · rintro ⟨s, ⟨l1, h1, e1, e2, i1, i2⟩, ⟨l2, h2, e3, e4, i3, i4⟩⟩
    exact ⟨l1, h1, l2, h2, e1, e2, e3, e4, s, i1, i2, i3, i4⟩
  · rintro ⟨l1, h1, l2, h2, e1, e2, e3, e4, s, i1, i2, i3, i4⟩
    exact ⟨s, ⟨l1, h1, e1, e2, i1, i2⟩, ⟨l2, h2, e3, e4, i3, i4⟩⟩

theorem kd_parts_conflict_spec (heap : eval.heap.Heap) (a b : Usize) (x y : Value)
    (nodes : List ir.program.Node) (hx : ValueRep nodes heap.cells.val a.val x)
    (hy : ValueRep nodes heap.cells.val b.val y) :
    eval.orders.parts_conflict heap a b ⦃ r => (r = true ↔ PartsConflict x y) ⦄ := by
  unfold eval.orders.parts_conflict
  step with kd_range_ends_range heap a x nodes hx as ⟨o, ho⟩
  step with kd_range_ends_range heap b y nodes hy as ⟨o1, ho1⟩
  by_cases hrx : ∃ p q, x = .range p q
  · obtain ⟨p, q, rfl⟩ := hrx
    obtain ⟨l1, h1, rfl, hl1, hh1⟩ := ho
    by_cases hry : ∃ r s, y = .range r s
    · obtain ⟨r, s, rfl⟩ := hry
      obtain ⟨l2, h2, rfl, hl2, hh2⟩ := ho1
      step with kd_sc_of_spec heap l1 p nodes hl1 as ⟨s1, e1⟩
      step with kd_sc_of_spec heap h1 q nodes hh1 as ⟨s2, e2⟩
      step with kd_sc_of_spec heap l2 r nodes hl2 as ⟨s3, e3⟩
      step with kd_sc_of_spec heap h2 s nodes hh2 as ⟨s4, e4⟩
      rw [kd_partsConflict_ranges]
      cases s1 with
      | none =>
        cases hp : scOf p <;> simp only [hp, KdOptSc] at e1
        simp
      | some a1 =>
        cases hp : scOf p with
        | none => simp [hp, KdOptSc] at e1
        | some a1' =>
          simp only [hp, KdOptSc] at e1
          cases s2 with
          | none =>
            cases hq : scOf q <;> simp only [hq, KdOptSc] at e2
            simp
          | some b1 =>
            cases hq : scOf q with
            | none => simp [hq, KdOptSc] at e2
            | some b1' =>
              simp only [hq, KdOptSc] at e2
              cases s3 with
              | none =>
                cases hr : scOf r <;> simp only [hr, KdOptSc] at e3
                simp
              | some a2 =>
                cases hr : scOf r with
                | none => simp [hr, KdOptSc] at e3
                | some a2' =>
                  simp only [hr, KdOptSc] at e3
                  cases s4 with
                  | none =>
                    cases hs : scOf s <;> simp only [hs, KdOptSc] at e4
                    simp
                  | some b2 =>
                    cases hs : scOf s with
                    | none => simp [hs, KdOptSc] at e4
                    | some b2' =>
                      simp only [hs, KdOptSc] at e4
                      step with kd_ranges_overlap_spec e1 e2 e3 e4 as ⟨res, hres⟩
                      simp only [Option.some.injEq]
                      rw [hres]
                      constructor
                      · intro h
                        exact ⟨a1', b1', a2', b2', rfl, rfl, rfl, rfl, h⟩
                      · rintro ⟨l1, h1, l2, h2, rfl, rfl, rfl, rfl, h⟩
                        exact h
    · have hnr : ∀ r s, y ≠ .range r s := fun r s h => hry ⟨r, s, h⟩
      have ho1' : o1 = none := by
        cases y with
        | range r s => exact absurd rfl (hnr r s)
        | _ => exact ho1
      subst ho1'
      step with kd_sc_of_spec heap b y nodes hy as ⟨s2, e2⟩
      rw [kd_partsConflict_range_plain hnr]
      cases s2 with
      | none =>
        cases hy' : scOf y <;> simp only [hy', KdOptSc] at e2
        simp
      | some x2 =>
        cases hy' : scOf y with
        | none => simp [hy', KdOptSc] at e2
        | some x2' =>
          simp only [hy', KdOptSc] at e2
          have hmx := kd_part_matches_spec heap a (.range p q) x2 x2' nodes hx e2
          refine spec_mono hmx ?_
          intro r hr
          rw [hr]
          simp
  · have hnr : ∀ p q, x ≠ .range p q := fun p q h => hrx ⟨p, q, h⟩
    have ho' : o = none := by
      cases x with
      | range r s => exact absurd rfl (hnr r s)
      | _ => exact ho
    subst ho'
    by_cases hry : ∃ r s, y = .range r s
    · obtain ⟨r, s, rfl⟩ := hry
      obtain ⟨l2, h2, rfl, hl2, hh2⟩ := ho1
      step with kd_sc_of_spec heap a x nodes hx as ⟨s2, e2⟩
      rw [kd_partsConflict_plain_range hnr]
      cases s2 with
      | none =>
        cases hx' : scOf x <;> simp only [hx', KdOptSc] at e2
        simp
      | some x2 =>
        cases hx' : scOf x with
        | none => simp [hx', KdOptSc] at e2
        | some x2' =>
          simp only [hx', KdOptSc] at e2
          have hmx := kd_part_matches_spec heap b (.range r s) x2 x2' nodes hy e2
          refine spec_mono hmx ?_
          intro r hr
          rw [hr]
          simp
    · have hnr' : ∀ r s, y ≠ .range r s := fun r s h => hry ⟨r, s, h⟩
      have ho1' : o1 = none := by
        cases y with
        | range r s => exact absurd rfl (hnr' r s)
        | _ => exact ho1
      subst ho1'
      step with kd_sc_of_spec heap a x nodes hx as ⟨s2, e2⟩
      step with kd_sc_of_spec heap b y nodes hy as ⟨s3, e3⟩
      rw [kd_partsConflict_plain hnr hnr']
      cases s2 with
      | none =>
        cases hx' : scOf x <;> simp only [hx', KdOptSc] at e2
        simp
      | some x2 =>
        cases hx' : scOf x with
        | none => simp [hx', KdOptSc] at e2
        | some x2' =>
          simp only [hx', KdOptSc] at e2
          cases s3 with
          | none =>
            cases hy' : scOf y <;> simp only [hy', KdOptSc] at e3
            simp
          | some y2 =>
            cases hy' : scOf y with
            | none => simp [hy', KdOptSc] at e3
            | some y2' =>
              simp only [hy', KdOptSc] at e3
              step with kd_sc_cmp_spec e2 e3 as ⟨c, hc⟩
              step with kd_is_eq hc as ⟨r, hr⟩
              rw [hr, kd_sc_cmp_eq]
              simp only [Option.some.injEq]
              constructor
              · intro h; exact ⟨x2', rfl, h.symm⟩
              · rintro ⟨t, h1, h2⟩; cases h1; exact h2.symm

/-! ### Keys -/

theorem kd_forall₂_getElem {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {j : Nat} (hj : j < l₁.length) :
    ∃ (hj2 : j < l₂.length), R l₁[j] l₂[j] := by
  obtain ⟨hl, hr⟩ := List.forall₂_iff_get.mp h
  exact ⟨by omega, hr j hj (by omega)⟩

theorem kd_conflict_loop_spec (heap : eval.heap.Heap) (a b : Slice Usize) (xs ys : List Value)
    (nodes : List ir.program.Node)
    (hA : List.Forall₂ (ValueRep nodes heap.cells.val) (a.val.map (·.val)) xs)
    (hB : List.Forall₂ (ValueRep nodes heap.cells.val) (b.val.map (·.val)) ys)
    (c0 : Bool) (i : Usize) (hi : i.val ≤ a.val.length)
    (hl : c0 = true → a.val.length = b.val.length) :
    eval.orders.conflict_loop heap a b c0 i ⦃ r =>
      (r = true ↔ (c0 = true ∧ List.Forall₂ PartsConflict (xs.drop i.val) (ys.drop i.val))) ⦄ := by
  have hla : xs.length = a.val.length := by simpa using hA.length_eq.symm
  have hlb : ys.length = b.val.length := by simpa using hB.length_eq.symm
  unfold eval.orders.conflict_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => a.val.length - q.2.val)
    (inv := fun q => (q.1 = true → a.val.length = b.val.length) ∧ q.2.val ≤ a.val.length ∧
      ((q.1 = true ∧ List.Forall₂ PartsConflict (xs.drop q.2.val) (ys.drop q.2.val)) ↔
        (c0 = true ∧ List.Forall₂ PartsConflict (xs.drop i.val) (ys.drop i.val))))
  · rintro ⟨c, j⟩ ⟨hc, hj, hiff⟩
    simp only at hc hj hiff ⊢
    unfold eval.orders.conflict_loop.body
    dsimp only
    by_cases hcc : c = true
    · simp only [hcc, ↓reduceIte]
      split_ifs with hlt
      · have hlt' : j.val < a.val.length := by simpa using hlt
        have hab := hc hcc
        have hjb : j.val < b.val.length := by omega
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        have hxr : ValueRep nodes heap.cells.val x.val xs[j.val] := by
          obtain ⟨_, h⟩ := kd_forall₂_getElem hA (by simpa using hlt')
          simpa [hx] using h
        have hyr : ValueRep nodes heap.cells.val y.val ys[j.val] := by
          obtain ⟨_, h⟩ := kd_forall₂_getElem hB (by simpa [hlb] using hjb)
          simpa [hy] using h
        step with kd_parts_conflict_spec heap x y _ _ nodes hxr hyr as ⟨c', hc'⟩
        step as ⟨j', hj'⟩
        refine ⟨fun _ => hab, by omega, ?_, by omega⟩
        have hxd : xs.drop j.val = xs[j.val] :: xs.drop (j.val + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have hyd : ys.drop j.val = ys[j.val] :: ys.drop (j.val + 1) :=
          List.drop_eq_getElem_cons (by omega)
        rw [← hiff, hj', hxd, hyd, List.forall₂_cons]
        simp only [hcc, true_and, hc']
      · have hlt' : ¬ j.val < a.val.length := by simpa using hlt
        simp only [spec_ok]
        have hjl : j.val = a.val.length := by omega
        have hab := hc hcc
        have h1 : xs.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
        have h2 : ys.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
        rw [← hiff, h1, h2]
        simp [hcc]
    · have hcf : c = false := by simpa using hcc
      simp only [hcf]
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      rw [← hiff]
      simp [hcc]
  · refine ⟨hl, hi, Iff.rfl⟩

theorem kd_conflict_spec (heap : eval.heap.Heap) (a b : Slice Usize) (xs ys : List Value)
    (nodes : List ir.program.Node)
    (hA : List.Forall₂ (ValueRep nodes heap.cells.val) (a.val.map (·.val)) xs)
    (hB : List.Forall₂ (ValueRep nodes heap.cells.val) (b.val.map (·.val)) ys) :
    eval.orders.conflict heap a b ⦃ r => (r = true ↔ Conflict xs ys) ⦄ := by
  unfold eval.orders.conflict
  have hla : xs.length = a.val.length := by simpa using hA.length_eq.symm
  have hlb : ys.length = b.val.length := by simpa using hB.length_eq.symm
  refine spec_mono (kd_conflict_loop_spec heap a b xs ys nodes hA hB _ 0#usize (by simp) ?_) ?_
  · intro h
    simp only [Slice.len, decide_eq_true_eq] at h
    have := congrArg Aeneas.Std.UScalar.val h
    simpa using this
  · intro r hr
    rw [hr, kd_conflict_iff]
    simp only [Slice.len, decide_eq_true_eq]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      have := h.length_eq
      apply Aeneas.Std.UScalar.eq_of_val_eq
      rw [Slice.len_val, Slice.len_val]
      simp only [Slice.length]
      omega

theorem kd_empty_part_spec (heap : eval.heap.Heap) (p : Usize) (v : Value)
    (nodes : List ir.program.Node) (hv : ValueRep nodes heap.cells.val p.val v) :
    eval.orders.empty_part heap p ⦃ r => (r = true ↔ EmptyPart v) ⦄ := by
  unfold eval.orders.empty_part
  step with kd_range_ends_range heap p v nodes hv as ⟨o, ho⟩
  by_cases hr : ∃ x y, v = .range x y
  · obtain ⟨x, y, rfl⟩ := hr
    obtain ⟨lo, hi, rfl, hx, hy⟩ := ho
    step with kd_sc_of_spec heap lo x nodes hx as ⟨o1, h1⟩
    step with kd_sc_of_spec heap hi y nodes hy as ⟨o2, h2⟩
    cases o1 with
    | none =>
      cases hx' : scOf x <;> simp only [hx', KdOptSc] at h1
      simp [EmptyPart, hx']
    | some l =>
      cases hx' : scOf x with
      | none => simp [hx', KdOptSc] at h1
      | some l' =>
        simp only [hx', KdOptSc] at h1
        cases o2 with
        | none =>
          cases hy' : scOf y <;> simp only [hy', KdOptSc] at h2
          simp [EmptyPart, hx', hy']
        | some h =>
          cases hy' : scOf y with
          | none => simp [hy', KdOptSc] at h2
          | some h' =>
            simp only [hy', KdOptSc] at h2
            step with kd_sc_cmp_spec h1 h2 as ⟨c, hc⟩
            step with kd_is_lt hc as ⟨b, hb⟩
            simp only [EmptyPart, hx', hy', Option.some.injEq, decide_eq_true_eq]
            constructor
            · intro h0
              exact ⟨l', h', rfl, rfl, fun hh => h0 (hb.mpr hh)⟩
            · rintro ⟨l'', h'', rfl, rfl, h3⟩
              intro hh
              exact h3 (hb.mp hh)
  · have hnr : ∀ x y, v ≠ .range x y := fun x y h => hr ⟨x, y, h⟩
    have hre0 : o = none := by
      cases v with
      | range x y => exact absurd rfl (hnr x y)
      | _ => exact ho
    subst hre0
    simp only [spec_ok]
    cases v with
    | range x y => exact absurd rfl (hnr x y)
    | _ => simp [EmptyPart]

end Lemma.Proofs

namespace Lemma.Link

open Lemma.Proofs Lemma.Ir

theorem partMatches_proof : Pure.partMatches := by
  intro ctx heap c p v s t _ hv hs
  exact spec_imp_exists (kd_part_matches_spec heap p v s t _ hv hs)

theorem emptyPart_proof : Pure.emptyPart := by
  intro ctx heap c p v _ hv
  exact spec_imp_exists (kd_empty_part_spec heap p v _ hv)

theorem conflict_proof : Pure.conflict := by
  intro ctx heap c a b xs ys _ hA hB
  exact spec_imp_exists (kd_conflict_spec heap a b xs ys _ hA hB)

end Lemma.Link
