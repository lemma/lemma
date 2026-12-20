module
public import Proofs.Reasons.TypingSizeLoops
public import Proofs.Plan.PremisesSizeOk

/-! The rows of the tables of a definition that have a measure and a name, as `matching_rows` of
`engine/src/core/plan/typing_reasons.rs` lists them: the index of the table and of the row. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- The rows of the table `tb`, at the index `t`, with the name `u`, among the first `R`. -/
noncomputable def tableRowsTo (tb : Table) (t u R : Nat) : List (Nat × Nat) :=
  (List.range R).filterMap fun r =>
    match tb.rows[r]? with
    | some rw => if rw.name = u then some (t, r) else none
    | none => none

/-- The rows of the tables of the definition with the measure `m` and the name `u`, among those of the
first `T` tables. -/
noncomputable def rowPairsTo (D : Definition) (m u T : Nat) : List (Nat × Nat) :=
  (List.range T).flatMap fun t =>
    match D.tables[t]? with
    | some tb => if tb.measure = m then tableRowsTo tb t u tb.rows.length else []
    | none => []

noncomputable def rowPairsIn (D : Definition) (m u : Nat) : List (Nat × Nat) :=
  rowPairsTo D m u D.tables.length

theorem mem_rowPairsIn (D : Definition) (m u t r : Nat) :
    (t, r) ∈ rowPairsIn D m u ↔ ∃ tb rw, D.tables[t]? = some tb ∧ tb.measure = m ∧
      tb.rows[r]? = some rw ∧ rw.name = u := by
  unfold rowPairsIn rowPairsTo tableRowsTo
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨t', ht', h⟩
    cases htb : D.tables[t']? with
    | none => rw [htb] at h; simp at h
    | some tb =>
      rw [htb] at h
      by_cases hm : tb.measure = m
      · simp only [hm, ↓reduceIte, List.mem_filterMap, List.mem_range] at h
        obtain ⟨r', hr', hx⟩ := h
        cases hrw : tb.rows[r']? with
        | none => rw [hrw] at hx; simp at hx
        | some rw =>
          rw [hrw] at hx
          by_cases hn : rw.name = u
          · simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hx
            obtain ⟨rfl, rfl⟩ := hx
            exact ⟨tb, rw, htb, hm, hrw, hn⟩
          · simp [hn] at hx
      · simp [hm] at h
  · rintro ⟨tb, rw, htb, hm, hrw, hn⟩
    have hlt := (List.getElem?_eq_some_iff.mp htb).1
    refine ⟨t, hlt, ?_⟩
    rw [htb]
    simp only [hm, ↓reduceIte, List.mem_filterMap, List.mem_range]
    exact ⟨r, (List.getElem?_eq_some_iff.mp hrw).1, by simp [hrw, hn]⟩

theorem tableRowsTo_succ (tb : Table) (t u R : Nat) :
    tableRowsTo tb t u (R + 1) = tableRowsTo tb t u R ++
      (match tb.rows[R]? with
        | some rw => if rw.name = u then [(t, R)] else []
        | none => []) := by
  unfold tableRowsTo
  rw [List.range_succ, List.filterMap_append]
  congr 1
  cases hrw : tb.rows[R]? with
  | none => simp [hrw]
  | some rw => by_cases h : rw.name = u <;> simp [hrw, h]

theorem tableRowsTo_mono (tb : Table) (t u : Nat) {R R' : Nat} (h : R ≤ R') :
    (tableRowsTo tb t u R).length ≤ (tableRowsTo tb t u R').length := by
  induction R', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [tableRowsTo_succ, List.length_append]
    omega

/-- The loop over the rows of one table of `matching_rows`. -/
theorem matching_rows_inner (rp : ir.program.Program) (d u t : Usize) (rd : ir.program.Definition)
    (hrd : rp.definitions.val[d.val]? = some rd) (rt : ir.program.Table)
    (hrt : rd.tables.val[t.val]? = some rt) (tb : Table)
    (hrep : List.Forall₂ (UnitRowRep rp.exprs.nodes.val) rt.rows.val tb.rows)
    (acc : alloc.vec.Vec (Usize × Usize)) (base : List (Nat × Nat))
    (hacc : acc.val.map (fun p => (p.1.val, p.2.val)) = base)
    (hcap : (base ++ tableRowsTo tb t.val u.val tb.rows.length).length < Usize.max) :
    plan.typing_reasons.matching_rows_loop0_loop0 rp.definitions d u acc t 0#usize ⦃ v =>
      v.val.map (fun p => (p.1.val, p.2.val)) =
        base ++ tableRowsTo tb t.val u.val tb.rows.length ⦄ := by
  have hlen : rt.rows.val.length = tb.rows.length := hrep.length_eq
  unfold plan.typing_reasons.matching_rows_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × Usize) × Usize) => tb.rows.length - q.2.val)
    (inv := fun q => q.2.val ≤ tb.rows.length ∧
      q.1.val.map (fun p => (p.1.val, p.2.val)) = base ++ tableRowsTo tb t.val u.val q.2.val)
  · rintro ⟨rows, r⟩ ⟨hr, hrows⟩
    simp only at hr hrows ⊢
    unfold plan.typing_reasons.matching_rows_loop0_loop0.body
    simp only [alloc.vec.Vec.index_slice_index, vec_idx d hrd, vec_idx t hrt, bind_ok]
    by_cases hlt : r < alloc.vec.Vec.len rt.rows
    · have hlt' : r.val < tb.rows.length := by
        have := (vec_len_lt rt.rows r).mp hlt
        omega
      obtain ⟨rr, hrr, hrrep⟩ := Lemma.Machine.scan_forall₂_get? hrep r.val (tb.rows[r.val]) (by simp [hlt'])
      simp only [hlt, ↓reduceIte, vec_idx r hrr, bind_ok]
      have hnm : (rr.name = u) ↔ (tb.rows[r.val]).name = u.val := by
        rw [← hrrep.1.1]
        exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
      have hsucc := tableRowsTo_succ tb t.val u.val r.val
      have hgetr : tb.rows[r.val]? = some tb.rows[r.val] := by simp [hlt']
      rw [hgetr] at hsucc
      by_cases hn : rr.name = u
      · simp only [hn, ↓reduceIte]
        have hn' := hnm.mp hn
        simp only [hn', ↓reduceIte] at hsucc
        have hle := tableRowsTo_mono tb t.val u.val (R := r.val + 1) (R' := tb.rows.length) hlt'
        rw [hsucc] at hle
        have hroom : rows.val.length < Usize.max := by
          have := congrArg List.length hrows
          simp only [List.length_map, List.length_append] at this
          simp only [List.length_append, List.length_singleton] at hle hcap
          omega
        step with alloc.vec.Vec.push_spec rows (t, r) hroom as ⟨rows1, hrows1⟩
        step as ⟨r1, hr1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hr1, hrows1, hsucc]
        simp [hrows]
      · simp only [hn, ↓reduceIte, bind_ok]
        have hn' : ¬ (tb.rows[r.val]).name = u.val := fun h => hn (hnm.mpr h)
        simp only [hn', ↓reduceIte, List.append_nil] at hsucc
        step as ⟨r1, hr1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hr1, hsucc]
        simp [hrows]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : r.val = tb.rows.length := by
        have : ¬ r.val < rt.rows.val.length := fun h => hlt ((vec_len_lt rt.rows r).mpr h)
        omega
      rw [← this]
      exact hrows
  · exact ⟨by simp, by simpa [tableRowsTo] using hacc⟩

theorem rowPairsTo_succ (D : Definition) (m u T : Nat) :
    rowPairsTo D m u (T + 1) = rowPairsTo D m u T ++
      (match D.tables[T]? with
        | some tb => if tb.measure = m then tableRowsTo tb T u tb.rows.length else []
        | none => []) := by
  unfold rowPairsTo
  rw [List.range_succ, List.flatMap_append]
  simp

theorem rowPairsTo_mono (D : Definition) (m u : Nat) {T T' : Nat} (h : T ≤ T') :
    (rowPairsTo D m u T).length ≤ (rowPairsTo D m u T').length := by
  induction T', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [rowPairsTo_succ, List.length_append]
    omega

/-- `matching_rows` lists the rows of the tables of the measure with the name. -/
theorem matching_rows_spec (rp : ir.program.Program) (d m u : Usize) (rd : ir.program.Definition)
    (D : Definition) (hrd : rp.definitions.val[d.val]? = some rd)
    (hdr : DefRep rp.exprs.nodes.val rd D)
    (hcap : (rowPairsIn D m.val u.val).length < Usize.max) :
    plan.typing_reasons.matching_rows rp d m u ⦃ v =>
      v.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D m.val u.val ⦄ := by
  have hlen : rd.tables.val.length = D.tables.length := hdr.2.2.length_eq
  unfold plan.typing_reasons.matching_rows plan.typing_reasons.matching_rows_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × Usize) × Usize) => D.tables.length - q.2.val)
    (inv := fun q => q.2.val ≤ D.tables.length ∧
      q.1.val.map (fun p => (p.1.val, p.2.val)) = rowPairsTo D m.val u.val q.2.val)
  · rintro ⟨rows, t⟩ ⟨ht, hrows⟩
    simp only at ht hrows ⊢
    unfold plan.typing_reasons.matching_rows_loop0.body
    simp only [alloc.vec.Vec.index_slice_index, vec_idx d hrd, bind_ok]
    by_cases hlt : t < alloc.vec.Vec.len rd.tables
    · have hlt' : t.val < D.tables.length := by
        have := (vec_len_lt rd.tables t).mp hlt
        omega
      obtain ⟨rt, hrt, hrtrep⟩ := Lemma.Machine.scan_forall₂_get? hdr.2.2 t.val (D.tables[t.val]) (by simp [hlt'])
      simp only [hlt, ↓reduceIte, vec_idx t hrt, bind_ok]
      have hsucc := rowPairsTo_succ D m.val u.val t.val
      have hgetr : D.tables[t.val]? = some D.tables[t.val] := by simp [hlt']
      rw [hgetr] at hsucc
      have hmm : (rt.measure = m) ↔ (D.tables[t.val]).measure = m.val := by
        rw [← hrtrep.1.1]
        exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
      by_cases hm : rt.measure = m
      · simp only [hm, ↓reduceIte]
        have hm' := hmm.mp hm
        simp only [hm', ↓reduceIte] at hsucc
        have hle := rowPairsTo_mono D m.val u.val (T := t.val + 1) (T' := D.tables.length) hlt'
        have hcap' : (rows.val.map (fun p => (p.1.val, p.2.val)) ++
            tableRowsTo D.tables[t.val] t.val u.val D.tables[t.val].rows.length).length <
              Usize.max := by
          rw [hrows]
          rw [← hsucc]
          unfold rowPairsIn at hcap
          omega
        step with matching_rows_inner rp d u t rd hrd rt hrt D.tables[t.val] hrtrep.2 rows _ rfl
          hcap' as ⟨rows1, hrows1⟩
        step as ⟨t2, ht2⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [ht2, hrows1, hrows, hsucc]
      · simp only [hm, ↓reduceIte]
        have hm' : ¬ (D.tables[t.val]).measure = m.val := fun h => hm (hmm.mpr h)
        simp only [hm', ↓reduceIte, List.append_nil] at hsucc
        step as ⟨t2, ht2⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [ht2, hsucc, hrows]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : t.val = D.tables.length := by
        have : ¬ t.val < rd.tables.val.length := fun h => hlt ((vec_len_lt rd.tables t).mpr h)
        omega
      rw [this] at hrows
      exact hrows
  · exact ⟨by simp, by simp [rowPairsTo]⟩

end Lemma.Link
