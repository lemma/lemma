module
public import Proofs.Table.Build

/-! The table of the rows of units (`unit_row_table` of `eval/context.rs`): it holds the position of
the first row of each unit of each table of each definition (`unit_row_table_spec`), when the number
of the rows of all the tables is below the largest `usize`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Link Lemma.Link.HeapSpec

/-- The number of the rows of the tables of a definition. -/
def rowsOf (D : ir.program.Definition) : Nat := (D.tables.val.map fun t => t.rows.val.length).sum

/-- The function of the keys of the definition `i` whose table is below `j`. -/
def midTo (F : Nat → Nat → Nat → Option Nat) (i j : Nat) (a b c : Nat) : Option Nat :=
  if a = i ∧ b < j then F a b c else none

theorem rows_mid_succ {rp : ir.program.Program} {i j : Nat} {iu ju : Usize}
    {D : ir.program.Definition} {T : ir.program.Table} (hiu : iu.val = i) (hju : ju.val = j)
    (hD : rp.definitions.val[i]? = some D) (hT : D.tables.val[j]? = some T) (a b c : Nat) :
    ((upTo (unitRowAt rp) i a b c).or (midTo (unitRowAt rp) i j a b c)).or
      (idxIn T.rows.val (fun y => some (keyVal (iu, ju, y.name))) T.rows.val.length a b c) =
    (upTo (unitRowAt rp) i a b c).or (midTo (unitRowAt rp) i (j + 1) a b c) := by
  by_cases hab : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := hab
    rw [idxIn_full (fun r => r.name.val == c) (by intro x; simp [keyVal, hiu, hju])]
    simp [upTo, midTo, unitRowAt, hD, hT]
  · rw [idxIn_none (by intro x h; simp [keyVal] at h; omega)]
    simp only [Option.or_none]
    congr 1
    simp only [midTo]
    by_cases ha : a = i
    · have hb : b ≠ j := fun h => hab ⟨ha, h⟩
      by_cases hb' : b < j
      · simp [ha, hb', show b < j + 1 by omega]
      · simp [ha, hb', show ¬ b < j + 1 by omega]
    · simp [ha]

theorem rows_upTo_succ {rp : ir.program.Program} {i : Nat} {D : ir.program.Definition}
    (hD : rp.definitions.val[i]? = some D) (a b c : Nat) :
    (upTo (unitRowAt rp) i a b c).or (midTo (unitRowAt rp) i D.tables.val.length a b c) =
      upTo (unitRowAt rp) (i + 1) a b c := by
  rcases Nat.lt_trichotomy a i with ha | rfl | ha
  · simp [upTo, midTo, ha, show a ≠ i by omega, show a < i + 1 by omega]
  · simp only [upTo, Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, Option.none_or, midTo, true_and]
    by_cases hb : b < D.tables.val.length
    · simp [hb]
    · simp [hb, unitRowAt, hD]
  · simp [upTo, midTo, show ¬ a < i by omega, show a ≠ i by omega, show ¬ a < i + 1 by omega]

/-- `unit_row_table` holds the position of the first row of each unit of each table of each
definition. -/
theorem unit_row_table_spec (rp : ir.program.Program)
    (hroom : (rp.definitions.val.map rowsOf).sum + 1 ≤ Usize.max)
    (t0 : eval.table.KeyTable) (ht0 : KeyTableRep t0 (fun _ _ _ => none))
    (he0 : t0.entries.val.length = 0) :
    eval.context.unit_row_table rp t0 ⦃ t => KeyTableRep t (unitRowAt rp) ⦄ := by
  unfold eval.context.unit_row_table
  unfold eval.context.unit_row_table_loop0
  have := outer_loop_spec rp.definitions
    (fun t d D => eval.context.unit_row_table_loop0_loop0 t d D.tables 0#usize)
    (fun i t => KeyTableRep t (upTo (unitRowAt rp) i) ∧
      t.entries.val.length ≤ ((rp.definitions.val.take i).map rowsOf).sum)
    t0 0#usize (by simp) ⟨keyTableRep_congr ht0 (fun a b c => by simp [upTo]), by simp [he0]⟩ (by
      intro i D t iu hiu hD hP
      have hs := sum_take_succ rp.definitions.val rowsOf hD
      have hle := sum_take_le rp.definitions.val rowsOf (i + 1)
      unfold eval.context.unit_row_table_loop0_loop0
      have hmid := outer_loop_spec D.tables
        (fun t tu T => eval.context.unit_row_table_loop0_loop0_loop0 t iu tu T.rows 0#usize)
        (fun j t => KeyTableRep t (fun a b c =>
            (upTo (unitRowAt rp) i a b c).or (midTo (unitRowAt rp) i j a b c)) ∧
          t.entries.val.length ≤ ((rp.definitions.val.take i).map rowsOf).sum +
            ((D.tables.val.take j).map fun t => t.rows.val.length).sum)
        t 0#usize (by simp)
        ⟨keyTableRep_congr hP.1 (fun a b c => by simp [midTo]), by simpa using hP.2⟩ (by
          intro j T t ju hju hT hQ
          have hs' := sum_take_succ D.tables.val (fun t => t.rows.val.length) hT
          have hle' := sum_take_le D.tables.val (fun t => t.rows.val.length) (j + 1)
          unfold eval.context.unit_row_table_loop0_loop0_loop0
          have h0 : KeyTableRep t fun a b c =>
              ((upTo (unitRowAt rp) i a b c).or (midTo (unitRowAt rp) i j a b c)).or
                (idxIn T.rows.val (fun y => some (keyVal (iu, ju, y.name)))
                  (0#usize : Usize).val a b c) :=
            keyTableRep_congr hQ.1 fun a b c => by simp [idxIn_zero]
          refine spec_mono (ins_loop_spec T.rows (fun r => (iu, ju, r.name))
            (fun a b c => (upTo (unitRowAt rp) i a b c).or (midTo (unitRowAt rp) i j a b c))
            (((rp.definitions.val.take i).map rowsOf).sum +
              ((D.tables.val.take j).map fun t => t.rows.val.length).sum)
            t 0#usize (by simp) h0 (by simpa using hQ.2) (by
              have hrD : (D.tables.val.map fun t => t.rows.val.length).sum = rowsOf D := rfl
              omega)) ?_
          rintro t' ⟨ht', he'⟩
          exact ⟨keyTableRep_congr ht' fun a b c => rows_mid_succ hiu hju hD hT a b c,
            by omega⟩)
      refine spec_mono hmid ?_
      rintro t' ⟨ht', he'⟩
      have hr : ((D.tables.val.take D.tables.val.length).map fun t => t.rows.val.length).sum =
          rowsOf D := by simp [rowsOf]
      exact ⟨keyTableRep_congr ht' fun a b c => rows_upTo_succ hD a b c, by omega⟩)
  refine spec_mono this ?_
  rintro t ⟨ht, -⟩
  refine keyTableRep_congr ht fun a b c => ?_
  by_cases ha : a < rp.definitions.val.length
  · simp [upTo, ha]
  · simp only [upTo, ha, ↓reduceIte]
    have : rp.definitions.val[a]? = none := List.getElem?_eq_none (by omega)
    simp [unitRowAt, this]

end Lemma.Link.TableSpec
