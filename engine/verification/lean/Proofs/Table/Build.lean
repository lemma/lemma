module
public import Proofs.Table.Loops

/-! The tables of the lookups of a program (`eval/context.rs`): `member_table` holds the first member
of each label of each definition (`member_table_spec`), `measure_table` the first table of each
measure (`measure_table_spec`), and `unit_row_table` the first row of each unit of each table
(`unit_row_table_spec`), each as `TablesRep` says, when the number of the items is below the
largest `usize`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Link Lemma.Link.HeapSpec

/-! ## Searches of the items of a key -/

/-- No item has the key. -/
theorem idxIn_none {α : Type} {l : List α} {κ : α → Option (Nat × Nat × Nat)} {n a b c : Nat}
    (h : ∀ x, κ x ≠ some (a, b, c)) : idxIn l κ n a b c = none := by
  unfold idxIn
  rw [List.findIdx?_eq_none_iff]
  intro x _
  simp [h x]

/-- The search of all the items by a test that agrees with the key. -/
theorem idxIn_full {α : Type} {l : List α} {κ : α → Option (Nat × Nat × Nat)} {a b c : Nat}
    (p : α → Bool) (h : ∀ x, (κ x == some (a, b, c)) = p x) :
    idxIn l κ l.length a b c = l.findIdx? p := by
  rw [idxIn_length]
  congr 1
  funext x
  exact h x

/-- A function of keys whose first part is below `d`. -/
def upTo (F : Nat → Nat → Nat → Option Nat) (d : Nat) (a b c : Nat) : Option Nat :=
  if a < d then F a b c else none

/-- A table that holds a function holds every function equal to it. -/
theorem keyTableRep_congr {t : eval.table.KeyTable} {f g : Nat → Nat → Nat → Option Nat}
    (h : KeyTableRep t f) (e : ∀ a b c, f a b c = g a b c) : KeyTableRep t g :=
  ⟨h.1, fun a b c => (h.2 a b c).trans (e a b c)⟩

/-- A new table holds the function of no keys. -/
theorem new_rep : eval.table.KeyTable.new ⦃ t =>
    KeyTableRep t (fun _ _ _ => none) ∧ t.entries.val.length = 0 ⦄ := by
  refine spec_mono new_spec ?_
  rintro t ⟨he, hw⟩
  refine ⟨⟨hw, fun a b c => ?_⟩, by rw [he]; rfl⟩
  simp [keyGet, he]

/-- The step of an outer loop over the definitions: the inner loop that inserts a key of each item of
the definition `i` gives the function of the keys of the definitions up to `i + 1`. -/
theorem outer_step {α β : Type} (items : β → alloc.vec.Vec α) (κ : Usize → α → Usize × Usize × Usize)
    (F : Nat → Nat → Nat → Option Nat) (defs : List β)
    (hroom : (defs.map fun D => (items D).val.length).sum + 1 ≤ Usize.max)
    (hstep : ∀ (i : Nat) (iu : Usize) (D : β), iu.val = i → defs[i]? = some D → ∀ a b c,
      (upTo F i a b c).or (idxIn (items D).val (fun y => some (keyVal (κ iu y)))
        (items D).val.length a b c) = upTo F (i + 1) a b c)
    (i : Nat) (D : β) (t : eval.table.KeyTable) (iu : Usize) (hiu : iu.val = i)
    (hD : defs[i]? = some D)
    (hP : KeyTableRep t (upTo F i) ∧
      t.entries.val.length ≤ ((defs.take i).map fun D => (items D).val.length).sum) :
    loop (fun (q : eval.table.KeyTable × Usize) => insBody (items D) (κ iu) q.1 q.2)
      (t, 0#usize) ⦃ t' =>
      KeyTableRep t' (upTo F (i + 1)) ∧
        t'.entries.val.length ≤ ((defs.take (i + 1)).map fun D => (items D).val.length).sum ⦄ := by
  have hs := sum_take_succ defs (fun D => (items D).val.length) hD
  have hle := sum_take_le defs (fun D => (items D).val.length) (i + 1)
  have h0 : KeyTableRep t fun a b c => (upTo F i a b c).or
      (idxIn (items D).val (fun y => some (keyVal (κ iu y))) (0#usize : Usize).val a b c) :=
    keyTableRep_congr hP.1 fun a b c => by simp [idxIn_zero]
  refine spec_mono (ins_loop_spec (items D) (κ iu) (upTo F i)
    ((defs.take i).map fun D => (items D).val.length).sum t 0#usize (by simp) h0
    (by simpa using hP.2) (by omega)) ?_
  rintro t' ⟨ht', he'⟩
  exact ⟨keyTableRep_congr ht' (hstep i iu D hiu hD), by omega⟩

/-! ## Members -/

theorem member_upTo_succ {rp : ir.program.Program} {i : Nat} {iu : Usize} {D : ir.program.Definition}
    (hiu : iu.val = i) (hD : rp.definitions.val[i]? = some D) (a b c : Nat) :
    (upTo (onTwo (memberAt rp)) i a b c).or
      (idxIn D.members.val (fun y => some (keyVal (iu, y.label, 0#usize))) D.members.val.length
        a b c) = upTo (onTwo (memberAt rp)) (i + 1) a b c := by
  rcases Nat.lt_trichotomy a i with ha | rfl | ha
  · rw [idxIn_none (by intro x h; simp [keyVal] at h; omega)]
    simp [upTo, ha, show a < i + 1 by omega]
  · simp only [upTo, Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, Option.none_or]
    by_cases hc : c = 0
    · subst hc
      rw [idxIn_full (fun m => m.label.val == b) (by
        intro x; simp [keyVal, hiu])]
      simp [onTwo, memberAt, hD]
    · rw [idxIn_none (by intro x h; simp [keyVal] at h; omega)]
      simp [onTwo, hc]
  · rw [idxIn_none (by intro x h; simp [keyVal] at h; omega)]
    simp [upTo, show ¬ a < i by omega, show ¬ a < i + 1 by omega]

theorem index_declarations_spec (rp : ir.program.Program)
    (t0 : eval.table.KeyTable) (ht0 : KeyTableRep t0 (fun _ _ _ => none))
    (he0 : t0.entries.val.length = 0)
    (hroom : (rp.definitions.val.map fun D => D.members.val.length).sum + 1 ≤ Usize.max) :
    eval.context.index_declarations rp t0 ⦃ t => KeyTableRep t (onTwo (memberAt rp)) ⦄ := by
  unfold eval.context.index_declarations
  unfold eval.context.index_declarations_loop0
  have := outer_loop_spec rp.definitions
    (fun t d D => eval.context.index_declarations_loop0_loop0 t d D.members 0#usize)
    (fun i t => KeyTableRep t (upTo (onTwo (memberAt rp)) i) ∧
      t.entries.val.length ≤ ((rp.definitions.val.take i).map fun D => D.members.val.length).sum)
    t0 0#usize (by simp) ⟨keyTableRep_congr ht0 (fun a b c => by simp [upTo]), by simp [he0]⟩ (by
      intro i D t iu hiu hD hP
      unfold eval.context.index_declarations_loop0_loop0
      exact outer_step (fun D : ir.program.Definition => D.members)
        (fun d m => (d, m.label, 0#usize)) (onTwo (memberAt rp)) rp.definitions.val hroom
        (fun i iu D hiu hD a b c => member_upTo_succ hiu hD a b c) i D t iu hiu hD hP)
  refine spec_mono this ?_
  rintro t ⟨ht, -⟩
  refine keyTableRep_congr ht fun a b c => ?_
  by_cases ha : a < rp.definitions.val.length
  · simp [upTo, ha]
  · simp only [upTo, ha, ↓reduceIte]
    have : rp.definitions.val[a]? = none := List.getElem?_eq_none (by omega)
    simp [onTwo, memberAt, this]

/-- `member_table` holds the position of the first member of each label of each definition. -/
theorem member_table_spec (rp : ir.program.Program)
    (hroom : (rp.definitions.val.map fun D => D.members.val.length).sum + 1 ≤ Usize.max) :
    eval.context.member_table rp ⦃ t => KeyTableRep t (onTwo (memberAt rp)) ⦄ := by
  unfold eval.context.member_table
  obtain ⟨t0, h0, ht0, he0⟩ := spec_imp_exists new_rep
  rw [h0, bind_ok]
  exact index_declarations_spec rp t0 ht0 he0 hroom

/-! ## Tables of measures -/

theorem measure_upTo_succ {rp : ir.program.Program} {i : Nat} {iu : Usize}
    {D : ir.program.Definition}
    (hiu : iu.val = i) (hD : rp.definitions.val[i]? = some D) (a b c : Nat) :
    (upTo (onTwo (measureTableAt rp)) i a b c).or
      (idxIn D.tables.val (fun y => some (keyVal (iu, y.measure, 0#usize))) D.tables.val.length
        a b c) = upTo (onTwo (measureTableAt rp)) (i + 1) a b c := by
  rcases Nat.lt_trichotomy a i with ha | rfl | ha
  · rw [idxIn_none (by intro x h; simp [keyVal] at h; omega)]
    simp [upTo, ha, show a < i + 1 by omega]
  · simp only [upTo, Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, Option.none_or]
    by_cases hc : c = 0
    · subst hc
      rw [idxIn_full (fun m => m.measure.val == b) (by
        intro x; simp [keyVal, hiu])]
      simp [onTwo, measureTableAt, hD]
    · rw [idxIn_none (by intro x h; simp [keyVal] at h; omega)]
      simp [onTwo, hc]
  · rw [idxIn_none (by intro x h; simp [keyVal] at h; omega)]
    simp [upTo, show ¬ a < i by omega, show ¬ a < i + 1 by omega]

/-- `measure_table` holds the position of the first table of each measure of each definition. -/
theorem measure_table_spec (rp : ir.program.Program)
    (hroom : (rp.definitions.val.map fun D => D.tables.val.length).sum + 1 ≤ Usize.max)
    (t0 : eval.table.KeyTable) (ht0 : KeyTableRep t0 (fun _ _ _ => none))
    (he0 : t0.entries.val.length = 0) :
    eval.context.measure_table rp t0 ⦃ t => KeyTableRep t (onTwo (measureTableAt rp)) ⦄ := by
  unfold eval.context.measure_table
  unfold eval.context.measure_table_loop0
  have := outer_loop_spec rp.definitions
    (fun t d D => eval.context.measure_table_loop0_loop0 t d D.tables 0#usize)
    (fun i t => KeyTableRep t (upTo (onTwo (measureTableAt rp)) i) ∧
      t.entries.val.length ≤ ((rp.definitions.val.take i).map fun D => D.tables.val.length).sum)
    t0 0#usize (by simp) ⟨keyTableRep_congr ht0 (fun a b c => by simp [upTo]), by simp [he0]⟩ (by
      intro i D t iu hiu hD hP
      unfold eval.context.measure_table_loop0_loop0
      exact outer_step (fun D : ir.program.Definition => D.tables)
        (fun d m => (d, m.measure, 0#usize)) (onTwo (measureTableAt rp)) rp.definitions.val
        hroom (fun i iu D hiu hD a b c => measure_upTo_succ hiu hD a b c) i D t iu hiu hD hP)
  refine spec_mono this ?_
  rintro t ⟨ht, -⟩
  refine keyTableRep_congr ht fun a b c => ?_
  by_cases ha : a < rp.definitions.val.length
  · simp [upTo, ha]
  · simp only [upTo, ha, ↓reduceIte]
    have : rp.definitions.val[a]? = none := List.getElem?_eq_none (by omega)
    simp [onTwo, measureTableAt, this]

end Lemma.Link.TableSpec
