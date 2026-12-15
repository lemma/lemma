module
public import Proofs.Table.BuildAnn
public import Proofs.Table.BuildRows
public import Proofs.Bytes.TableSlots

/-! The slots of the key tables that `Prepared::new` builds by a loop that inserts a key of each
item (`insBody` of `Proofs.Table.Loops`): `member_table`, `member_ann_table`, `unit_rank_table`
(`engine/src/core/eval/context.rs`). Every state of such a loop keeps the slots of the table at most
`max 16 (4 * entries)` (`Inserted.slots_le` of each insert), and the entries at most those before
and one per item read; so the slots fit in bytes when the entries do. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.TableSpec

namespace Lemma.Bytes

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.TableSpec

/-- The slots of a table that are at most `max 16 (4 * entries)`, of at most `2 ^ 56` entries, fit
in bytes. -/
theorem slots_fits {t : eval.table.KeyTable}
    (hs : t.slots.val.length ≤ max 16 (4 * t.entries.val.length))
    (hn : t.entries.val.length ≤ 2 ^ 56) : VecFits t.slots.val.length slotBytes :=
  vecFits_slots hs hn

/-- **A loop of `insBody`**: in every state (the invariant), and so at its end, the table is well
formed, its slots are at most `max 16 (4 * entries)` and its entries at most `e0` and the items
read. -/
theorem ins_loop_slots_spec {α : Type} (l : alloc.vec.Vec α) (κ : α → Usize × Usize × Usize)
    (e0 : Nat) (t : eval.table.KeyTable) (i : Usize) (hi : i.val ≤ l.val.length)
    (hw : WfKeyTable t) (hs : t.slots.val.length ≤ max 16 (4 * t.entries.val.length))
    (he : t.entries.val.length ≤ e0 + i.val) (hroom : e0 + l.val.length + 1 ≤ Usize.max) :
    loop (fun (q : eval.table.KeyTable × Usize) => insBody l κ q.1 q.2) (t, i) ⦃ t' =>
      WfKeyTable t' ∧ t'.slots.val.length ≤ max 16 (4 * t'.entries.val.length) ∧
        t'.entries.val.length ≤ e0 + l.val.length ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun q : eval.table.KeyTable × Usize => l.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ l.val.length ∧ WfKeyTable q.1 ∧
      q.1.slots.val.length ≤ max 16 (4 * q.1.entries.val.length) ∧
      q.1.entries.val.length ≤ e0 + q.2.val)
  · rintro ⟨t, i⟩ ⟨hi, hw, hs, he⟩
    dsimp only at hi hw hs he ⊢
    unfold insBody
    by_cases hlt : i < alloc.vec.Vec.len l
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < l.val.length := by scalar_tac
      obtain ⟨x, hx⟩ : ∃ x, l.val[i.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hx, bind_ok]
      obtain ⟨⟨added, t1⟩, hp, hins, hw1, hsa⟩ := spec_imp_exists
        (insert_slots_spec t (κ x) i hw (fun _ => by omega))
      rw [hp, bind_ok]
      have hs1 := Inserted.slots_le hins hsa hs
      have he1 : t1.entries.val.length ≤ t.entries.val.length + 1 := by
        rcases hins with ⟨-, -, h⟩ | ⟨-, -, h⟩
        · show t1.entries.val.length ≤ _
          rw [h]; simp
        · show t1.entries.val.length ≤ _
          rw [h]; omega
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
      simp only [hi2, bind_ok]
      show (ok (cont (t1, i2)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      dsimp only at hs1 ⊢
      refine ⟨⟨by omega, hw1, hs1, by omega⟩, by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = l.val.length := by scalar_tac
      rw [this] at he
      exact ⟨hw, hs, he⟩
  · exact ⟨hi, hw, hs, he⟩

/-- **`member_ann_table`** (context.rs:165): the slots of the table are at most
`max 16 (4 * entries)` and the entries at most the annotated members. -/
theorem member_ann_table_slots_spec (ra : ir.annotations.Annotations)
    (hroom : ra.members.val.length + 1 ≤ Usize.max) :
    eval.context.member_ann_table ra ⦃ t =>
      t.slots.val.length ≤ max 16 (4 * t.entries.val.length) ∧
        t.entries.val.length ≤ ra.members.val.length ⦄ := by
  unfold eval.context.member_ann_table
  obtain ⟨t0, h0, he0, hw0, hs0⟩ := spec_imp_exists table_new_slots_spec
  rw [h0, bind_ok]
  unfold eval.context.member_ann_table_loop
  refine spec_mono (ins_loop_slots_spec ra.members (fun m => (m.definition, m.label, 0#usize))
    0 t0 0#usize (by simp) hw0 (by rw [hs0, he0]; simp) (by simp [he0]) (by omega)) ?_
  rintro t ⟨-, hs, he⟩
  exact ⟨hs, by omega⟩

/-- **`unit_rank_table`** (context.rs:177): the slots of the table are at most
`max 16 (4 * entries)` and the entries at most the ranks of units. -/
theorem unit_rank_table_slots_spec (ra : ir.annotations.Annotations)
    (hroom : ra.unit_ranks.val.length + 1 ≤ Usize.max) :
    eval.context.unit_rank_table ra ⦃ t =>
      t.slots.val.length ≤ max 16 (4 * t.entries.val.length) ∧
        t.entries.val.length ≤ ra.unit_ranks.val.length ⦄ := by
  unfold eval.context.unit_rank_table
  obtain ⟨t0, h0, he0, hw0, hs0⟩ := spec_imp_exists table_new_slots_spec
  rw [h0, bind_ok]
  unfold eval.context.unit_rank_table_loop
  refine spec_mono (ins_loop_slots_spec ra.unit_ranks (fun u => (u.definition, u.measure, u.unit))
    0 t0 0#usize (by simp) hw0 (by rw [hs0, he0]; simp) (by simp [he0]) (by omega)) ?_
  rintro t ⟨-, hs, he⟩
  exact ⟨hs, by omega⟩

/-- **`member_table`** (context.rs:99, 102): the slots of the table are at most
`max 16 (4 * entries)` and the entries at most the members of all definitions. -/
theorem member_table_slots_spec (rp : ir.program.Program)
    (hroom : (rp.definitions.val.map fun D => D.members.val.length).sum + 1 ≤ Usize.max) :
    eval.context.member_table rp ⦃ t =>
      t.slots.val.length ≤ max 16 (4 * t.entries.val.length) ∧
        t.entries.val.length ≤ (rp.definitions.val.map fun D => D.members.val.length).sum ⦄ := by
  unfold eval.context.member_table
  obtain ⟨t0, h0, he0, hw0, hs0⟩ := spec_imp_exists table_new_slots_spec
  rw [h0, bind_ok]
  unfold eval.context.member_table_loop0
  have := outer_loop_spec rp.definitions
    (fun t d D => eval.context.member_table_loop0_loop0 t d D.members 0#usize)
    (fun i t => WfKeyTable t ∧ t.slots.val.length ≤ max 16 (4 * t.entries.val.length) ∧
      t.entries.val.length ≤ ((rp.definitions.val.take i).map fun D => D.members.val.length).sum)
    t0 0#usize (by simp) ⟨hw0, by rw [hs0, he0]; simp, by simp [he0]⟩ (by
      intro i D t iu hiu hD hP
      unfold eval.context.member_table_loop0_loop0
      have hs := sum_take_succ rp.definitions.val (fun D => D.members.val.length) hD
      have hle := sum_take_le rp.definitions.val (fun D => D.members.val.length) (i + 1)
      refine spec_mono (ins_loop_slots_spec D.members (fun m => (iu, m.label, 0#usize))
        ((rp.definitions.val.take i).map fun D => D.members.val.length).sum t 0#usize (by simp)
        hP.1 hP.2.1 (by simpa using hP.2.2) (by omega)) ?_
      rintro t' ⟨hw', hs', he'⟩
      exact ⟨hw', hs', by omega⟩)
  refine spec_mono this ?_
  rintro t ⟨-, hs, he⟩
  exact ⟨hs, he.trans (sum_take_le _ _ _)⟩

/-- **`measure_table`** (context.rs:115, 118): the slots of the table are at most
`max 16 (4 * entries)` and the entries at most the tables of all definitions. -/
theorem measure_table_slots_spec (rp : ir.program.Program)
    (hroom : (rp.definitions.val.map fun D => D.tables.val.length).sum + 1 ≤ Usize.max) :
    eval.context.measure_table rp ⦃ t =>
      t.slots.val.length ≤ max 16 (4 * t.entries.val.length) ∧
        t.entries.val.length ≤ (rp.definitions.val.map fun D => D.tables.val.length).sum ⦄ := by
  unfold eval.context.measure_table
  obtain ⟨t0, h0, he0, hw0, hs0⟩ := spec_imp_exists table_new_slots_spec
  rw [h0, bind_ok]
  unfold eval.context.measure_table_loop0
  have := outer_loop_spec rp.definitions
    (fun t d D => eval.context.measure_table_loop0_loop0 t d D.tables 0#usize)
    (fun i t => WfKeyTable t ∧ t.slots.val.length ≤ max 16 (4 * t.entries.val.length) ∧
      t.entries.val.length ≤ ((rp.definitions.val.take i).map fun D => D.tables.val.length).sum)
    t0 0#usize (by simp) ⟨hw0, by rw [hs0, he0]; simp, by simp [he0]⟩ (by
      intro i D t iu hiu hD hP
      unfold eval.context.measure_table_loop0_loop0
      have hs := sum_take_succ rp.definitions.val (fun D => D.tables.val.length) hD
      have hle := sum_take_le rp.definitions.val (fun D => D.tables.val.length) (i + 1)
      refine spec_mono (ins_loop_slots_spec D.tables (fun m => (iu, m.measure, 0#usize))
        ((rp.definitions.val.take i).map fun D => D.tables.val.length).sum t 0#usize (by simp)
        hP.1 hP.2.1 (by simpa using hP.2.2) (by omega)) ?_
      rintro t' ⟨hw', hs', he'⟩
      exact ⟨hw', hs', by omega⟩)
  refine spec_mono this ?_
  rintro t ⟨-, hs, he⟩
  exact ⟨hs, he.trans (sum_take_le _ _ _)⟩

/-- **`unit_row_table`** (context.rs:131, 134, 137): the slots of the table are at most
`max 16 (4 * entries)` and the entries at most the rows of all tables. -/
theorem unit_row_table_slots_spec (rp : ir.program.Program)
    (hroom : (rp.definitions.val.map rowsOf).sum + 1 ≤ Usize.max) :
    eval.context.unit_row_table rp ⦃ t =>
      t.slots.val.length ≤ max 16 (4 * t.entries.val.length) ∧
        t.entries.val.length ≤ (rp.definitions.val.map rowsOf).sum ⦄ := by
  unfold eval.context.unit_row_table
  obtain ⟨t0, h0, he0, hw0, hs0⟩ := spec_imp_exists table_new_slots_spec
  rw [h0, bind_ok]
  unfold eval.context.unit_row_table_loop0
  have := outer_loop_spec rp.definitions
    (fun t d D => eval.context.unit_row_table_loop0_loop0 t d D.tables 0#usize)
    (fun i t => WfKeyTable t ∧ t.slots.val.length ≤ max 16 (4 * t.entries.val.length) ∧
      t.entries.val.length ≤ ((rp.definitions.val.take i).map rowsOf).sum)
    t0 0#usize (by simp) ⟨hw0, by rw [hs0, he0]; simp, by simp [he0]⟩ (by
      intro i D t iu hiu hD hP
      have hs := sum_take_succ rp.definitions.val rowsOf hD
      have hle := sum_take_le rp.definitions.val rowsOf (i + 1)
      unfold eval.context.unit_row_table_loop0_loop0
      have hmid := outer_loop_spec D.tables
        (fun t tu T => eval.context.unit_row_table_loop0_loop0_loop0 t iu tu T.rows 0#usize)
        (fun j t => WfKeyTable t ∧ t.slots.val.length ≤ max 16 (4 * t.entries.val.length) ∧
          t.entries.val.length ≤ ((rp.definitions.val.take i).map rowsOf).sum +
            ((D.tables.val.take j).map fun t => t.rows.val.length).sum)
        t 0#usize (by simp) ⟨hP.1, hP.2.1, by simpa using hP.2.2⟩ (by
          intro j T t ju hju hT hQ
          have hs' := sum_take_succ D.tables.val (fun t => t.rows.val.length) hT
          have hle' := sum_take_le D.tables.val (fun t => t.rows.val.length) (j + 1)
          unfold eval.context.unit_row_table_loop0_loop0_loop0
          refine spec_mono (ins_loop_slots_spec T.rows (fun r => (iu, ju, r.name))
            (((rp.definitions.val.take i).map rowsOf).sum +
              ((D.tables.val.take j).map fun t => t.rows.val.length).sum)
            t 0#usize (by simp) hQ.1 hQ.2.1 (by simpa using hQ.2.2) (by
              have hrD : (D.tables.val.map fun t => t.rows.val.length).sum = rowsOf D := rfl
              omega)) ?_
          rintro t' ⟨hw', hs'', he'⟩
          exact ⟨hw', hs'', by omega⟩)
      refine spec_mono hmid ?_
      rintro t' ⟨hw', hs', he'⟩
      have hr : ((D.tables.val.take D.tables.val.length).map fun t => t.rows.val.length).sum =
          rowsOf D := by simp [rowsOf]
      exact ⟨hw', hs', by omega⟩)
  refine spec_mono this ?_
  rintro t ⟨-, hs, he⟩
  exact ⟨hs, he.trans (sum_take_le _ _ _)⟩

/-- **`size_of_table`, its loop** (context.rs:152): in every state the table is well formed, its
slots are at most `max 16 (4 * entries)` and its entries at most the nodes read. -/
theorem size_of_loop_slots_spec (rp : ir.program.Program) (t : eval.table.KeyTable) (i : Usize)
    (hi : i.val ≤ rp.exprs.nodes.val.length) (hw : WfKeyTable t)
    (hs : t.slots.val.length ≤ max 16 (4 * t.entries.val.length))
    (he : t.entries.val.length ≤ i.val) (hroom : rp.exprs.nodes.val.length + 1 ≤ Usize.max) :
    eval.context.size_of_table_loop rp t i ⦃ t' =>
      t'.slots.val.length ≤ max 16 (4 * t'.entries.val.length) ∧
        t'.entries.val.length ≤ rp.exprs.nodes.val.length ⦄ := by
  unfold eval.context.size_of_table_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.table.KeyTable × Usize => rp.exprs.nodes.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rp.exprs.nodes.val.length ∧ WfKeyTable q.1 ∧
      q.1.slots.val.length ≤ max 16 (4 * q.1.entries.val.length) ∧
      q.1.entries.val.length ≤ q.2.val)
  · rintro ⟨t, i⟩ ⟨hi, hw, hs, he⟩
    dsimp only at hi hw hs he ⊢
    unfold eval.context.size_of_table_loop.body
    by_cases hlt : i < alloc.vec.Vec.len rp.exprs.nodes
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < rp.exprs.nodes.val.length := by scalar_tac
      obtain ⟨x, hx⟩ : ∃ x, rp.exprs.nodes.val[i.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hx, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
      cases x with
      | SizeOf m u =>
        step with insert_slots_spec t (m, u, 0#usize) i hw (fun _ => by omega) as
          ⟨p, hins, hw1, hsa⟩
        obtain ⟨added, t1⟩ := p
        have hs1 := Inserted.slots_le hins hsa hs
        have hl : t1.entries.val.length ≤ i.val + 1 := by
          rcases hins with ⟨-, -, he'⟩ | ⟨-, -, he'⟩
          · show t1.entries.val.length ≤ _
            rw [he']; simp; omega
          · show t1.entries.val.length ≤ _
            rw [he']; omega
        dsimp only at hs1 hw1
        step*
      | _ =>
        rw [bind_ok, hi2, bind_ok, spec_ok]
        dsimp only
        exact ⟨⟨by omega, hw, hs, by omega⟩, by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = rp.exprs.nodes.val.length := by scalar_tac
      exact ⟨hs, by omega⟩
  · exact ⟨hi, hw, hs, he⟩

/-- **`size_of_table`** (context.rs:152): the slots are at most `max 16 (4 * entries)` and the
entries at most the nodes. -/
theorem size_of_table_slots_spec (rp : ir.program.Program)
    (hroom : rp.exprs.nodes.val.length + 1 ≤ Usize.max) :
    eval.context.size_of_table rp ⦃ t =>
      t.slots.val.length ≤ max 16 (4 * t.entries.val.length) ∧
        t.entries.val.length ≤ rp.exprs.nodes.val.length ⦄ := by
  unfold eval.context.size_of_table
  obtain ⟨t0, h0, he0, hw0, hs0⟩ := spec_imp_exists table_new_slots_spec
  rw [h0, bind_ok]
  exact size_of_loop_slots_spec rp t0 0#usize (by simp) hw0 (by rw [hs0, he0]; simp)
    (by simp [he0]) hroom

end Lemma.Bytes
