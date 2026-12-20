module
public import Proofs.Plan.WidthInputs
public import Specification.Link.Plan
public import Proofs.Plan.TypingMachineIdx

/-! The tables of a program and its annotations (`tables_of`) for any input of the plan
(`PlanInputs`): the table of applications has no more entries than the roots of the definitions,
each, reach nodes (`application_table_count_spec`), the table of the ranks of the units holds as
many units as the `Vec` of the ranks has, up to every key a `usize` counts
(`unit_rank_table_full_spec`, with `insert_spec'`), and so `tables_of` gives the tables that
`TablesRep` says. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.Encode Lemma.Link.HeapSpec

/-! ## The table of applications -/

/-- After the walks of every definition no node has the stamp of the next. -/
theorem binv_end_count {rp : ir.program.Program} {S : eval.context.ApplicationSearch}
    (h : BInv rp rp.definitions.val.length [] 0 (prefixCount rp rp.definitions.val.length) S) :
    S.table.entries.val.length ≤ prefixCount rp rp.definitions.val.length := by
  obtain ⟨-, hcnt, -, -, hiff, -⟩ := h
  have hz : stampW S.seen.val (rp.definitions.val.length + 1) (fun _ => 1) = 0 := by
    unfold stampW
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy
    have : ¬ Stamped S.seen.val (rp.definitions.val.length + 1) e := by
      intro hs
      obtain ⟨r, hr, -⟩ := (hiff e).mp hs
      simp at hr
    simp [this]
  omega

/-- `application_table` gives the table of applications that `ApplicationsRep` says, with no more
entries than the nodes that the roots of the definitions reach, each. -/
theorem application_table_count_spec (rp : ir.program.Program) (hok : SearchOk rp) :
    eval.context.application_table rp ⦃ p => (∀ t : eval.context.Tables,
      t.application_of = p.1 → t.applications = p.2 → ApplicationsRep rp t) ∧
      p.1.entries.val.length ≤ prefixCount rp rp.definitions.val.length ⦄ := by
  unfold eval.context.application_table
  obtain ⟨kt, hkt, hkte, hktw⟩ := spec_imp_exists new_spec
  rw [hkt, bind_ok]
  dsimp only
  obtain ⟨seen, hs, hsv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize (alloc.vec.Vec.len rp.exprs.nodes)
      (by rfl))
  rw [hs, bind_ok]
  have hsv' : seen.val = List.replicate rp.exprs.nodes.val.length 0#usize := by
    rw [hsv]; simp
  simp only [eval.stacks.IdStack.new, bind_ok]
  step with defs_loop_spec rp hok _ 0#usize (by simp)
    (binv_init rp kt hkte hktw seen hsv' (Lemma.Bytes.table_new_slots_of_eq hkt)) as ⟨S, hS⟩
  exact ⟨applicationsRep_of_binv hS, binv_end_count hS⟩

/-! ## The table of the ranks of the units -/

/-- `insert_idx` for a table that may hold as many keys as a `usize` counts. -/
theorem insert_idx_full {α : Type} {l : List α} {κ : α → Usize × Usize × Usize}
    {base : Nat → Nat → Nat → Option Nat} {t : eval.table.KeyTable} {i : Nat} {x : α}
    {iu : Usize} (hiu : iu.val = i) (hx : l[i]? = some x)
    (ht : KeyTableRep t fun a b c => (base a b c).or (idxIn l (fun y => some (keyVal (κ y))) i a b c))
    (hroom : (∀ e ∈ t.entries.val, e.key ≠ κ x) → t.entries.val.length + 1 ≤ Usize.max) :
    eval.table.KeyTable.insert t (κ x) iu ⦃ p =>
      KeyTableRep p.2 (fun a b c =>
        (base a b c).or (idxIn l (fun y => some (keyVal (κ y))) (i + 1) a b c)) ∧
      p.2.entries.val.length ≤ t.entries.val.length + 1 ⦄ := by
  refine spec_mono (insert_spec' t (κ x) iu ht.1 hroom) ?_
  rintro ⟨added, t'⟩ ⟨hins, hw⟩
  refine ⟨⟨hw, fun a b c => ?_⟩, ?_⟩
  · rw [keyGet_inserted hins, ht.2]
    dsimp only
    rw [idxIn_succ hx, Option.or_assoc]
    congr 2
    obtain ⟨k1, k2, k3⟩ := κ x
    simp only [keyVal, Option.some.injEq, Prod.mk.injEq, hiu]
  · rcases hins with ⟨-, -, he⟩ | ⟨-, -, he⟩
    · show t'.entries.val.length ≤ _
      rw [he]; simp
    · show t'.entries.val.length ≤ _
      rw [he]; omega

/-- The loop of `insBody` over any `Vec`: no more entries than items, so a key that has none fits. -/
theorem ins_loop_full_spec {α : Type} (l : alloc.vec.Vec α) (κ : α → Usize × Usize × Usize)
    (base : Nat → Nat → Nat → Option Nat) (t : eval.table.KeyTable) (i : Usize)
    (hi : i.val ≤ l.val.length)
    (ht : KeyTableRep t fun a b c =>
      (base a b c).or (idxIn l.val (fun y => some (keyVal (κ y))) i.val a b c))
    (he : t.entries.val.length ≤ i.val) :
    loop (fun (q : eval.table.KeyTable × Usize) => insBody l κ q.1 q.2) (t, i) ⦃ t' =>
      KeyTableRep t' (fun a b c =>
        (base a b c).or (idxIn l.val (fun y => some (keyVal (κ y))) l.val.length a b c)) ⦄ := by
  have hlmax : l.val.length ≤ Usize.max := l.property
  apply loop.spec_decr_nat
    (measure := fun q : eval.table.KeyTable × Usize => l.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ l.val.length ∧
      KeyTableRep q.1 (fun a b c =>
        (base a b c).or (idxIn l.val (fun y => some (keyVal (κ y))) q.2.val a b c)) ∧
      q.1.entries.val.length ≤ q.2.val)
  · rintro ⟨t, i⟩ ⟨hi, ht, he⟩
    dsimp only at hi ht he ⊢
    unfold insBody
    by_cases hlt : i < alloc.vec.Vec.len l
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < l.val.length := by scalar_tac
      obtain ⟨x, hx⟩ : ∃ x, l.val[i.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hx, bind_ok]
      obtain ⟨⟨added, t1⟩, hp, hpr, hpe⟩ := spec_imp_exists
        (insert_idx_full (base := base) rfl hx ht (fun _ => by omega))
      rw [hp, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
      simp only [hi2, bind_ok]
      show (ok (cont (t1, i2)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      dsimp only at hpe hpr ⊢
      refine ⟨⟨by omega, by rw [hi2v']; exact hpr, by omega⟩, by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = l.val.length := by scalar_tac
      rw [this] at ht
      exact ht
  · exact ⟨hi, ht, he⟩

/-- `unit_rank_table` holds the position of the first rank of each unit, for any annotations. -/
theorem unit_rank_table_full_spec (ra : ir.annotations.Annotations) :
    eval.context.unit_rank_table ra ⦃ t => KeyTableRep t (unitRankAt ra) ⦄ := by
  unfold eval.context.unit_rank_table
  obtain ⟨t0, h0, ht0, he0⟩ := spec_imp_exists new_rep
  rw [h0, bind_ok]
  unfold eval.context.unit_rank_table_loop
  have h0 : KeyTableRep t0 fun a b c => ((fun _ _ _ => none : Nat → Nat → Nat → Option Nat) a b c).or
      (idxIn ra.unit_ranks.val (fun y => some (keyVal (y.definition, y.measure, y.unit)))
        (0#usize : Usize).val a b c) :=
    keyTableRep_congr ht0 fun a b c => by simp [idxIn_zero]
  refine spec_mono (ins_loop_full_spec ra.unit_ranks (fun u => (u.definition, u.measure, u.unit))
    (fun _ _ _ => none) t0 0#usize (by simp) h0 (by simp [he0])) ?_
  intro t ht
  refine keyTableRep_congr ht fun a b c => ?_
  simp only [Option.none_or]
  rw [idxIn_full (fun x => x.definition.val == a && x.measure.val == b && x.unit.val == c) (by
    intro x
    rw [Bool.eq_iff_iff]; simp [keyVal])]
  rfl

/-! ## The tables of the plan -/

/-- `tables_of` gives the tables that `TablesRep` says, for any ranks of units, with no more
applications than the nodes that the roots of the definitions reach, each. -/
theorem tables_of_count_spec (annotations : ir.annotations.Annotations) (p1 : ir.program.Program)
    (hok : SearchOk p1)
    (hmembers : (p1.definitions.val.map fun D => D.members.val.length).sum + 1 ≤ Usize.max)
    (htables : (p1.definitions.val.map fun D => D.tables.val.length).sum + 1 ≤ Usize.max)
    (hrows : (p1.definitions.val.map rowsOf).sum + 1 ≤ Usize.max)
    (hnodes : p1.exprs.nodes.val.length + 1 ≤ Usize.max)
    (hanns : annotations.members.val.length + 1 ≤ Usize.max) :
    eval.context.tables_of p1 annotations ⦃ t => TablesRep p1 annotations t ∧
      t.application_of.entries.val.length ≤ prefixCount p1 p1.definitions.val.length ⦄ := by
  unfold eval.context.tables_of
  step with application_table_count_spec p1 hok as ⟨ao, apps, hA, hc⟩
  step with member_table_spec p1 hmembers as ⟨t1, h1⟩
  step with measure_table_spec p1 htables as ⟨t2, h2⟩
  step with unit_row_table_spec p1 hrows as ⟨t3, h3⟩
  step with size_of_table_spec p1 hnodes as ⟨t4, h4⟩
  step with member_ann_table_spec annotations hanns as ⟨t5, h5⟩
  step with unit_rank_table_full_spec annotations as ⟨t6, h6⟩
  exact ⟨⟨h1, h2, h3, h4, hA _ rfl rfl, h5, h6⟩, hc⟩

/-- `tables_of` for the input of a plan whose evidence fits its expressions. -/
theorem tables_of_plan {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : PlanInputs rp ra P A) (hshaped : Shaped P A) :
    ∃ t, eval.context.tables_of rp ra = ok t ∧ TablesRep rp ra t ∧
      t.application_of.entries.val.length ≤ prefixCount rp rp.definitions.val.length := by
  have space := hin.workspace
  obtain ⟨hprog, hwp, -, -, hP, hA, -⟩ := hin
  have hok := searchOk_of hprog hwp.1 hshaped hA
  have hnodes : rp.exprs.nodes.val.length + 1 ≤ Usize.max := by
    have h1 := hwp.2.1
    have h2 : rp.exprs.slots.val.length ≤ Usize.max := rp.exprs.slots.property
    omega
  obtain ⟨t, ht, hT, hc⟩ := spec_imp_exists (tables_of_count_spec ra rp hok
    space.members space.tables space.rows hnodes space.annotations)
  exact ⟨t, ht, hT, hc⟩

end Lemma.Link.RoomUnit
