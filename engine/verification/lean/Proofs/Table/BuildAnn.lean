module
public import Proofs.Table.Build

/-! The tables of the `sizeOf` nodes of a program and of the annotations (`eval/context.rs`):
`size_of_table` holds the id of the first node `sizeOf m u` (`size_of_table_spec`),
`member_ann_table` the position of the first annotation of each member (`member_ann_table_spec`)
and `unit_rank_table` that of the first rank of each unit (`unit_rank_table_spec`), when the number
of the items is below the largest `usize`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Link Lemma.Link.HeapSpec

/-! ## Annotations -/

theorem index_members_spec (ra : ir.annotations.Annotations) (t0 : eval.table.KeyTable)
    (ht0 : KeyTableRep t0 (fun _ _ _ => none)) (he0 : t0.entries.val.length = 0)
    (hroom : ra.members.val.length + 1 ≤ Usize.max) :
    eval.context.index_members ra t0 ⦃ t => KeyTableRep t (onTwo (memberAnnAt ra)) ⦄ := by
  unfold eval.context.index_members eval.context.index_members_loop
  have h0 : KeyTableRep t0 fun a b c => ((fun _ _ _ => none : Nat → Nat → Nat → Option Nat) a b c).or
      (idxIn ra.members.val (fun y => some (keyVal (y.definition, y.label, 0#usize)))
        (0#usize : Usize).val a b c) :=
    keyTableRep_congr ht0 fun a b c => by simp [idxIn_zero]
  refine spec_mono (ins_loop_spec ra.members (fun m => (m.definition, m.label, 0#usize))
    (fun _ _ _ => none) 0 t0 0#usize (by simp) h0 (by simp [he0]) (by omega)) ?_
  rintro t ⟨ht, -⟩
  refine keyTableRep_congr ht fun a b c => ?_
  simp only [Option.none_or]
  by_cases hc : c = 0
  · subst hc
    rw [idxIn_full (fun x => x.definition.val == a && x.label.val == b) (by
      intro x
      rw [Bool.eq_iff_iff]; simp [keyVal])]
    simp [onTwo, memberAnnAt]
  · rw [idxIn_none (by intro x h; simp [keyVal] at h; omega)]
    simp [onTwo, hc]

/-- `member_ann_table` holds the position of the first annotation of each member. -/
theorem member_ann_table_spec (ra : ir.annotations.Annotations)
    (hroom : ra.members.val.length + 1 ≤ Usize.max) :
    eval.context.member_ann_table ra ⦃ t => KeyTableRep t (onTwo (memberAnnAt ra)) ⦄ := by
  unfold eval.context.member_ann_table
  obtain ⟨t0, h0, ht0, he0⟩ := spec_imp_exists new_rep
  rw [h0, bind_ok]
  exact index_members_spec ra t0 ht0 he0 hroom

/-- `unit_rank_table` holds the position of the first rank of each unit, when the keys of the ranks
are in a list `S` of distinct keys shorter than the largest `usize`. -/
theorem unit_rank_table_spec (ra : ir.annotations.Annotations) (S : List (Nat × Nat × Nat))
    (hin : ∀ x ∈ ra.unit_ranks.val, (x.definition.val, x.measure.val, x.unit.val) ∈ S)
    (hroom : S.length + 1 ≤ Usize.max)
    (t0 : eval.table.KeyTable) (ht0 : KeyTableRep t0 (fun _ _ _ => none)) :
    eval.context.unit_rank_table ra t0 ⦃ t => KeyTableRep t (unitRankAt ra) ⦄ := by
  unfold eval.context.unit_rank_table
  unfold eval.context.unit_rank_table_loop
  have h0 : KeyTableRep t0 fun a b c => ((fun _ _ _ => none : Nat → Nat → Nat → Option Nat) a b c).or
      (idxIn ra.unit_ranks.val (fun y => some (keyVal (y.definition, y.measure, y.unit)))
        (0#usize : Usize).val a b c) :=
    keyTableRep_congr ht0 fun a b c => by simp [idxIn_zero]
  refine spec_mono (ins_loop_set_spec ra.unit_ranks (fun u => (u.definition, u.measure, u.unit))
    (fun _ _ _ => none) S (fun x hx => hin x hx) (fun a b c h => absurd rfl h) hroom t0 0#usize
    (by simp) h0) ?_
  intro t ht
  refine keyTableRep_congr ht fun a b c => ?_
  simp only [Option.none_or]
  rw [idxIn_full (fun x => x.definition.val == a && x.measure.val == b && x.unit.val == c) (by
    intro x
    rw [Bool.eq_iff_iff]; simp [keyVal])]
  rfl

/-! ## The `sizeOf` nodes -/

/-- The key of a node `sizeOf m u`, and none for any other node. -/
def sizeKey : ir.program.Node → Option (Nat × Nat × Nat)
  | .SizeOf m u => some (m.val, u.val, 0)
  | _ => none

theorem size_of_loop_spec (rp : ir.program.Program) (t : eval.table.KeyTable) (i : Usize)
    (hi : i.val ≤ rp.exprs.nodes.val.length)
    (ht : KeyTableRep t (idxIn rp.exprs.nodes.val sizeKey i.val))
    (he : t.entries.val.length ≤ i.val) (hroom : rp.exprs.nodes.val.length + 1 ≤ Usize.max) :
    eval.context.size_of_table_loop rp t i ⦃ t' =>
      KeyTableRep t' (idxIn rp.exprs.nodes.val sizeKey rp.exprs.nodes.val.length) ⦄ := by
  unfold eval.context.size_of_table_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.table.KeyTable × Usize => rp.exprs.nodes.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rp.exprs.nodes.val.length ∧
      KeyTableRep q.1 (idxIn rp.exprs.nodes.val sizeKey q.2.val) ∧
      q.1.entries.val.length ≤ q.2.val)
  · rintro ⟨t, i⟩ ⟨hi, ht, he⟩
    dsimp only at hi ht he ⊢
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
        step with insert_spec t (m, u, 0#usize) i ht.1 (fun _ => by omega) as ⟨p, hins, hw⟩
        obtain ⟨added, t1⟩ := p
        have hk : KeyTableRep t1 (idxIn rp.exprs.nodes.val sizeKey (i.val + 1)) := by
          refine ⟨hw, fun a b c => ?_⟩
          rw [keyGet_inserted hins, ht.2, idxIn_succ hx]
          congr 1
          simp only [sizeKey, Option.some.injEq, Prod.mk.injEq]
          by_cases h : m.val = a ∧ u.val = b ∧ 0 = c
          · simp [h]
          · simp only [h, ↓reduceIte]
            rw [ite_eq_right_of_eq_false]
            exact eq_false (by simpa using h)
        have hl : t1.entries.val.length ≤ i.val + 1 := by
          rcases hins with ⟨-, -, he'⟩ | ⟨-, -, he'⟩
          · show t1.entries.val.length ≤ _
            rw [he']; simp; omega
          · show t1.entries.val.length ≤ _
            rw [he']; omega
        step*
      | _ =>
        rw [bind_ok, hi2, bind_ok, spec_ok]
        dsimp only
        refine ⟨⟨by omega, by
          rw [hi2v']
          exact keyTableRep_congr ht fun a b c => by rw [idxIn_succ hx]; simp [sizeKey],
          by omega⟩, by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = rp.exprs.nodes.val.length := by scalar_tac
      rw [this] at ht
      exact ht
  · exact ⟨hi, ht, he⟩

/-- `size_of_table` holds the id of the first node `sizeOf m u` of the program. -/
theorem size_of_table_spec (rp : ir.program.Program)
    (hroom : rp.exprs.nodes.val.length + 1 ≤ Usize.max)
    (t0 : eval.table.KeyTable) (ht0 : KeyTableRep t0 (fun _ _ _ => none))
    (he0 : t0.entries.val.length = 0) :
    eval.context.size_of_table rp t0 ⦃ t => KeyTableRep t (onTwo (sizeOfAt rp)) ⦄ := by
  unfold eval.context.size_of_table
  refine spec_mono (size_of_loop_spec rp t0 0#usize (by simp)
    (keyTableRep_congr ht0 fun a b c => by simp [idxIn_zero]) (by simp [he0]) hroom) ?_
  intro t ht
  refine keyTableRep_congr ht fun a b c => ?_
  by_cases hc : c = 0
  · subst hc
    rw [idxIn_full (isSizeOf a b) (by
      intro x
      cases x with
      | SizeOf m u =>
        rw [Bool.eq_iff_iff]; simp [sizeKey, isSizeOf]
      | _ => simp [sizeKey, isSizeOf])]
    simp [onTwo, sizeOfAt]
  · rw [idxIn_none (by
      intro x h
      cases x with
      | SizeOf m u => simp [sizeKey] at h; omega
      | _ => simp [sizeKey] at h)]
    simp [onTwo, hc]

end Lemma.Link.TableSpec
