module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q34Lists1
public import Proofs.Plan.BoundSum
public import Proofs.Room.U14UnitSpan

/-! `plan::room` (`query_room`), the small sums over the definitions: `sized` (`Room.sized`),
`units` (`Room.U`) and `given_members` (`Room.Mg`, and whether a given member holds amounts). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

/-- A sum over the elements of a list is a sum over their indices. -/
theorem map_sum_range {α : Type} (l : List α) (g : α → Nat) :
    (l.map g).sum = ((List.range l.length).map fun q => (l[q]?).elim 0 g).sum := by
  congr 1
  apply List.ext_getElem?
  intro i
  by_cases h : i < l.length <;> simp [h]

theorem sum_range_succ' (f : Nat → Nat) (n : Nat) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  simp [List.range_succ]

/-- The rows of the tables of a definition of the Rust are `rowsAt`. -/
theorem rows_rust {rp : ir.program.Program} {P : Program} (hprog : ProgramRep rp P)
    (hc : P.Counted) (q : Nat) (hq : q < rp.definitions.val.length) :
    ∃ D, rp.definitions.val[q]? = some D ∧
      (D.tables.val.map fun t => t.rows.val.length).sum = rowsAt P q ∧ rowsAt P q ≤ Usize.max := by
  have hq' : q < P.definitions.length := by rw [← hprog.1.length_eq]; exact hq
  obtain ⟨D, hD⟩ : ∃ D, P.definitions[q]? = some D := ⟨P.definitions[q], by simp [hq']⟩
  obtain ⟨D', hD', hdr⟩ := forall₂_getElem?' hprog.1 hD
  refine ⟨D', hD', ?_, rowsAt_le P hc q⟩
  unfold rowsAt
  rw [hD]
  simp only [Option.elim]
  rw [forall₂_map_eq hdr.2.2 (fun t : ir.program.Table => t.rows.val.length)
    (fun t : Table => t.rows.length) (fun a b h => h.2.length_eq)]

theorem rowsAt_cl (P : Program) (hc : P.Counted) (q : Nat) :
    cl (rowsAt P q) = rowsAt P q := by
  apply cl_of_le
  have := rowsAt_le P hc q
  have : Usize.max < planCap := by
    rcases System.Platform.numBits_eq with h|h <;> simp [Usize.max, UScalarTy.numBits, Usize.numBits, planCap, h]
  omega

theorem sized_range (P : Program) (Fr : Nat → Nat) :
    Room.sized P Fr = ((List.range P.definitions.length).map fun q => Fr q * rowsAt P q).sum := by
  unfold Room.sized
  rw [zipIdx_map_range P.definitions (fun D q => Fr q * (D.tables.map fun t => t.rows.length).sum) 0]
  congr 1
  apply List.map_congr_left
  intro q _
  unfold rowsAt
  cases P.definitions[q]? <;> simp

theorem U_range (P : Program) :
    Room.U P = ((List.range P.definitions.length).map (rowsAt P)).sum := by
  unfold Room.U
  rw [map_sum_range]
  congr 1

/-- `sized`: the size places of the frames `Fr`. -/
theorem sized_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hin : BudgetInputs rp ra P A) (frames : Slice U128) (Fr : Nat → Nat)
    (hfr : VRep frames.val P.definitions.length Fr) :
    plan.room.sized rp frames ⦃ s => s.val = cl (Room.sized P Fr) ⦄ := by
  have hprog : ProgramRep rp P := hin.1
  have hrep : Walkable P := hin.2.2.2.2.1
  have hn : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  rw [sized_range]
  unfold plan.room.sized plan.room.sized_loop
  apply loop.spec_decr_nat (measure := fun (q : U128 × Usize) => P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧
      q.1.val = cl (((List.range q.2.val).map fun q => Fr q * rowsAt P q).sum))
  · rintro ⟨s, d⟩ ⟨hd, hs⟩
    dsimp only at hd hs ⊢
    unfold plan.room.sized_loop.body
    by_cases hdn : d < alloc.vec.Vec.len rp.definitions
    · have hdn' : d.val < P.definitions.length := by
        have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
      simp only [hdn, ↓reduceIte]
      have hfl : d.val < frames.val.length := by rw [hfr.1]; exact hdn'
      rw [slice_at d (List.getElem?_eq_getElem hfl)]
      simp only [bind_ok]
      obtain ⟨D, hD, hsum, hle⟩ := rows_rust hprog hrep.2.2.1 d.val (by omega)
      step with row_count_spec rp d D hD (by rw [hsum]; exact hle) as ⟨rc, hrc⟩
      step as ⟨c, hc⟩
      have hc' : c.val = cl (rowsAt P d.val) := by
        rw [hc, cast_usize_u128, hrc, rowsAt_cl P hrep.2.2.1, hsum]
      step with sat_mul_cl frames.val[d.val] c (Fr d.val) (rowsAt P d.val) (hfr.2 _ hfl) hc' as
        ⟨m, hm⟩
      step with sat_add_cl s m _ _ hs hm as ⟨s1, hs1⟩
      step as ⟨d1, hd1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hs1, hd1, sum_range_succ']
    · have hdn' : ¬ d.val < P.definitions.length := by
        have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
      simp only [hdn, ↓reduceIte, spec_ok]
      have hde : d.val = P.definitions.length := by omega
      rw [hs, hde]
  · refine ⟨by simp, ?_⟩
    simp [cl_zero]

/-- `units`: the units of the program, `Room.U`. -/
theorem units_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hin : BudgetInputs rp ra P A) :
    plan.room.units rp ⦃ s => s.val = cl (Room.U P) ⦄ := by
  have hprog : ProgramRep rp P := hin.1
  have hrep : Walkable P := hin.2.2.2.2.1
  have hn : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  rw [U_range]
  unfold plan.room.units plan.room.units_loop
  apply loop.spec_decr_nat (measure := fun (q : U128 × Usize) => P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧
      q.1.val = cl (((List.range q.2.val).map (rowsAt P)).sum))
  · rintro ⟨s, d⟩ ⟨hd, hs⟩
    dsimp only at hd hs ⊢
    unfold plan.room.units_loop.body
    by_cases hdn : d < alloc.vec.Vec.len rp.definitions
    · have hdn' : d.val < P.definitions.length := by
        have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
      simp only [hdn, ↓reduceIte]
      obtain ⟨D, hD, hsum, hle⟩ := rows_rust hprog hrep.2.2.1 d.val (by omega)
      step with row_count_spec rp d D hD (by rw [hsum]; exact hle) as ⟨rc, hrc⟩
      step as ⟨c, hc⟩
      have hc' : c.val = cl (rowsAt P d.val) := by
        rw [hc, cast_usize_u128, hrc, rowsAt_cl P hrep.2.2.1, hsum]
      step with sat_add_cl s c _ _ hs hc' as ⟨s1, hs1⟩
      step as ⟨d1, hd1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hs1, hd1, sum_range_succ']
    · have hdn' : ¬ d.val < P.definitions.length := by
        have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
      simp only [hdn, ↓reduceIte, spec_ok]
      have hde : d.val = P.definitions.length := by omega
      rw [hs, hde]
  · refine ⟨by simp, ?_⟩
    simp [cl_zero]

/-- A given member that holds amounts. -/
def AmQ (m : MemberDecl) : Prop := m.expr.IsGiven ∧ (Hnf.amountDim m.ty).isSome

theorem dimOpt_isSome {v : Option (alloc.vec.Vec (Usize × I64))} {D : Option Dimension}
    (h : RoomUnit.DimOptRep v D) : v.isSome = D.isSome := by
  cases v <;> cases D <;> simp_all [RoomUnit.DimOptRep]

open Classical in
/-- `given_member`: one for a given member, and whether it holds amounts. -/
theorem given_member_spec (rp : ir.program.Program) (P : Program) (hrep : ProgramRep rp P)
    (d i : Usize) (D : Definition) (hD : P.definitions[d.val]? = some D) (m : MemberDecl)
    (hm : D.members[i.val]? = some m) :
    plan.room.given_member rp d i ⦃ r =>
      r.1.val = (if m.expr.IsGiven then 1 else 0) ∧ (r.2 = true ↔ AmQ m) ⦄ := by
  obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hrep.1 hD
  obtain ⟨rm, hrm, hmr⟩ := PremMember_of_rep hdr hm
  obtain ⟨-, hty, -, hex⟩ := hmr
  unfold plan.room.given_member
  simp only [alloc.vec.Vec.index_slice_index]
  rw [vec_idx d hrd]
  simp only [bind_ok]
  rw [vec_idx i hrm]
  simp only [bind_ok]
  obtain ⟨node, hnode⟩ := exprRep_node hex
  rw [vec_idx rm.expr hnode]
  simp only [bind_ok]
  apply spec_bind (is_given_spec hex hnode)
  intro b hb
  cases b
  · have hg : ¬ m.expr.IsGiven := fun h => by simpa using hb.mpr h
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, hg]
    exact ⟨rfl, by simp [AmQ, hg]⟩
  · have hg : m.expr.IsGiven := hb.mp rfl
    simp only [↓reduceIte, hg]
    rw [RoomUnit.amount_dimension_eq, bind_ok]
    simp only [spec_ok, core.option.Option.is_some]
    refine ⟨rfl, ?_⟩
    rw [dimOpt_isSome (RoomUnit.amount_dimension_rep hty)]
    simp [AmQ, hg]

open Classical in
/-- The given members of the definition `q`. -/
noncomputable def gcnt (P : Program) (q : Nat) : Nat :=
  (P.definitions[q]?).elim 0 fun D => (D.members.filter fun m => decide m.expr.IsGiven).length

open Classical in
theorem given_inner_spec (rp : ir.program.Program) (P : Program) (hrep : ProgramRep rp P)
    (d : Usize) (D : Definition) (hD : P.definitions[d.val]? = some D) (base : Nat)
    (am0 : Bool) (n : U128) (am : Bool) (i : Usize)
    (hi : i.val ≤ D.members.length)
    (hn : n.val = cl (base + ((D.members.take i.val).filter fun m => decide m.expr.IsGiven).length))
    (ha : am = (am0 || (D.members.take i.val).any fun m => decide (AmQ m))) :
    plan.room.given_members_loop0_loop0 rp.exprs rp.definitions rp.measures rp.root n am d i ⦃ r =>
      r.1.val = cl (base + (D.members.filter fun m => decide m.expr.IsGiven).length) ∧
      r.2 = (am0 || D.members.any fun m => decide (AmQ m)) ⦄ := by
  obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hrep.1 hD
  have hml : rd.members.val.length = D.members.length := hdr.1.length_eq
  unfold plan.room.given_members_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (q : U128 × Bool × Usize) => D.members.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ D.members.length ∧
      q.1.val = cl (base + ((D.members.take q.2.2.val).filter fun m => decide m.expr.IsGiven).length) ∧
      q.2.1 = (am0 || (D.members.take q.2.2.val).any fun m => decide (AmQ m)))
  · rintro ⟨n, am, i⟩ ⟨hi, hn, ha⟩
    dsimp only at hi hn ha ⊢
    unfold plan.room.given_members_loop0_loop0.body
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    by_cases hil : i < alloc.vec.Vec.len rd.members
    · have hil' : i.val < D.members.length := by
        have := alloc.vec.Vec.len_val rd.members; scalar_tac
      simp only [hil, ↓reduceIte]
      have hm : D.members[i.val]? = some D.members[i.val] := List.getElem?_eq_getElem hil'
      step with given_member_spec rp P hrep d i D hD D.members[i.val] hm as ⟨k, b, hk, hb⟩
      have hk' : k.val = cl (if D.members[i.val].expr.IsGiven then 1 else 0) := by
        rw [hk]; split_ifs <;> simp [cl_one, cl_zero]
      step with sat_add_cl n k _ _ hn hk' as ⟨n1, hn1⟩
      have htk : D.members.take (i.val + 1) = D.members.take i.val ++ [D.members[i.val]] :=
        List.take_succ_eq_append_getElem hil'
      have hstep : (if am then (ok true : Result Bool) else ok b) = ok (am || b) := by
        cases am <;> rfl
      rw [hstep, bind_ok]
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hn1, hi1, htk, List.filter_append, List.length_append]
        congr 1
        split_ifs with h <;> simp [h, Nat.add_assoc]
      · rw [ha, hi1, htk, List.any_append]
        have : b = decide (AmQ D.members[i.val]) := by
          cases b <;> simp_all
        rw [this]
        simp [Bool.or_assoc]
    · have hil' : ¬ i.val < D.members.length := by
        have := alloc.vec.Vec.len_val rd.members; scalar_tac
      simp only [hil, ↓reduceIte, spec_ok]
      have hie : i.val = D.members.length := by omega
      rw [hie, List.take_length] at hn ha
      exact ⟨hn, ha⟩
  · exact ⟨hi, hn, ha⟩

open Classical in
/-- `given_members`: the given members (`Room.Mg`) and whether one of them holds amounts. -/
theorem given_members_spec (rp : ir.program.Program) (P : Program) (hrep : ProgramRep rp P) :
    plan.room.given_members rp ⦃ r =>
      r.1.val = cl (Room.Mg P) ∧
      (r.2 = true ↔ ∃ D ∈ P.definitions, ∃ m ∈ D.members, AmQ m) ⦄ := by
  have hn : rp.definitions.val.length = P.definitions.length := hrep.1.length_eq
  have hMg : Room.Mg P = ((List.range P.definitions.length).map (gcnt P)).sum := by
    unfold Room.Mg; rw [map_sum_range]; rfl
  unfold plan.room.given_members plan.room.given_members_loop0
  apply spec_mono (P₀ := fun (r : U128 × Bool) => r.1.val = cl (Room.Mg P) ∧
      r.2 = P.definitions.any fun D => D.members.any fun m => decide (AmQ m))
  · apply loop.spec_decr_nat (measure := fun (q : U128 × Bool × Usize) =>
        P.definitions.length - q.2.2.val)
      (inv := fun q => q.2.2.val ≤ P.definitions.length ∧
        q.1.val = cl (((List.range q.2.2.val).map (gcnt P)).sum) ∧
        q.2.1 = (P.definitions.take q.2.2.val).any fun D => D.members.any fun m => decide (AmQ m))
    · rintro ⟨n, am, d⟩ ⟨hd, hn', ha⟩
      dsimp only at hd hn' ha ⊢
      unfold plan.room.given_members_loop0.body
      by_cases hdn : d < alloc.vec.Vec.len rp.definitions
      · have hdn' : d.val < P.definitions.length := by
          have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
        simp only [hdn, ↓reduceIte]
        have hD : P.definitions[d.val]? = some P.definitions[d.val] := List.getElem?_eq_getElem hdn'
        step with given_inner_spec rp P hrep d P.definitions[d.val] hD _ am n am 0#usize
          (by simp) (by simpa using hn') (by simp) as ⟨n1, am1, hn1, ha1⟩
        step as ⟨d1, hd1⟩
        have htk : P.definitions.take (d.val + 1) =
            P.definitions.take d.val ++ [P.definitions[d.val]] :=
          List.take_succ_eq_append_getElem hdn'
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hn1, hd1, sum_range_succ']
          unfold gcnt; rw [hD]; rfl
        · rw [ha1, hd1, htk, List.any_append, ha]
          simp
      · have hdn' : ¬ d.val < P.definitions.length := by
          have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
        simp only [hdn, ↓reduceIte, spec_ok]
        have hde : d.val = P.definitions.length := by omega
        rw [hde, List.take_length] at ha
        rw [hde] at hn'
        exact ⟨by rw [hn', hMg], ha⟩
    · refine ⟨by simp, by simp [cl_zero], by simp⟩
  · rintro ⟨n, am⟩ ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2]
    simp [List.any_eq_true]

end Lemma.Link.RoomQ
