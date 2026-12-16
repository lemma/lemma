module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q35Small

/-! `plan::room` (`query_room`), the loops over the definitions after `row_depths`: the most rows
on a key (`Room.rhoMax`, `Room.rhoU`) and the instances and cells of the global walks (`Room.Ins`,
the first sum of `Room.Hglob`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

theorem cm_val : plan.room.CM.val = cl Room.Cm := by
  rw [show plan.room.CM = 3#u128 by unfold plan.room.CM; rfl]
  unfold Room.Cm
  rw [cl_of_le (by unfold planCap; omega)]
  rfl

theorem foldr_max_append (l : List Nat) (x : Nat) :
    (l ++ [x]).foldr max 0 = max (l.foldr max 0) x := by
  induction l with
  | nil => simp
  | cons y l ih => simp only [List.cons_append, List.foldr_cons, ih]; omega

theorem foldr_max_range_succ (f : Nat → Nat) (n : Nat) :
    ((List.range (n + 1)).map f).foldr max 0 = max (((List.range n).map f).foldr max 0) (f n) := by
  rw [List.range_succ, List.map_append, List.map_singleton, foldr_max_append]

/-- The most rows on the key of a site of a unit, per definition. -/
noncomputable def rhoUAt (P : Program) (A : Annotations) (N d : Nat) : Nat :=
  match P.definitions[d]? with
  | some D => if 0 < (D.tables.map (·.rows.length)).sum then rho P A N d else 0
  | none => 0

theorem rhoUAt_eq (P : Program) (A : Annotations) (N d : Nat) :
    rhoUAt P A N d = if 0 < rowsAt P d then rho P A N d else 0 := by
  unfold rhoUAt rowsAt
  cases P.definitions[d]? with
  | none => simp
  | some D => exact if_congr Iff.rfl rfl rfl

/-- The loop of `query_room` over the depths: `rho_max` and `rho_u`. -/
theorem rho_max_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (N : Nat) (hin : BudgetInputs rp ra P A)
    (rho : alloc.vec.Vec U128) (hrho : VRep rho.val P.definitions.length (Room.rho P A N)) :
    plan.room.query_room_with_loop1 rp.exprs rp.definitions rp.measures rp.root
      (alloc.vec.Vec.len rp.definitions) rho 0#u128 0#u128 0#usize ⦃ r =>
        r.1.val = cl (Room.rhoMax P A N) ∧ r.2.val = cl (Room.rhoU P A N) ⦄ := by
  have hprog : ProgramRep rp P := hin.1
  have hrep : Walkable P := hin.2.2.2.2.1
  have hn : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have hU : Room.rhoU P A N = ((List.range P.definitions.length).map (rhoUAt P A N)).foldr max 0 :=
    rfl
  rw [hU]
  unfold plan.room.query_room_with_loop1
  apply loop.spec_decr_nat (measure := fun (q : U128 × U128 × Usize) =>
      P.definitions.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ P.definitions.length ∧
      q.1.val = cl (((List.range q.2.2.val).map (Room.rho P A N)).foldr max 0) ∧
      q.2.1.val = cl (((List.range q.2.2.val).map (rhoUAt P A N)).foldr max 0))
  · rintro ⟨a, b, d⟩ ⟨hd, ha, hb⟩
    dsimp only at hd ha hb ⊢
    unfold plan.room.query_room_with_loop1.body
    by_cases hdn : d < alloc.vec.Vec.len rp.definitions
    · have hdn' : d.val < P.definitions.length := by
        have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
      simp only [hdn, ↓reduceIte]
      have hrl : d.val < rho.val.length := by rw [hrho.1]; exact hdn'
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx d (List.getElem?_eq_getElem hrl)]
      simp only [bind_ok]
      step with max_cl a rho.val[d.val] _ _ ha (hrho.2 _ hrl) as ⟨a1, ha1⟩
      obtain ⟨D, hD, hsum, hle⟩ := rows_rust hprog hrep.2.2.1 d.val (by omega)
      step with row_count_spec rp d D hD (by rw [hsum]; exact hle) as ⟨rc, hrc⟩
      have hb1 : (if rc > 0#usize then plan.room.max b rho.val[d.val] else ok b) ⦃ b1 =>
          b1.val = cl (((List.range (d.val + 1)).map (rhoUAt P A N)).foldr max 0) ⦄ := by
        rw [foldr_max_range_succ, rhoUAt_eq]
        by_cases hpos : 0 < rowsAt P d.val
        · have : rc > 0#usize := by scalar_tac
          simp only [this, ↓reduceIte, hpos]
          exact max_cl b rho.val[d.val] _ _ hb (hrho.2 _ hrl)
        · have : ¬ rc > 0#usize := by scalar_tac
          simp only [this, ↓reduceIte, hpos, spec_ok]
          rw [hb]
          congr 1
          omega
      apply spec_bind hb1
      intro b1 hb1'
      step as ⟨d1, hd1⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [ha1, hd1, foldr_max_range_succ]
      · rw [hb1', hd1]
    · have hdn' : ¬ d.val < P.definitions.length := by
        have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
      simp only [hdn, ↓reduceIte, spec_ok]
      have hde : d.val = P.definitions.length := by omega
      rw [hde] at ha hb
      exact ⟨ha, hb⟩
  · refine ⟨by simp, by simp [cl_zero], by simp [cl_zero]⟩

/-- The cells of the global walk per definition (the first sum of `Room.Hglob`). -/
noncomputable def hglobAt (P : Program) (A : Annotations) (N d : Nat) : Nat :=
  Cm * P.framesOf A N d *
    (3 + ((P.definitions[d]?).map (·.members.length)).getD 0 + 2 * appsOf P A d)

/-- The steps of the global walks per definition (the sum of `Room.Gst`): a step for each
application and `N + 1` for each given list of rows, per frame. -/
noncomputable def gstAt (P : Program) (A : Annotations) (N q : Nat) : Nat :=
  P.framesOf A N q * (appsOf P A q + rowLists P q * (N + 1))

/-- The loop of `query_room` over the frames: the instances, the steps and the cells of the global
walks. -/
theorem global_sizes_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (N : Nat) (hin : BudgetInputs rp ra P A)
    (frames : Slice U128) (hfr : VRep frames.val P.definitions.length (P.framesOf A N))
    (big_n : U128) (hbig : big_n.val = cl N)
    (ap rw : List (alloc.vec.Vec Usize)) (hl : ListsRep P A P.definitions.length ap rw)
    (applies rows_of : alloc.vec.Vec (alloc.vec.Vec Usize)) (happ : applies.val = ap)
    (hrw : rows_of.val = rw) :
    plan.room.query_room_with_loop2 rp.definitions frames (alloc.vec.Vec.len rp.definitions) big_n
      applies rows_of 0#u128 0#u128 0#u128 0#usize ⦃ r =>
        r.1.val = cl (((List.range P.definitions.length).map (P.framesOf A N)).sum) ∧
        r.2.1.val = cl (((List.range P.definitions.length).map (gstAt P A N)).sum) ∧
        r.2.2.val = cl (((List.range P.definitions.length).map (hglobAt P A N)).sum) ⦄ := by
  have hprog : ProgramRep rp P := hin.1
  have hn : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have h1 : (1#u128 : U128).val = cl 1 := by rw [cl_of_le (by unfold planCap; omega)]; rfl
  have h2 : (2#u128 : U128).val = cl 2 := by rw [cl_of_le (by unfold planCap; omega)]; rfl
  have h3 : (3#u128 : U128).val = cl 3 := by rw [cl_of_le (by unfold planCap; omega)]; rfl
  have hlen : ∀ {T : Type} (v : alloc.vec.Vec T) (x : Nat), v.val.length = x →
      ∀ c : U128, c = UScalar.cast .U128 (alloc.vec.Vec.len v) → c.val = cl x := by
    intro T v x hx c hc
    have h0 : (alloc.vec.Vec.len v).val = v.val.length := by simp
    have hle := usize_le_cap (alloc.vec.Vec.len v)
    rw [h0, hx] at hle
    rw [hc, cast_usize_u128, h0, hx, cl_of_le hle]
  unfold plan.room.query_room_with_loop2
  apply loop.spec_decr_nat (measure := fun (q : U128 × U128 × U128 × Usize) =>
      P.definitions.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ P.definitions.length ∧
      q.1.val = cl (((List.range q.2.2.2.val).map (P.framesOf A N)).sum) ∧
      q.2.1.val = cl (((List.range q.2.2.2.val).map (gstAt P A N)).sum) ∧
      q.2.2.1.val = cl (((List.range q.2.2.2.val).map (hglobAt P A N)).sum))
  · rintro ⟨a, g, b, d⟩ ⟨hd, ha, hg, hb⟩
    dsimp only at hd ha hg hb ⊢
    unfold plan.room.query_room_with_loop2.body
    by_cases hdn : d < alloc.vec.Vec.len rp.definitions
    · have hdn' : d.val < P.definitions.length := by
        have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
      simp only [hdn, ↓reduceIte]
      have hfl : d.val < frames.val.length := by rw [hfr.1]; exact hdn'
      rw [slice_at d (List.getElem?_eq_getElem hfl)]
      simp only [bind_ok]
      have hF := hfr.2 _ hfl
      step with sat_mul_cl plan.room.CM frames.val[d.val] _ _ cm_val hF as ⟨f, hf⟩
      step with sat_add_cl a frames.val[d.val] _ _ ha hF as ⟨a1, ha1⟩
      have hal : d.val < applies.val.length := by rw [happ, hl.1]; exact hdn'
      rw [vec_idx d (List.getElem?_eq_getElem hal)]
      simp only [bind_ok]
      have happs : applies.val[d.val].val.length = appsOf P A d.val := by
        rw [appsOf_eq P A ap rw hl d.val hdn']
        unfold idsAt ids
        simp [← happ, List.getElem?_eq_getElem hal]
      step as ⟨c2, hc2⟩
      have hc2' : c2.val = cl (appsOf P A d.val) := hlen _ _ happs c2 hc2
      have hrl : d.val < rows_of.val.length := by rw [hrw, hl.2.1]; exact hdn'
      rw [vec_idx d (List.getElem?_eq_getElem hrl)]
      simp only [bind_ok]
      have hrows : rows_of.val[d.val].val.length = rowLists P d.val := by
        rw [rowLists_eq P A ap rw hl d.val hdn']
        unfold idsAt ids
        simp [← hrw, List.getElem?_eq_getElem hrl]
      step as ⟨c3, hc3⟩
      have hc3' : c3.val = cl (rowLists P d.val) := hlen _ _ hrows c3 hc3
      step with sat_add_cl big_n 1#u128 _ _ hbig h1 as ⟨i5, hi5⟩
      step with sat_mul_cl c3 i5 _ _ hc3' hi5 as ⟨i6, hi6⟩
      step with sat_add_cl c2 i6 _ _ hc2' hi6 as ⟨ch, hch⟩
      step with sat_mul_cl frames.val[d.val] ch _ _ hF hch as ⟨i7, hi7⟩
      step with sat_add_cl g i7 _ _ hg hi7 as ⟨g1, hg1⟩
      have hD : P.definitions[d.val]? = some P.definitions[d.val] := List.getElem?_eq_getElem hdn'
      obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hprog.1 hD
      rw [vec_idx d hrd]
      simp only [bind_ok]
      have hml : rd.members.val.length = P.definitions[d.val].members.length := hdr.1.length_eq
      step as ⟨c1, hc1⟩
      have hc1' : c1.val = cl P.definitions[d.val].members.length := hlen _ _ hml c1 hc1
      step with sat_add_cl 3#u128 c1 _ _ h3 hc1' as ⟨i3, hi3⟩
      step as ⟨c4, hc4⟩
      have hc4' : c4.val = cl (appsOf P A d.val) := hlen _ _ happs c4 hc4
      step with sat_mul_cl 2#u128 c4 _ _ h2 hc4' as ⟨i6', hi6'⟩
      step with sat_add_cl i3 i6' _ _ hi3 hi6' as ⟨per, hper⟩
      step with sat_mul_cl f per _ _ hf hper as ⟨i7', hi7'⟩
      step with sat_add_cl b i7' _ _ hb hi7' as ⟨b1, hb1⟩
      step as ⟨d1, hd1⟩
      refine ⟨by omega, ?_, ?_, ?_, by omega⟩
      · rw [ha1, hd1, sum_range_succ']
      · rw [hg1, hd1, sum_range_succ']
        rfl
      · rw [hb1, hd1, sum_range_succ']
        unfold hglobAt
        rw [hD]
        simp only [Option.map_some, Option.getD_some]
    · have hdn' : ¬ d.val < P.definitions.length := by
        have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
      simp only [hdn, ↓reduceIte, spec_ok]
      have hde : d.val = P.definitions.length := by omega
      rw [hde] at ha hg hb
      exact ⟨ha, hg, hb⟩
  · refine ⟨by simp, by simp [cl_zero], by simp [cl_zero], by simp [cl_zero]⟩

end Lemma.Link.RoomQ
