module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.RunBounds
public import Proofs.Plan.BoundSize
public import Proofs.Room.Q1Cnt
public import Proofs.Machine.ShapeCost
public import Proofs.Machine.CostList

/-! The two maxima computed by the request-sized planner over the shared occurrence table. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Machine

namespace Lemma.Link.RoomQ

def CoversLengths (xs : List (Expr × Nat × Bool × Ann)) (s l : Nat) : Prop :=
  ∀ x ∈ xs, x.1.operandCount ≤ s ∧ x.2.2.2.length ≤ l

theorem row_bounds_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (d : Usize) (row : alloc.vec.Vec plan.occurrences.Occurrence)
    (xs : List (Expr × Nat × Bool × Ann)) (hr : occs.val[d.val]? = some row)
    (hrep : List.Forall₂ (OccurrenceRep rp ra) row.val xs)
    (hcnt : ∀ x ∈ xs, x.1.parts.length < nameLimit)
    (hs : CoversLengths xs largest longest)
    (s l : U128) (hs0 : s.val ≤ largest) (hl0 : l.val ≤ longest) :
    plan.room.run_bounds_loop0_loop0 rp ra occs s l d 0#usize ⦃ r =>
      r.1 = rp ∧ s.val ≤ r.2.1.val ∧ r.2.1.val ≤ largest ∧
      l.val ≤ r.2.2.val ∧ r.2.2.val ≤ longest ∧ CoversLengths xs r.2.1.val r.2.2.val ⦄ := by
  have hlen := hrep.length_eq
  unfold plan.room.run_bounds_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × U128 × Usize) => xs.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ xs.length ∧ s.val ≤ q.1.val ∧ q.1.val ≤ largest ∧
      l.val ≤ q.2.1.val ∧ q.2.1.val ≤ longest ∧
      CoversLengths (xs.take q.2.2.val) q.1.val q.2.1.val)
  · rintro ⟨shape, lists, i⟩ ⟨hi, hsi, hsi', hli, hli', hinv⟩
    dsimp only at *
    unfold plan.room.run_bounds_loop0_loop0.body
    rw [slice_at d hr]
    simp only [bind_ok, alloc.vec.Vec.index_slice_index]
    by_cases hlt : i < alloc.vec.Vec.len row
    · simp only [hlt, ↓reduceIte]
      have hix : i.val < xs.length := by have := (vec_len_lt row i).mp hlt; omega
      obtain ⟨x, hx⟩ : ∃ x, xs[i.val]? = some x := ⟨xs[i.val], List.getElem?_eq_getElem hix⟩
      obtain ⟨o, ho, he, -, -, ha⟩ := forall₂_getElem?' hrep hx
      obtain ⟨n, hn⟩ := PremNode_of_rep he
      obtain ⟨a, hlength, hav⟩ := AnnRefRep.length ha
      rw [vec_idx i ho]
      simp only [bind_ok, vec_idx o.expr hn]
      have hfit := nodeParts_fit_of_counted he hn (hcnt x (List.mem_of_getElem? hx))
      step with operand_count_spec he hn (fun _ => hfit) as ⟨cnt, hcv⟩
      simp only [lift, bind_ok, hlength]
      step with max_spec shape _ as ⟨s', hshape⟩
      step with max_spec lists _ as ⟨l', hlists⟩
      rw [cast_usize_u128, hcv] at hshape
      rw [cast_usize_u128, hav] at hlists
      step as ⟨i', hnext⟩
      obtain ⟨hsx, hlx⟩ := hs x (List.mem_of_getElem? hx)
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, by omega⟩
      intro y hy
      rw [hnext, List.take_add_one, hx] at hy
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · obtain ⟨hsy, hly⟩ := hinv y hy
        exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hn : ¬ i.val < row.val.length := fun h => hlt ((vec_len_lt row i).mpr h)
      rw [show i.val = xs.length by omega, List.take_length] at hinv
      exact ⟨trivial, hsi, hsi', hli, hli', hinv⟩
  · exact ⟨by simp, le_rfl, hs0, le_rfl, hl0, by simp [CoversLengths]⟩

def CoversRows (P : Program) (A : Annotations) (n s l : Nat) : Prop :=
  ∀ d < n, ∀ D : Definition, P.definitions[d]? = some D →
    CoversLengths (D.occs A d 0) s l ∧
      ((D.occs A d 0).filter fun x => x.1.bodyOp?.isSome).length ≤ s

theorem run_bounds_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hin : BudgetInputs rp ra P A)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (hoccs : List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx)
    (hs : ShapesWithin P A largest) (hl : RootListsWithin P A longest) (hf : Shaped P A) :
    plan.room.run_bounds rp ra occs ⦃ r => r.1.val ≤ largest ∧ r.2.val ≤ longest ∧
      ShapesWithin P A r.1.val ∧ RootListsWithin P A r.2.val ⦄ := by
  have hlen : occs.val.length = P.definitions.length := by simpa using hoccs.length_eq
  unfold plan.room.run_bounds plan.room.run_bounds_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : ir.program.Program × U128 × U128 × Usize) =>
      P.definitions.length - q.2.2.2.val)
    (inv := fun q => q.1 = rp ∧ q.2.2.2.val ≤ P.definitions.length ∧
      q.2.1.val ≤ largest ∧ q.2.2.1.val ≤ longest ∧
      CoversRows P A q.2.2.2.val q.2.1.val q.2.2.1.val)
  · rintro ⟨program, shape, lists, d⟩ ⟨hprog, hd, hs0, hl0, hinv⟩
    dsimp only at *
    subst program
    unfold plan.room.run_bounds_loop0.body
    by_cases hlt : d < Slice.len occs
    · simp only [hlt, ↓reduceIte]
      have hd' : d.val < P.definitions.length := by have := (slice_len_lt occs d).mp hlt; omega
      obtain ⟨D, hD⟩ : ∃ D, P.definitions[d.val]? = some D :=
        ⟨P.definitions[d.val], List.getElem?_eq_getElem hd'⟩
      have hz : P.definitions.zipIdx[d.val]? = some (D, d.val) := by simp [hD]
      obtain ⟨row, hr, hrow⟩ := forall₂_getElem?' hoccs hz
      have hcnt : ∀ x ∈ D.occs A d.val 0, x.1.parts.length < nameLimit := by
        intro x hx
        obtain ⟨_, _, _, _, _, _, hcE, _⟩ := hin.2.2.2.2.1.2.2.1
        exact (hcE x.1 (occs_hasExpr P A d.val D 0 hD x hx)).1
      obtain ⟨hshape, hbodies⟩ := hs _ _ hD
      have hcovered : CoversLengths (D.occs A d.val 0) largest longest := by
        intro x hx
        refine ⟨hshape x hx, ?_⟩
        obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.mp hx
        cases occFuel_within _ _ _ _ _ (hl _ _ hD r hr) x hxr with
        | node h _ => exact h
      step with row_bounds_spec rp ra occs d row _ hr hrow hcnt hcovered shape lists hs0 hl0
        as ⟨rp', s', l', heq, hsg, hsc, hlg, hlc, hcovered'⟩
      subst rp'
      rw [slice_at d hr]
      simp only [bind_ok]
      step with bodies_spec rp ra (alloc.vec.Vec.deref row) (D.occs A d.val 0)
        (by simpa using hrow) as ⟨bn, hbn⟩
      simp only [lift, bind_ok]
      step with max_spec s' _ as ⟨s'', hs''⟩
      rw [cast_usize_u128, hbn] at hs''
      step as ⟨d', hd1⟩
      refine ⟨by omega, by omega, hlc, ?_, by omega⟩
      intro j hj D' hD'
      rcases lt_or_eq_of_le (show j ≤ d.val by omega) with hj' | rfl
      · obtain ⟨hx, hb⟩ := hinv j hj' D' hD'
        refine ⟨?_, by omega⟩
        intro x hx'
        obtain ⟨a, b⟩ := hx x hx'
        exact ⟨by omega, by omega⟩
      · rw [hD] at hD'
        cases hD'
        refine ⟨?_, by omega⟩
        intro x hx
        obtain ⟨a, b⟩ := hcovered' x hx
        exact ⟨by omega, b⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hn : ¬ d.val < occs.val.length := fun h => hlt ((slice_len_lt occs d).mpr h)
      rw [show d.val = P.definitions.length by omega] at hinv
      refine ⟨hs0, hl0, ?_, root_lists_of_occ_lengths hf ?_⟩
      · intro j D hD
        obtain ⟨hx, hb⟩ := hinv j (List.getElem?_eq_some_iff.mp hD).1 D hD
        exact ⟨fun x hm => (hx x hm).1, hb⟩
      · intro j D hD x hx
        exact ((hinv j (List.getElem?_eq_some_iff.mp hD).1 D hD).1 x hx).2
  · exact ⟨rfl, by simp, by simp, by simp, by simp [CoversRows]⟩

end Lemma.Link.RoomQ
