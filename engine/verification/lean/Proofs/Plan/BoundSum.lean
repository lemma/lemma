module
public import Specification.Link.Plan
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.BoundFramesAll

/-! `plan::bound::program_bound`: the sum over the definitions of what their occurrences give and of
the frames times the rows of their tables, saturated at `2^100`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- The loop over the occurrences of one definition. -/
theorem pb_inner_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence)) (frames : Slice U128) (p : Usize)
    (v2 : alloc.vec.Vec plan.occurrences.Occurrence) (ls : List (Expr × Nat × Bool × Ann))
    (F : Nat) (Fv : U128) (S0 : Nat) (sum : U128)
    (hocc : occs.val[p.val]? = some v2) (hrep : List.Forall₂ (OccurrenceRep rp ra) v2.val ls)
    (hf : frames.val[p.val]? = some Fv) (hFv : Fv.val = min F planCap)
    (hs : sum.val = min S0 planCap) :
    plan.bound.program_bound_loop0_loop0 occs frames sum p 0#usize ⦃ r =>
      r.val = min (S0 + (ls.map (occFrames F)).sum) planCap ⦄ := by
  unfold plan.bound.program_bound_loop0_loop0 plan.bound.program_bound_loop0_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × Usize) => ls.length - q.2.val)
    (inv := fun q => q.2.val ≤ ls.length ∧
      q.1.val = min (S0 + ((ls.take q.2.val).map (occFrames F)).sum) planCap)
  · rintro ⟨s, j⟩ ⟨hj, hsv⟩
    simp only [alloc.vec.Vec.index_slice_index] at hj hsv ⊢
    rw [slice_at p hocc]
    simp only [bind_ok]
    by_cases hjl : j.val < ls.length
    · have hjl' : j < alloc.vec.Vec.len v2 := (vec_len_lt v2 j).mpr (by have := hrep.length_eq; omega)
      simp only [hjl', ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, ls[j.val]? = some x := ⟨ls[j.val], by simp [hjl]⟩
      obtain ⟨o, ho, hro⟩ := forall₂_getElem?' hrep hx
      rw [vec_idx j ho]
      simp only [bind_ok]
      obtain ⟨hr1, hr2, hr3, hr4⟩ := hro
      obtain ⟨here, hhere, hhle, hhs⟩ := here_ex o x F Fv hr2 hFv
      rw [slice_at p hf]
      simp only [bind_ok]
      rw [hhere]
      simp only [bind_ok]
      step with sat_add_spec s here hhle as ⟨s1, hs1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hs1, hsv, hhs, hj1, take_succ_sum (occFrames F) ls j.val x hx]
      congr 1
      omega
    · have hjl' : ¬ j < alloc.vec.Vec.len v2 := by
        rw [vec_len_lt]; have := hrep.length_eq; omega
      simp only [hjl', ↓reduceIte, spec_ok]
      have : j.val = ls.length := by omega
      rw [hsv, this, List.take_length]
  · exact ⟨by simp, by simpa using hs⟩

/-- What the definitions before `p` add to the bound. -/
def pbBefore (Lq : Nat → List (Expr × Nat × Bool × Ann)) (Fq Rq : Nat → Nat) (p : Nat) : Nat :=
  ((List.range p).map fun q => ((Lq q).map (occFrames (Fq q))).sum + Fq q * Rq q).sum

/-- The loop over the definitions. -/
theorem pb_outer_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence)) (frames : Slice U128)
    (Lq : Nat → List (Expr × Nat × Bool × Ann)) (Fq Rq : Nat → Nat) (S0 : Nat) (sum : U128)
    (hocc : ∀ q, q < rp.definitions.val.length → ∃ v2, occs.val[q]? = some v2 ∧
      List.Forall₂ (OccurrenceRep rp ra) v2.val (Lq q))
    (hfr : ∀ q, q < rp.definitions.val.length → ∃ Fv, frames.val[q]? = some Fv ∧
      Fv.val = min (Fq q) planCap)
    (hrows : ∀ q, q < rp.definitions.val.length → ∃ D, rp.definitions.val[q]? = some D ∧
      (D.tables.val.map fun t => t.rows.val.length).sum = Rq q ∧ Rq q ≤ Usize.max)
    (hs : sum.val = min S0 planCap) :
    plan.bound.program_bound_loop0 rp occs frames sum 0#usize ⦃ r =>
      r.val = min (S0 + pbBefore Lq Fq Rq rp.definitions.val.length) planCap ⦄ := by
  unfold plan.bound.program_bound_loop0 plan.bound.program_bound_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × Usize) => rp.definitions.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rp.definitions.val.length ∧
      q.1.val = min (S0 + pbBefore Lq Fq Rq q.2.val) planCap)
  · rintro ⟨s, p⟩ ⟨hp, hsv⟩
    simp only at hp hsv ⊢
    have hlen : (alloc.vec.Vec.len rp.definitions).val = rp.definitions.val.length :=
      alloc.vec.Vec.len_val _
    by_cases hpn : p < alloc.vec.Vec.len rp.definitions
    · simp only [hpn, ↓reduceIte]
      have hpn' : p.val < rp.definitions.val.length := by scalar_tac
      obtain ⟨v2, hv2, hrep⟩ := hocc p.val hpn'
      obtain ⟨Fv, hFv, hFvv⟩ := hfr p.val hpn'
      obtain ⟨D, hD, hDs, hDle⟩ := hrows p.val hpn'
      step with pb_inner_spec rp ra occs frames p v2 (Lq p.val) (Fq p.val) Fv
        (S0 + pbBefore Lq Fq Rq p.val) s hv2 hrep hFv hFvv hsv as ⟨s1, hs1⟩
      rw [slice_at p hFv]
      simp only [bind_ok]
      step with row_count_spec rp p D hD (by rw [hDs]; exact hDle) as ⟨rc, hrc⟩
      simp only [lift, bind_ok]
      step with sat_mul_spec as ⟨m, hm⟩
      have hmle : m.val ≤ planCap := by rw [hm]; omega
      step with sat_add_spec s1 m hmle as ⟨s2, hs2⟩
      step as ⟨p1, hp1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hs2, hm, hs1, cast_usize_u128, hrc, hDs, hFvv, clamp_mul_cap, hp1]
      unfold pbBefore
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    · simp only [hpn, ↓reduceIte, spec_ok]
      have : p.val = rp.definitions.val.length := by
        have : ¬ p.val < rp.definitions.val.length := fun h => hpn (by scalar_tac)
        omega
      rw [hsv, this]
  · refine ⟨by simp, ?_⟩
    simpa [pbBefore] using hs

theorem forall₂_map_eq {α β γ : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (f : α → γ) (g : β → γ) (hfg : ∀ a b, R a b → f a = g b) :
    l.map f = m.map g := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp [hfg _ _ hr, ih]

/-- The rows of the tables of the definition `q`. -/
noncomputable def rowsAt (P : Program) (q : Nat) : Nat :=
  (P.definitions[q]?).elim 0 (fun D => (D.tables.map fun t => t.rows.length).sum)

/-- The row count of any definition is bounded by the program-wide row count. -/
theorem rowsAt_le (P : Program) (hc : P.Counted) (q : Nat) :
    rowsAt P q ≤ Usize.max := by
  unfold rowsAt
  cases hq : P.definitions[q]? with
  | none => simp
  | some D =>
    simp only [Option.elim]
    have hD : D ∈ P.definitions := List.mem_of_getElem? hq
    have hsum := List.le_sum_of_mem (List.mem_map_of_mem (f := fun E : Definition =>
      (E.tables.map fun t => t.rows.length).sum) hD)
    have htotal := hc.2.2.2.2.1
    have hm : 4294967295 ≤ Usize.max := by scalar_tac
    unfold nameLimit at htotal
    omega

theorem Decide.programBound_of_encodable :
    ∀ (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program) (A : Annotations) (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (frames : Slice U128) (N : Nat),
    ProgramRep rp P → P.Encodable →
    List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx →
    List.Forall₂ (fun (f : U128) (d : Nat) => f.val = Nat.min (P.framesOf A N d) planCap)
      frames.val (List.range P.definitions.length) →
    ∃ b, plan.bound.program_bound rp occs frames = .ok b ∧
      b.val = Nat.min (P.bound A N) planCap := by
  classical
  intro rp ra P A occs frames N hprog hrep hocc hframes
  have hpl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have hocc' : ∀ q, q < rp.definitions.val.length → ∃ v2, occs.val[q]? = some v2 ∧
      List.Forall₂ (OccurrenceRep rp ra) v2.val (occsAt P A q) := by
    intro q hq
    have hq' : q < P.definitions.length := by omega
    obtain ⟨D, hD⟩ : ∃ D, P.definitions[q]? = some D := ⟨P.definitions[q], by simp [hq']⟩
    have hz : P.definitions.zipIdx[q]? = some (D, q) := by simp [hD]
    obtain ⟨v2, hv2, hr⟩ := forall₂_getElem?' hocc hz
    refine ⟨v2, hv2, ?_⟩
    unfold occsAt
    rw [hD]
    exact hr
  have hfr : ∀ q, q < rp.definitions.val.length → ∃ Fv, frames.val[q]? = some Fv ∧
      Fv.val = min (P.framesOf A N q) planCap := by
    intro q hq
    have hq' : q < P.definitions.length := by omega
    have hz : (List.range P.definitions.length)[q]? = some q := by simp [hq']
    exact forall₂_getElem?' hframes hz
  have hrows : ∀ q, q < rp.definitions.val.length → ∃ D, rp.definitions.val[q]? = some D ∧
      (D.tables.val.map fun t => t.rows.val.length).sum = rowsAt P q ∧ rowsAt P q ≤ Usize.max := by
    intro q hq
    have hq' : q < P.definitions.length := by omega
    obtain ⟨D, hD⟩ : ∃ D, P.definitions[q]? = some D := ⟨P.definitions[q], by simp [hq']⟩
    obtain ⟨D', hD', hdr⟩ := forall₂_getElem?' hprog.1 hD
    refine ⟨D', hD', ?_, rowsAt_le P hrep.2.1 q⟩
    unfold rowsAt
    rw [hD]
    simp only [Option.elim]
    have := forall₂_map_eq hdr.2.2 (fun t : ir.program.Table => t.rows.val.length)
      (fun t : Table => t.rows.length) (fun a b h => h.2.length_eq)
    rw [this]
  unfold plan.bound.program_bound
  have hloop := pb_outer_spec rp ra occs frames (occsAt P A) (P.framesOf A N) (rowsAt P) 0 0#u128
    hocc' hfr hrows (by simp)
  obtain ⟨b, hb, hbv⟩ := Lemma.Proofs.spec_imp_exists hloop
  refine ⟨b, hb, ?_⟩
  rw [hbv, hpl, bound_eq]
  unfold pbBefore
  have h := zipIdx_map_range P.definitions
    (fun D q => ((D.occs A q 0).map (occFrames (P.framesOf A N q))).sum +
      P.framesOf A N q * (D.tables.map fun t => t.rows.length).sum) 0
  simp only [Nat.zero_add]
  rw [h]
  congr 2
  apply List.map_congr_left
  intro q _
  unfold occsAt rowsAt
  cases P.definitions[q]? <;> simp

theorem Decide.programBound_proof : Decide.programBound := by
  intro rp ra P A occs frames N hin
  exact Decide.programBound_of_encodable rp ra P A occs frames N hin.1 hin.2.2.2.2.1.2

end Lemma.Link
