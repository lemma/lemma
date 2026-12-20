module
public import Proofs.Reasons.TypingSizeFolds

/-! The loops of the size spot that decide a property of some row. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

theorem usize_succ (k : Usize) (n : Nat) (hk : k.val < n) (hn : n ≤ Usize.max) :
    ∃ k1 : Usize, k + 1#usize = ok k1 ∧ k1.val = k.val + 1 := by
  have h := Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac)
  obtain ⟨z, hz, hz2⟩ := Lemma.Proofs.spec_imp_exists h
  exact ⟨z, hz, by rw [hz2]; simp⟩

/-- The end of the body of a loop that or's a property of the row into the flag. -/
theorem or_tail (n : Nat) (b acc : Bool) (k : Usize) (hk : k.val < n) (hn : n ≤ Usize.max)
    (Φ : Prop) (hb : b = true ↔ ¬ Φ) :
    ∃ acc' k1, (do
        let found1 ← (if b = true then ok acc else ok true)
        let k1 ← k + 1#usize
        ok (cont (found1, k1)) : Result (ControlFlow (Bool × Usize) Bool)) = ok (cont (acc', k1)) ∧
      k1.val = k.val + 1 ∧ (acc' = true ↔ acc = true ∨ Φ) := by
  obtain ⟨k1, hk1, hk1v⟩ := usize_succ k n hk hn
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte, bind_ok, hk1]
    refine ⟨acc, k1, rfl, hk1v, ?_⟩
    constructor
    · intro h; exact Or.inl h
    · rintro (h | h)
      · exact h
      · exact absurd h (hb.mp hbt)
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte, bind_ok, hk1]
    refine ⟨true, k1, rfl, hk1v, ?_⟩
    simp only [true_iff]
    right
    by_contra hΦ
    exact hbt (hb.mpr hΦ)

/-- Some row has a size that is a number that is not greater than zero. -/
theorem size_not_positive_spec {rp : ir.program.Program} (d : Usize) {rd : ir.program.Definition}
    {D : Definition} (hrd : rp.definitions.val[d.val]? = some rd)
    (hdr : DefRep rp.exprs.nodes.val rd D) (rows : Slice (Usize × Usize)) {ml ul : Nat}
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul) :
    plan.typing_reasons.size_not_positive rp d rows ⦃ b =>
      b = true ↔ ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
        ∃ q, r.size = .number q ∧ ¬ 0 < q ⦄ := by
  unfold plan.typing_reasons.size_not_positive plan.typing_reasons.size_not_positive_loop
  have h := rows_fold_or hdr hrows
    (fun found k => plan.typing_reasons.size_not_positive_loop.body rp d rows found k)
    (fun _ r => ∃ q, r.size = .number q ∧ ¬ 0 < q)
    (by
      intro acc k hk
      unfold plan.typing_reasons.size_not_positive_loop.body
      have : ¬ k < Slice.len rows := fun h => hk ((slice_len_lt rows k).mp h)
      simp [this])
    (by
      intro acc k hk i1 i2 t r rt rr hkr ht hr hrt hrr htr hrrp hm hn
      unfold plan.typing_reasons.size_not_positive_loop.body
      have hlt : k < Slice.len rows := (slice_len_lt rows k).mpr hk
      simp only [hlt, ↓reduceIte, alloc.vec.Vec.index_slice_index, vec_idx d hrd, slice_at k hkr,
        bind_ok, uncurry_apply_pair, vec_idx i1 hrt, vec_idx i2 hrr]
      obtain ⟨b, hb, hbi⟩ := Lemma.Proofs.spec_imp_exists (PremLiteralPositive_spec (rp := rp) rr.size r.size hrrp.2)
      rw [hb]
      simp only [bind_ok]
      exact or_tail rows.val.length b acc k hk rows.property (∃ q, r.size = .number q ∧ ¬ 0 < q)
        (by
          rw [hbi]
          constructor
          · intro h ⟨q, hq, hq2⟩; exact hq2 (h q hq)
          · intro h q hq
            by_contra hq2
            exact h ⟨q, hq, hq2⟩))
    false
  refine spec_mono h ?_
  intro b hb
  rw [hb]
  simp

/-- Some row has a size that reads a `given`. -/
theorem size_reads_given_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A) (d : Usize) (dl : Nat)
    (hd : NatRep d dl) {rd : ir.program.Definition} {D : Definition}
    (hD : P.definitions[dl]? = some D) (hdr : DefRep rp.exprs.nodes.val rd D)
    (rows : Slice (Usize × Usize)) {ml ul : Nat}
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul) :
    plan.typing_reasons.size_reads_given rp ra d rows ⦃ b =>
      b = true ↔ ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
        (Expr.occ (A.size dl ml ul) r.size).any (fun x => decide x.1.IsGiven) = true ⦄ := by
  unfold plan.typing_reasons.size_reads_given plan.typing_reasons.size_reads_given_loop
  have h := rows_fold_or hdr hrows
    (fun found k => plan.typing_reasons.size_reads_given_loop.body rp ra d rows found k)
    (fun t r => (Expr.occ (A.size dl ml ul) r.size).any (fun x => decide x.1.IsGiven) = true)
    (by
      intro acc k hk
      unfold plan.typing_reasons.size_reads_given_loop.body
      have : ¬ k < Slice.len rows := fun h => hk ((slice_len_lt rows k).mp h)
      simp [this])
    (by
      intro acc k hk i1 i2 t r rt rr hkr ht hr hrt hrr htr hrrp hm hn
      unfold plan.typing_reasons.size_reads_given_loop.body
      have hlt : k < Slice.len rows := (slice_len_lt rows k).mpr hk
      simp only [hlt, ↓reduceIte, slice_at k hkr, bind_ok, uncurry_apply_pair]
      obtain ⟨b, hb, hbi⟩ := Lemma.Proofs.spec_imp_exists (PremReadsNoGiven_spec Produce.occurrences_proof hI d
        i1 i2 dl D t r hd hD ht hr)
      rw [hb]
      simp only [bind_ok]
      subst hm hn
      exact or_tail rows.val.length b acc k hk rows.property _ hbi)
    false
  refine spec_mono h ?_
  intro b hb
  rw [hb]
  simp

end Lemma.Link
