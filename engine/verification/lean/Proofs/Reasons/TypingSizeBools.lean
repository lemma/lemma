module
public import Proofs.Plan.WalkRead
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
theorem or_tail (b acc : Bool) (i j next : Usize) (inc : j + 1#usize = ok next)
    (Φ : Prop) (hb : b = true ↔ ¬ Φ) :
    ∃ acc', (do
        let found1 ← (if b = true then ok acc else ok true)
        let r ← j + 1#usize
        ok (cont (found1,i,r)) : Result (ControlFlow (Bool × RowCursor) Bool)) = ok (cont (acc',i,next)) ∧
        (acc' = true ↔ acc = true ∨ Φ) := by
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte, bind_ok, inc]
    refine ⟨acc, rfl, ?_⟩
    constructor
    · intro h; exact Or.inl h
    · rintro (h | h)
      · exact h
      · exact absurd h (hb.mp hbt)
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte, bind_ok, inc]
    refine ⟨true, rfl, ?_⟩
    simp only [true_iff]
    right
    by_contra hΦ
    exact hbt (hb.mpr hΦ)

/-- Some row has a size that is a number that is not greater than zero. -/
theorem size_not_positive_spec {rp : ir.program.Program} (d : Usize) {rd : ir.program.Definition}
    {D : Definition} (hrd : rp.definitions.val[d.val]? = some rd)
    (hdr : DefRep rp.exprs.nodes.val rd D) (rows : Slice (Usize × Usize)) {ml ul : Nat}
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul)
    {key : RowCursor} (scan : RowsRead rp d key D ml ul) :
    plan.typing_reasons.size_not_positive rp d key ⦃ b =>
      b = true ↔ ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
        ∃ q, r.size = .number q ∧ ¬ 0 < q ⦄ := by
  unfold plan.typing_reasons.size_not_positive plan.typing_reasons.size_not_positive_loop
  have h := rows_fold_or hdr hrows scan
    (fun found k => plan.typing_reasons.size_not_positive_loop.body rp d key found k.1 k.2)
    (fun _ r => ∃ q, r.size = .number q ∧ ¬ 0 < q)
    (by
      intro acc k hk
      unfold plan.typing_reasons.size_not_positive_loop.body
      simp [hk])
    (by
      intro acc k i1 i2 next t r rt rr found hk1 ht hr hrt hrr htr hrrp hm hn
      unfold plan.typing_reasons.size_not_positive_loop.body
      simp only [found, alloc.vec.Vec.index_slice_index, vec_idx d hrd,
        bind_ok, uncurry_apply_pair, vec_idx i1 hrt, vec_idx i2 hrr]
      obtain ⟨b, hb, hbi⟩ := Lemma.Proofs.spec_imp_exists (PremLiteralPositive_spec (rp := rp) rr.size r.size hrrp.2)
      rw [hb]
      simp only [bind_ok]
      exact or_tail b acc i1 i2 next hk1 (∃ q, r.size = .number q ∧ ¬ 0 < q)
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
    {A : Annotations} (d : Usize) (dl : Nat)
    {rd : ir.program.Definition} {D : Definition}
    (hrd : rp.definitions.val[d.val]? = some rd)
    {walk : plan.occurrences.DefinitionWalk} (rep : DefinitionWalkRep rp ra A walk (D,dl)) (hdr : DefRep rp.exprs.nodes.val rd D)
    (rows : Slice (Usize × Usize)) {ml ul : Nat}
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul)
    {key : RowCursor} (scan : RowsRead rp d key D ml ul) :
    plan.typing_reasons.size_reads_given rp walk d key ⦃ b =>
      b = true ↔ ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
        (Expr.occ (A.size dl ml ul) r.size).any (fun x => decide x.1.IsGiven) = true ⦄ := by
  unfold plan.typing_reasons.size_reads_given plan.typing_reasons.size_reads_given_loop
  have h := rows_fold_or hdr hrows scan
    (fun found k => plan.typing_reasons.size_reads_given_loop.body rp walk d key found k.1 k.2)
    (fun t r => (Expr.occ (A.size dl ml ul) r.size).any (fun x => decide x.1.IsGiven) = true)
    (by
      intro acc k hk
      unfold plan.typing_reasons.size_reads_given_loop.body
      simp [hk])
    (by
      intro acc k i1 i2 next t r rt rr found hk1 ht hr hrt hrr htr hrrp hm hn
      unfold plan.typing_reasons.size_reads_given_loop.body
      simp only [found, bind_ok, uncurry_apply_pair]
      obtain ⟨occ,call,rel⟩ := rep.row hdr i1 i2 ht hr
      have valid : ∀ (k : Nat) (o : plan.occurrences.Occurrence), occ.val[k]? = some o → ∃ n, rp.exprs.nodes.val[o.expr.val]? = some n := by
        intro k o hit
        obtain ⟨x, _, hx⟩ := Tt_F2_get' rel k o hit
        exact Lemma.Link.ExprRep.node hx.1
      obtain ⟨b,hb,ok⟩ := spec_imp_exists (PremReadsLoop_spec rp occ valid)
      have hbi := ok.trans (PremOccAny_iff rel)
      simp only [HeapSpec.vec_index_ok hrd,bind_ok,call,plan.premises.no_given,hb]
      subst hm hn
      exact or_tail b acc i1 i2 next hk1 _ hbi)
    false
  refine spec_mono h ?_
  intro b hb
  rw [hb]
  simp

end Lemma.Link
