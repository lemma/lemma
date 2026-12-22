module
public import Proofs.Primitives.Decode

/-! The merge of two dimensions that `primitives::combined_into` makes: what keeps true at every step
of its loop, as statements about lists. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

theorem dimOf_append (l m : List (Usize × I64)) : dimOf (l ++ m) = dimOf l + dimOf m := by
  induction l with
  | nil => simp [dimOf]
  | cons p l ih => simp [dimOf, ih, add_assoc]

theorem dimOf_singleton (p : Usize × I64) : dimOf [p] = Finsupp.single p.1.val p.2.val := by
  simp [dimOf]

theorem DimShape.snoc {l : List (Usize × I64)} {p : Usize × I64} (h : DimShape l)
    (hlt : ∀ q ∈ l, q.1.val < p.1.val) (hp : p.2.val ≠ 0) : DimShape (l ++ [p]) := by
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_append]
    exact ⟨h.1, List.pairwise_singleton _ _, by simpa using hlt⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h.2 q hq
    · rw [List.mem_singleton.mp hq]; exact hp

theorem DimShape.drop {l : List (Usize × I64)} (h : DimShape l) (k : ℕ) : DimShape (l.drop k) :=
  ⟨h.1.sublist (List.drop_sublist _ _), fun q hq => h.2 q (List.mem_of_mem_drop hq)⟩

/-- Entry `i` of a shaped list is below the entries after it. -/
theorem DimShape.lt_drop {l : List (Usize × I64)} (h : DimShape l) {i : ℕ} (hi : i < l.length)
    {q : Usize × I64} (hq : q ∈ l.drop (i + 1)) : l[i].1.val < q.1.val := by
  have hd := h.drop i
  rw [List.drop_eq_getElem_cons hi] at hd
  exact hd.head.2 q hq

theorem DimShape.ne_zero_getElem {l : List (Usize × I64)} (h : DimShape l) {i : ℕ}
    (hi : i < l.length) : l[i].2.val ≠ 0 := h.2 _ (List.getElem_mem hi)

theorem mem_drop_succ {l : List (Usize × I64)} {i : ℕ} (hi : i < l.length)
    {q : Usize × I64} (hq : q ∈ l.drop (i + 1)) : q ∈ l.drop i := by
  rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_of_mem _ hq

theorem mem_drop_cases {l : List (Usize × I64)} {i : ℕ} (hi : i < l.length)
    {q : Usize × I64} (hq : q ∈ l.drop i) : q = l[i] ∨ q ∈ l.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi] at hq
  exact List.mem_cons.mp hq

/-- The sign of the second dimension. -/
def sgn (s : Bool) : ℤ := if s then -1 else 1

/-- What keeps true while two dimensions are merged: `out` stands for the first `i` entries of
`A` plus, or minus, the first `j` entries of `B`, and is below all the others. -/
def MergeInv (s : Bool) (A B out : List (Usize × I64)) (i j : ℕ) : Prop :=
  i ≤ A.length ∧ j ≤ B.length ∧ DimShape out ∧
    dimOf out = dimOf (A.take i) + sgn s • dimOf (B.take j) ∧
    (∀ p ∈ out, ∀ q ∈ A.drop i, p.1.val < q.1.val) ∧
    (∀ p ∈ out, ∀ q ∈ B.drop j, p.1.val < q.1.val) ∧ out.length ≤ i + j

theorem MergeInv.start (s : Bool) (A B : List (Usize × I64)) : MergeInv s A B [] 0 0 :=
  ⟨by simp, by simp, DimShape.nil, by simp [dimOf], by simp, by simp, by simp⟩

theorem MergeInv.stepA {s : Bool} {A B out : List (Usize × I64)} {i j : ℕ} (hA : DimShape A)
    (hB : DimShape B) (h : MergeInv s A B out i j) (hi : i < A.length)
    (hc : B.length ≤ j ∨ ∃ hj : j < B.length, A[i].1.val < B[j].1.val) :
    MergeInv s A B (out ++ [A[i]]) (i + 1) j := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hmem : A[i] ∈ A.drop i := by
    rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self
  refine ⟨hi, h2, ?_, ?_, ?_, ?_, ?_⟩
  · exact h3.snoc (fun q hq => h5 q hq _ hmem) (hA.ne_zero_getElem hi)
  · rw [dimOf_append, h4, dimOf_singleton, List.take_succ_eq_append_getElem hi, dimOf_append,
      dimOf_singleton]
    abel
  · intro p hp q hq
    rcases List.mem_append.mp hp with hp | hp
    · exact h5 p hp q (mem_drop_succ hi hq)
    · rw [List.mem_singleton.mp hp]; exact hA.lt_drop hi hq
  · intro p hp q hq
    rcases List.mem_append.mp hp with hp | hp
    · exact h6 p hp q hq
    · rw [List.mem_singleton.mp hp]
      rcases hc with hc | ⟨hj, hlt⟩
      · rw [List.drop_of_length_le hc] at hq; simp at hq
      · rcases mem_drop_cases hj hq with rfl | hq
        · exact hlt
        · exact hlt.trans (hB.lt_drop hj hq)
  · simp only [List.length_append, List.length_singleton]; omega

theorem MergeInv.stepB {s : Bool} {A B out : List (Usize × I64)} {i j : ℕ} (hA : DimShape A)
    (hB : DimShape B) (h : MergeInv s A B out i j) (hj : j < B.length)
    (hc : A.length ≤ i ∨ ∃ hi : i < A.length, B[j].1.val < A[i].1.val) (e : I64) (u : Usize)
    (hu : u.val = B[j].1.val) (he : e.val = sgn s * B[j].2.val) :
    MergeInv s A B (out ++ [(u, e)]) i (j + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hmem : B[j] ∈ B.drop j := by
    rw [List.drop_eq_getElem_cons hj]; exact List.mem_cons_self
  have hs : sgn s ≠ 0 := by unfold sgn; split_ifs <;> simp
  refine ⟨h1, hj, ?_, ?_, ?_, ?_, ?_⟩
  · refine h3.snoc (fun q hq => ?_) ?_
    · have := h6 q hq _ hmem
      simpa [hu] using this
    · simp only [he]; exact mul_ne_zero hs (hB.ne_zero_getElem hj)
  · rw [dimOf_append, h4, dimOf_singleton, List.take_succ_eq_append_getElem hj, dimOf_append,
      dimOf_singleton]
    simp only [hu, he, Finsupp.smul_single, smul_eq_mul, smul_add]
    abel
  · intro p hp q hq
    rcases List.mem_append.mp hp with hp | hp
    · exact h5 p hp q hq
    · rw [List.mem_singleton.mp hp]
      simp only [hu]
      rcases hc with hc | ⟨hi, hlt⟩
      · rw [List.drop_of_length_le hc] at hq; simp at hq
      · rcases mem_drop_cases hi hq with rfl | hq
        · exact hlt
        · exact hlt.trans (hA.lt_drop hi hq)
  · intro p hp q hq
    rcases List.mem_append.mp hp with hp | hp
    · exact h6 p hp q (mem_drop_succ hj hq)
    · rw [List.mem_singleton.mp hp]
      simp only [hu]
      exact hB.lt_drop hj hq
  · simp only [List.length_append, List.length_singleton]; omega

theorem MergeInv.stepC {s : Bool} {A B out out' : List (Usize × I64)} {i j : ℕ}
    (hA : DimShape A) (hB : DimShape B) (h : MergeInv s A B out i j) (hi : i < A.length)
    (hj : j < B.length) (hk : A[i].1.val = B[j].1.val) (t : ℤ)
    (ht : t = A[i].2.val + sgn s * B[j].2.val)
    (hout : (t = 0 ∧ out' = out) ∨ ∃ e : I64, e.val = t ∧ t ≠ 0 ∧ out' = out ++ [(A[i].1, e)]) :
    MergeInv s A B out' (i + 1) (j + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hmemA : A[i] ∈ A.drop i := by
    rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self
  have hdim : dimOf out' = dimOf out + Finsupp.single A[i].1.val t := by
    rcases hout with ⟨h0, rfl⟩ | ⟨e, he, h0, rfl⟩
    · simp [h0]
    · rw [dimOf_append, dimOf_singleton]; simp only [he]
  refine ⟨hi, hj, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hout with ⟨h0, rfl⟩ | ⟨e, he, h0, rfl⟩
    · exact h3
    · exact h3.snoc (fun q hq => h5 q hq A[i] hmemA) (by simpa [he] using h0)
  · rw [hdim, h4, List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hj,
      dimOf_append, dimOf_append, dimOf_singleton, dimOf_singleton, ht, ← hk]
    simp only [Finsupp.smul_single, smul_eq_mul, smul_add, Finsupp.single_add]
    abel
  · intro p hp q hq
    have hpq : ∀ q ∈ A.drop (i + 1), A[i].1.val < q.1.val := fun q hq => hA.lt_drop hi hq
    rcases hout with ⟨h0, rfl⟩ | ⟨e, he, h0, rfl⟩
    · exact h5 p hp q (mem_drop_succ hi hq)
    · rcases List.mem_append.mp hp with hp | hp
      · exact h5 p hp q (mem_drop_succ hi hq)
      · rw [List.mem_singleton.mp hp]; exact hpq q hq
  · intro p hp q hq
    have hpq : ∀ q ∈ B.drop (j + 1), B[j].1.val < q.1.val := fun q hq => hB.lt_drop hj hq
    rcases hout with ⟨h0, rfl⟩ | ⟨e, he, h0, rfl⟩
    · exact h6 p hp q (mem_drop_succ hj hq)
    · rcases List.mem_append.mp hp with hp | hp
      · exact h6 p hp q (mem_drop_succ hj hq)
      · rw [List.mem_singleton.mp hp]
        show A[i].1.val < q.1.val
        rw [hk]; exact hpq q hq
  · rcases hout with ⟨h0, rfl⟩ | ⟨e, he, h0, rfl⟩
    · omega
    · simp only [List.length_append, List.length_singleton]; omega

theorem dim_signed_spec (e : I64) (negate : Bool) (h : e.val.natAbs ≤ 2 ^ 40) :
    primitives.signed e negate ⦃ r => ∃ x, r = some x ∧ x.val = sgn negate * e.val ⦄ := by
  unfold primitives.signed
  cases negate
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact ⟨e, rfl, by simp [sgn]⟩
  · simp only [↓reduceIte]
    have hne : ¬ e = core.num.I64.MIN := by
      intro hh
      have : e.val = -2 ^ 63 := by rw [hh]; simp [core.num.I64.MIN, I64.rMin]
      omega
    simp only [hne, ↓reduceIte]
    have hne2 : e.val ≠ IScalar.min .I64 := by scalar_tac
    step as ⟨x, hx⟩
    exact ⟨x, by simp, by simp [sgn, hx]⟩

theorem dim_sum_exponents_spec (a b : I64) (ha : a.val.natAbs ≤ 2 ^ 40)
    (hb : b.val.natAbs ≤ 2 ^ 40) :
    primitives.sum_exponents a b ⦃ r => ∃ x, r = some x ∧ x.val = a.val + b.val ⦄ := by
  unfold primitives.sum_exponents
  step as ⟨x1, hx1⟩
  step as ⟨x2, hx2⟩
  have e1 : x1.val = a.val := by rw [hx1]; simp
  have e2 : x2.val = b.val := by rw [hx2]; simp
  have hmin : I128.min ≤ x1.val + x2.val := by
    rw [e1, e2]; simp only [I128.min]; scalar_tac
  have hmax : x1.val + x2.val ≤ I128.max := by
    rw [e1, e2]; simp only [I128.max]; scalar_tac
  step as ⟨p, hp⟩
  step as ⟨m, hm⟩
  have em : m.val = -2 ^ 63 := by
    rw [hm]; simp [core.num.I64.MIN, I64.rMin]
  have h1 : m ≤ p := by scalar_tac
  simp only [ge_iff_le, h1, ↓reduceIte]
  step as ⟨M, hM⟩
  have eM : M.val = 2 ^ 63 - 1 := by
    rw [hM]; simp [core.num.I64.MAX, I64.rMax]
  have h2 : p ≤ M := by scalar_tac
  simp only [h2, ↓reduceIte]
  have h3 : -2 ^ 63 ≤ p.val := by scalar_tac
  have h4 : p.val ≤ 2 ^ 63 - 1 := by scalar_tac
  step as ⟨q, hq⟩
  refine ⟨q, by simp, ?_⟩
  have hq' : q.val = p.val := by
    rw [hq, IScalar.cast_val_eq]
    simp only [IScalarTy.numBits]
    have : min 64 128 = 64 := by norm_num
    rw [this]
    apply Int.bmod_eq_of_le <;> omega
  scalar_tac

/-- What the loop of `combined_into` leaves. -/
theorem dim_combined_loop_spec {a b : Slice (Usize × I64)} (ha : DimShape a.val)
    (hb : DimShape b.val) (hba : DimBound a.val) (hbb : DimBound b.val)
    (hlen : a.val.length + b.val.length < Usize.max) (s : Bool) :
    primitives.combined_into_loop a b s (alloc.vec.Vec.new (Usize × I64)) true 0#usize 0#usize ⦃ r =>
      r.2 = true ∧ DimShape r.1.val ∧ dimOf r.1.val = dimOf a.val + sgn s • dimOf b.val ∧
      r.1.val.length ≤ a.val.length + b.val.length ⦄ := by
  unfold primitives.combined_into_loop
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec (Usize × I64) × Bool × Usize × Usize) =>
      (a.val.length - p.2.2.1.val) + (b.val.length - p.2.2.2.val))
    (inv := fun p => p.2.1 = true ∧ MergeInv s a.val b.val p.1.val p.2.2.1.val p.2.2.2.val)
  · rintro ⟨out, fits, i, j⟩ ⟨hf, hI⟩
    unfold primitives.combined_into_loop.body
    simp only at hf hI ⊢
    subst hf
    simp only [↓reduceIte]
    have hla : (Slice.len a).val = a.val.length := by simp
    have hlb : (Slice.len b).val = b.val.length := by simp
    have hi := hI.1
    have hj := hI.2.1
    by_cases ha' : i < a.len <;> by_cases hb' : j < b.len
    · have hn1 : ¬ b.len ≤ j := not_le.mpr hb'
      have hn2 : ¬ a.len ≤ i := not_le.mpr ha'
      simp only [ha', hn1, hn2, ↓reduceIte]
      have hia : i.val < a.val.length := by scalar_tac
      have hjb : j.val < b.val.length := by scalar_tac
      have hcap : out.val.length < Usize.max := by have := hI.2.2.2.2.2.2; omega
      step as ⟨u, e, hx⟩
      step as ⟨v, f, hy⟩
      have hax : a.val[i.val] = (u, e) := hx.symm
      have hby : b.val[j.val] = (v, f) := hy.symm
      have hae : e.val.natAbs ≤ 2 ^ 40 := hba (u, e) (by rw [← hax]; exact List.getElem_mem hia)
      have hbf : f.val.natAbs ≤ 2 ^ 40 := hbb (v, f) (by rw [← hby]; exact List.getElem_mem hjb)
      by_cases h1 : u < v
      · simp only [h1, ↓reduceIte]
        step as ⟨out', ho'⟩
        step as ⟨i', hi'⟩
        have hst := MergeInv.stepA ha hb hI hia (Or.inr ⟨hjb, by
          rw [hax, hby]; simpa using h1⟩)
        rw [hax] at hst
        rw [← ho'] at hst
        refine ⟨?_, by scalar_tac⟩
        rw [hi']
        exact hst
      · simp only [h1, ↓reduceIte]
        by_cases h2 : v < u
        · simp only [h2, ↓reduceIte]
          step with dim_signed_spec f s hbf as ⟨o, x, hox, hxv⟩
          subst hox
          step as ⟨out', ho'⟩
          step as ⟨j', hj'⟩
          have hst := MergeInv.stepB ha hb hI hjb (Or.inr ⟨hia, by
            rw [hax, hby]; simpa using h2⟩) x v (by rw [hby]) (by rw [hby]; exact hxv)
          rw [← ho'] at hst
          refine ⟨?_, by scalar_tac⟩
          rw [hj']
          exact hst
        · simp only [h2, ↓reduceIte]
          have huv : u.val = v.val := by scalar_tac
          step with dim_signed_spec f s hbf as ⟨o, x, hox, hxv⟩
          subst hox
          have hxb : x.val.natAbs ≤ 2 ^ 40 := by
            unfold sgn at hxv; split_ifs at hxv <;> omega
          step with dim_sum_exponents_spec e x hae hxb as ⟨sm, y, hsy, hyv⟩
          subst hsy
          have hsum : (y.val : ℤ) = e.val + sgn s * f.val := by rw [hyv, hxv]
          by_cases hy0 : y.val = 0
          · have hy : y = 0#i64 := IScalar.eq_of_val_eq (by simpa using hy0)
            have hsum0 : (0 : ℤ) = e.val + sgn s * f.val := by rw [← hsum, hy0]
            subst hy
            dsimp only
            split
            swap
            · exfalso; rename_i hz; exact hz rfl
            step as ⟨i', hi'⟩
            step as ⟨j', hj'⟩
            have hst := MergeInv.stepC (out' := out.val) ha hb hI hia hjb (by rw [hax, hby]; exact huv)
              0 (by rw [hax, hby]; exact hsum0) (Or.inl ⟨rfl, rfl⟩)
            refine ⟨?_, by scalar_tac⟩
            rw [hi', hj']
            exact hst
          · dsimp only
            split
            · rename_i hh
              exfalso
              exact hy0 rfl
            · step as ⟨out', ho'⟩
              step as ⟨i', hi'⟩
              step as ⟨j', hj'⟩
              have hst := MergeInv.stepC (out' := out'.val) ha hb hI hia hjb
                (by rw [hax, hby]; exact huv) y.val (by rw [hax, hby]; exact hsum)
                (Or.inr ⟨y, rfl, hy0, by rw [ho', hax]⟩)
              refine ⟨?_, by scalar_tac⟩
              rw [hi', hj']
              exact hst
    · have hn1 : b.len ≤ j := not_lt.mp hb'
      simp only [ha', hn1, ↓reduceIte]
      have hia : i.val < a.val.length := by scalar_tac
      have hjb : b.val.length ≤ j.val := by scalar_tac
      have hcap : out.val.length < Usize.max := by have := hI.2.2.2.2.2.2; omega
      step as ⟨p, hp⟩
      step as ⟨out', ho⟩
      step as ⟨i', hi'⟩
      have hst := MergeInv.stepA ha hb hI hia (Or.inl hjb)
      rw [← hp, ← ho] at hst
      refine ⟨?_, by scalar_tac⟩
      rw [hi']
      exact hst
    · have hn1 : ¬ b.len ≤ j := not_le.mpr hb'
      have hn2 : a.len ≤ i := not_lt.mp ha'
      simp only [ha', hb', hn1, hn2, ↓reduceIte]
      have hjb : j.val < b.val.length := by scalar_tac
      have hia : a.val.length ≤ i.val := by scalar_tac
      have hcap : out.val.length < Usize.max := by have := hI.2.2.2.2.2.2; omega
      step as ⟨u, e, hx⟩
      have hjb' : (u, e) ∈ b.val := by rw [hx]; exact List.getElem_mem hjb
      have hbe : e.val.natAbs ≤ 2 ^ 40 := hbb _ hjb'
      step with dim_signed_spec e s hbe as ⟨o, x, hox, hxv⟩
      subst hox
      have hbj : b.val[j.val] = (u, e) := hx.symm
      step as ⟨out', ho'⟩
      step as ⟨j', hj'⟩
      have hst := MergeInv.stepB ha hb hI hjb (Or.inl hia) x u (by rw [hbj]) (by rw [hbj]; exact hxv)
      rw [← ho'] at hst
      refine ⟨?_, by scalar_tac⟩
      rw [hj']
      exact hst
    · have hii : i.val = a.val.length := by scalar_tac
      have hjj : j.val = b.val.length := by scalar_tac
      simp only [ha', hb', ↓reduceIte, spec_ok]
      obtain ⟨-, -, h3, h4, -, -, len⟩ := hI
      refine ⟨trivial, h3, ?_, by simpa [hii,hjj] using len⟩
      rw [h4, hii, hjj, List.take_length, List.take_length]
  · exact ⟨rfl, MergeInv.start _ _ _⟩

open Lemma.Link Lemma.Ir.Execution

abbrev DimensionRun (T : Type) := ∀ {M : Type},
  plan.premises.TableBuffer M (Usize × I64) → M → CopyTrace.Call T M

def DimensionResult {T : Type} (run : DimensionRun T) (out : T)
    (events : Nat → List Event) : Prop :=
  ∀ {M : Type} {trace : CopyTrace M} {slot : plan.premises.TableBuffer M (Usize × I64)}
    {state : M} {prior : List Event} {stride : Nat}, trace.Fresh slot stride → trace.live state prior →
    trace.Returns (prior ++ events stride) (run slot state) out

theorem DimensionResult.direct {T : Type} {run : DimensionRun T} {out events}
    (h : DimensionResult run out events) :
    run (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer (Usize × I64)) () =
      ok (.Ok out, ()) :=
  CopyTrace.direct_ok (h (prior := []) (CopyTrace.direct_fresh _ 1) trivial)

theorem dim_combined_checked {a b : Slice (Usize × I64)} (ha : DimShape a.val) (hb : DimShape b.val)
    (hba : DimBound a.val) (hbb : DimBound b.val)
    (hlen : a.val.length + b.val.length < Usize.max) (s : Bool) :
    ∃ out : alloc.vec.Vec (Usize × I64), DimShape out.val ∧
      dimOf out.val = dimOf a.val + sgn s • dimOf b.val ∧
      out.val.length ≤ a.val.length + b.val.length ∧
      DimensionResult (fun slot state => primitives.try_combined slot state a b s) (some out)
        (fun stride => mergeDimension stride a.val.length b.val.length) := by
  obtain ⟨⟨out,fits⟩,loopCall,hf,hs,eq,le⟩ := spec_imp_exists
    (dim_combined_loop_spec ha hb hba hbb hlen s)
  refine ⟨out,hs,eq,le,?_⟩
  have add := Usize.checked_add_bv_spec a.len b.len
  cases h : a.len.checked_add b.len with
  | none =>
    rw [h] at add
    change Usize.max < a.len.val + b.len.val at add
    simp at add
    omega
  | some n =>
    rw [h] at add
    have size : n.val = a.val.length + b.val.length := by simpa using add.2.1
    change fits = true at hf
    have filled : primitives.combined_into a b s (alloc.vec.Vec.new (Usize × I64)) = ok (some out) := by
      simp only [primitives.combined_into,loopCall,bind_ok,uncurry,hf,↓reduceIte]
    intro M trace slot state prior stride fresh live
    have alloc := fresh live n
    rw [size] at alloc
    apply alloc.map
    · intro t call
      simp [primitives.try_combined,h,lift,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,filled]
    · intro t reason stop
      simp [primitives.try_combined,h,lift,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

end Lemma.Proofs
