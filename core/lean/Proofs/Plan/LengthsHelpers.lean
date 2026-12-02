module
public import Specification.Link.Plan
public import Proofs.Plan.LengthsTotals
public import Proofs.Plan.PremisesBasic

/-! The loops of `plan::lengths` over the parts of the evidence: `even_totals`,
`even_lengths_within`, `members_within`, `arguments_within`, and the two small checks of a `given`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

/-- The sum of the totals of the parts at even positions. -/
def evenSum (ps : List Ann) : Nat := ((ps.zipIdx.filter fun p => p.2 % 2 = 0).map (·.1.total)).sum

theorem evenSum_take (ps : List Ann) (j : Nat) (x : Ann) (h : ps[j]? = some x) :
    evenSum (ps.take (j + 1)) = evenSum (ps.take j) + if j % 2 = 0 then x.total else 0 := by
  unfold evenSum
  have hj : j < ps.length := (List.getElem?_eq_some_iff.mp h).1
  have hz : (ps.take (j + 1)).zipIdx = (ps.take j).zipIdx ++ [(x, j)] := by
    rw [List.take_add_one, h]
    simp [List.zipIdx_append]
    omega
  rw [hz]
  simp only [List.filter_append, List.map_append, List.sum_append]
  by_cases hj : j % 2 = 0 <;> simp [hj]

/-- `even_totals`. -/
theorem lm_even_totals (ra : ir.annotations.Annotations) (hw : WfAnnotations ra) (a : plan.AnnRef)
    (xa : Ann) (hrep : AnnRefRep ra a xa) :
    plan.lengths.even_totals ra a ⦃ r => r.val = min (evenSum xa.parts) planCap ⦄ := by
  unfold plan.lengths.even_totals plan.lengths.even_totals_loop
    plan.lengths.even_totals_loop.body
  obtain ⟨cnt, hcnt, hcv⟩ := hrep.parts_len
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × Usize) => xa.parts.length - q.2.val)
    (inv := fun q => q.2.val ≤ xa.parts.length ∧
      q.1.val = min (evenSum (xa.parts.take q.2.val)) planCap)
  · rintro ⟨s, j⟩ ⟨hj, hs⟩
    simp only at hj hs ⊢
    rw [hcnt]
    simp only [bind_ok]
    by_cases hjl : j < cnt
    · simp only [hjl, ↓reduceIte]
      have hjl' : j.val < xa.parts.length := by scalar_tac
      obtain ⟨x, hx⟩ : ∃ x, xa.parts[j.val]? = some x := ⟨xa.parts[j.val], by simp [hjl']⟩
      step as ⟨m, hm⟩
      have hm' : m.val = j.val % 2 := by simpa using hm
      by_cases heven : m = 0#usize
      · simp only [heven, ↓reduceIte]
        obtain ⟨pr, hpr, hprep⟩ := AnnRefRep.part hw hrep j hjl'
        rw [hpr]
        simp only [bind_ok]
        obtain ⟨t, ht, htv⟩ := hprep.total
        rw [ht]
        simp only [bind_ok, lift]
        have hc : (UScalar.cast UScalarTy.U128 t).val ≤ planCap := by
          rw [cast_usize_u128]; exact usize_le_cap _
        step with sat_add_spec s _ hc as ⟨s1, hs1⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        have hev : j.val % 2 = 0 := by rw [← hm']; simp [heven]
        have hxx : xa.parts[j.val] = x := (List.getElem?_eq_some_iff.mp hx).2
        rw [hs1, hs, cast_usize_u128, htv, hxx, hj1, evenSum_take _ j.val x hx]
        simp [hev]
        omega
      · simp only [heven, ↓reduceIte]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        have hodd : ¬ j.val % 2 = 0 := by
          intro h; apply heven; apply UScalar.eq_of_val_eq; simp [hm', h]
        rw [hs, hj1, evenSum_take _ j.val x hx]
        simp [hodd]
    · simp only [hjl, ↓reduceIte, spec_ok]
      have : j.val = xa.parts.length := by scalar_tac
      rw [hs, this, List.take_length]
  · exact ⟨by simp, by simp [evenSum]⟩

/-- `even_lengths_within`. -/
theorem lm_even_lengths_within (ra : ir.annotations.Annotations) (hw : WfAnnotations ra)
    (a : plan.AnnRef) (xa : Ann) (hrep : AnnRefRep ra a xa) (length : Usize) :
    plan.lengths.even_lengths_within ra a length ⦃ r =>
      r = true ↔ ∀ i x, i % 2 = 0 → xa.parts[i]? = some x → x.length ≤ length.val ⦄ := by
  unfold plan.lengths.even_lengths_within plan.lengths.even_lengths_within_loop
    plan.lengths.even_lengths_within_loop.body
  obtain ⟨cnt, hcnt, hcv⟩ := hrep.parts_len
  apply loop.spec_decr_nat
    (measure := fun (i : Usize) => xa.parts.length - i.val)
    (inv := fun i => i.val ≤ xa.parts.length ∧
      ∀ k x, k < i.val → k % 2 = 0 → xa.parts[k]? = some x → x.length ≤ length.val)
  · intro j ⟨hj, hinv⟩
    rw [hcnt]
    simp only [bind_ok]
    by_cases hjl : j < cnt
    · simp only [hjl, ↓reduceIte]
      have hjl' : j.val < xa.parts.length := by scalar_tac
      obtain ⟨x, hx⟩ : ∃ x, xa.parts[j.val]? = some x := ⟨xa.parts[j.val], by simp [hjl']⟩
      step as ⟨m, hm⟩
      have hm' : m.val = j.val % 2 := by simpa using hm
      by_cases heven : m = 0#usize
      · simp only [heven, ↓reduceIte]
        have hev : j.val % 2 = 0 := by rw [← hm']; simp [heven]
        obtain ⟨pr, hpr, hprep⟩ := AnnRefRep.part hw hrep j hjl'
        rw [hpr]
        simp only [bind_ok]
        obtain ⟨t, ht, htv⟩ := hprep.length
        rw [ht]
        simp only [bind_ok]
        have hxx : xa.parts[j.val] = x := (List.getElem?_eq_some_iff.mp hx).2
        by_cases hgt : t > length
        · simp only [hgt, ↓reduceIte, spec_ok]
          have hgt' : x.length > length.val := by rw [← hxx, ← htv]; scalar_tac
          constructor
          · intro h; exact absurd h (by simp)
          · intro h
            have := h j.val x hev hx
            omega
        · simp only [hgt, ↓reduceIte]
          have hle : x.length ≤ length.val := by rw [← hxx, ← htv]; scalar_tac
          step as ⟨j1, hj1⟩
          refine ⟨by omega, ?_, by omega⟩
          intro k y hk hk2 hy
          rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : k < j.val + 1) with h | h
          · exact hinv k y h hk2 hy
          · subst h; rw [hx] at hy; cases hy; exact hle
      · simp only [heven, ↓reduceIte]
        have hodd : ¬ j.val % 2 = 0 := by
          intro h; apply heven; apply UScalar.eq_of_val_eq; simp [hm', h]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro k y hk hk2 hy
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : k < j.val + 1) with h | h
        · exact hinv k y h hk2 hy
        · subst h; exact absurd hk2 hodd
    · simp only [hjl, ↓reduceIte, spec_ok]
      have : j.val = xa.parts.length := by scalar_tac
      refine ⟨fun _ i x hi hx => hinv i x ?_ hi hx, fun _ => trivial⟩
      have := (List.getElem?_eq_some_iff.mp hx).1
      omega
  · exact ⟨by simp, by simp⟩

/-- A member that the definition has, for the evidence lookup. -/
def HasMember (P : Program) (x ln : Nat) : Prop :=
  ∃ D m, P.definitions[x]? = some D ∧ m ∈ D.members ∧ m.label = ln

/-- `members_within`: the members `l` of the definitions `xs` have a length at most `length`. -/
theorem lm_members_within (ra : ir.annotations.Annotations) (P : Program) (A : Annotations)
    (hann : AnnRep ra P A) (s : Slice Usize) (xs : List Nat)
    (hs : List.Forall₂ NatRep s.val xs) (l : Usize) (ln : Nat) (hl : NatRep l ln)
    (hmem : ∀ x ∈ xs, HasMember P x ln) (length : Usize) :
    plan.lengths.members_within ra s l length ⦃ r =>
      r = true ↔ ∀ x ∈ xs, (A.member x ln).length ≤ length.val ⦄ := by
  unfold plan.lengths.members_within plan.lengths.members_within_loop
    plan.lengths.members_within_loop.body
  have hlen : s.val.length = xs.length := hs.length_eq
  apply loop.spec_decr_nat
    (measure := fun (i : Usize) => xs.length - i.val)
    (inv := fun i => i.val ≤ xs.length ∧ ∀ x ∈ xs.take i.val, (A.member x ln).length ≤ length.val)
  · intro j ⟨hj, hinv⟩
    by_cases hjl : j < Slice.len s
    · simp only [hjl, ↓reduceIte]
      have hjl' : j.val < xs.length := by have := (slice_len_lt s j).mp hjl; omega
      obtain ⟨x, hx⟩ : ∃ x, xs[j.val]? = some x := ⟨xs[j.val], by simp [hjl']⟩
      obtain ⟨u, hu, hurep⟩ := forall₂_getElem?' hs hx
      rw [slice_at j hu]
      simp only [bind_ok]
      obtain ⟨D, m, hD, hm, hml⟩ := hmem x (List.mem_of_getElem? hx)
      have hnl : NatRep l m.label := by rw [hml]; exact hl
      step with PremMemberAnn_rep hann u l x D m hurep hD hm hnl as ⟨ar, har⟩
      have hml' : m.label = ln := hml
      rw [hml'] at har
      obtain ⟨t, ht, htv⟩ := har.length
      rw [ht]
      simp only [bind_ok]
      by_cases hgt : t > length
      · simp only [hgt, ↓reduceIte, spec_ok]
        have hgt' : (A.member x ln).length > length.val := by rw [← htv]; scalar_tac
        constructor
        · intro h; exact absurd h (by simp)
        · intro h
          have := h x (List.mem_of_getElem? hx)
          omega
      · simp only [hgt, ↓reduceIte]
        have hle : (A.member x ln).length ≤ length.val := by rw [← htv]; scalar_tac
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro y hy
        rw [hj1, List.take_add_one, hx] at hy
        simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hy
        rcases hy with h | rfl
        · exact hinv y h
        · exact hle
    · simp only [hjl, ↓reduceIte, spec_ok]
      have : j.val = xs.length := by
        have : ¬ j.val < s.val.length := fun h => hjl ((slice_len_lt s j).mpr h)
        omega
      rw [this, List.take_length] at hinv
      exact ⟨fun _ => hinv, fun _ => trivial⟩
  · exact ⟨by simp, by simp⟩

/-- `arguments_within`: the parts of the evidence of an application are no longer than the members
they bind. -/
theorem lm_arguments_within (ra : ir.annotations.Annotations) (hw : WfAnnotations ra)
    (P : Program) (A : Annotations) (hann : AnnRep ra P A) (a : plan.AnnRef) (xa : Ann)
    (hrep : AnnRefRep ra a xa) (f : Usize) (fl : Nat) (hf : NatRep f fl)
    (args : Slice ir.program.Argument) (als : List (Nat × Expr))
    (hl : List.Forall₂ (fun (r : ir.program.Argument) (q : Nat × Expr) => NatRep r.label q.1)
      args.val als)
    (hmem : ∀ q ∈ als, HasMember P fl q.1) :
    plan.lengths.arguments_within ra a f args ⦃ r =>
      r = true ↔ ∀ p ∈ als.zip xa.parts, p.2.length ≤ (A.member fl p.1.1).length ⦄ := by
  unfold plan.lengths.arguments_within plan.lengths.arguments_within_loop
    plan.lengths.arguments_within_loop.body
  obtain ⟨cnt, hcnt, hcv⟩ := hrep.parts_len
  rw [hcnt]
  simp only [bind_ok]
  have hlen : args.val.length = als.length := hl.length_eq
  apply loop.spec_decr_nat
    (measure := fun (i : Usize) => (als.zip xa.parts).length - i.val)
    (inv := fun i => i.val ≤ (als.zip xa.parts).length ∧
      ∀ p ∈ (als.zip xa.parts).take i.val, p.2.length ≤ (A.member fl p.1.1).length)
  · intro j ⟨hj, hinv⟩
    by_cases hjl : j.val < (als.zip xa.parts).length
    · have h1 : j < Slice.len args := (slice_len_lt args j).mpr (by simp at hjl; omega)
      have h2 : j < cnt := by simp at hjl; scalar_tac
      simp only [h1, h2, ↓reduceIte]
      obtain ⟨q, p, hq, hp, hz⟩ := zip_get_ex als xa.parts j.val hjl
      have hjp : j.val < xa.parts.length := (List.getElem?_eq_some_iff.mp hp).1
      obtain ⟨pr, hpr, hprep⟩ := AnnRefRep.part hw hrep j hjp
      rw [hpr]
      simp only [bind_ok]
      obtain ⟨t, ht, htv⟩ := hprep.length
      rw [ht]
      simp only [bind_ok]
      obtain ⟨ar, har, hr⟩ := forall₂_getElem?' hl hq
      rw [slice_at j har]
      simp only [bind_ok]
      obtain ⟨D, m, hD, hm, hml⟩ := hmem q (List.mem_of_getElem? hq)
      have hnl : NatRep ar.label m.label := by rw [hml]; exact hr
      step with PremMemberAnn_rep hann f ar.label fl D m hf hD hm hnl as ⟨mar, hmar⟩
      have hml' : m.label = q.1 := hml
      rw [hml'] at hmar
      obtain ⟨t2, ht2, ht2v⟩ := hmar.length
      rw [ht2]
      simp only [bind_ok]
      have hpp : xa.parts[j.val] = p := (List.getElem?_eq_some_iff.mp hp).2
      by_cases hgt : t > t2
      · simp only [hgt, ↓reduceIte, spec_ok]
        have hgt' : p.length > (A.member fl q.1).length := by
          rw [← ht2v, ← hpp, ← htv]; scalar_tac
        constructor
        · intro h; exact absurd h (by simp)
        · intro h
          have := h (q, p) (List.mem_of_getElem? hz)
          simp only at this
          omega
      · simp only [hgt, ↓reduceIte]
        have hle : p.length ≤ (A.member fl q.1).length := by
          rw [← ht2v, ← hpp, ← htv]; scalar_tac
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro y hy
        rw [hj1, List.take_add_one, hz] at hy
        simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hy
        rcases hy with h | rfl
        · exact hinv y h
        · exact hle
    · have : j.val = (als.zip xa.parts).length := by omega
      by_cases h1 : j < Slice.len args
      · have h2 : ¬ j < cnt := by
          intro h2
          apply hjl
          have := (slice_len_lt args j).mp h1
          simp; scalar_tac
        simp only [h1, h2, ↓reduceIte, spec_ok]
        rw [this, List.take_length] at hinv
        exact ⟨fun _ => hinv, fun _ => trivial⟩
      · simp only [h1, ↓reduceIte, spec_ok]
        rw [this, List.take_length] at hinv
        exact ⟨fun _ => hinv, fun _ => trivial⟩
  · exact ⟨by simp, by simp⟩

/-- `fallback_within`. -/
theorem lm_fallback_within (ra : ir.annotations.Annotations) (hw : WfAnnotations ra)
    (a : plan.AnnRef) (xa : Ann) (hrep : AnnRefRep ra a xa) (fb : Option Expr) (none1 : Bool)
    (hn : none1 = fb.isNone) (count : Usize) (hcount : count.val = xa.parts.length)
    (length : Usize) :
    plan.lengths.fallback_within ra a none1 count length ⦃ r =>
      r = true ↔ ∀ x ∈ fb.toList.zip xa.parts, x.2.length ≤ length.val ⦄ := by
  unfold plan.lengths.fallback_within
  cases fb with
  | none => simp [hn]
  | some e =>
    have hn' : none1 = false := by simp [hn]
    simp only [hn', Bool.false_eq_true, ↓reduceIte]
    by_cases hc0 : count = 0#usize
    · simp only [hc0, ↓reduceIte, spec_ok]
      have : xa.parts = [] := by
        have : xa.parts.length = 0 := by rw [← hcount, hc0]; rfl
        exact List.length_eq_zero_iff.mp this
      simp [this]
    · simp only [hc0, ↓reduceIte]
      have hpos : 0 < xa.parts.length := by
        have : count.val ≠ 0 := fun h => hc0 (UScalar.eq_of_val_eq (by simpa using h))
        omega
      obtain ⟨pr, hpr, hprep⟩ := AnnRefRep.part hw hrep 0#usize (by simpa using hpos)
      rw [hpr]
      simp only [bind_ok]
      obtain ⟨t, ht, htv⟩ := hprep.length
      rw [ht]
      simp only [bind_ok]
      obtain ⟨p0, ps, hps⟩ : ∃ p0 ps, xa.parts = p0 :: ps := by
        cases hh : xa.parts with
        | nil => rw [hh] at hpos; simp at hpos
        | cons p0 ps => exact ⟨p0, ps, rfl⟩
      rw [spec_ok]
      simp only [hps, Option.toList_some, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton,
        forall_eq]
      have h0 : xa.parts[(0#usize).val] = p0 := by simp [hps]
      have ht0 : t.val = p0.length := by rw [htv, h0]
      simp only [decide_eq_true_eq]
      constructor <;> intro h <;> scalar_tac

/-- `supplied_within`. -/
theorem lm_supplied_within (t : ir.syntax.Ty) (T : Ty) (hT : TyRep t T) (rows : Usize) (N : Nat)
    (hrows : rows.val = N) (length : Usize) :
    plan.lengths.supplied_within t rows length ⦃ r =>
      r = true ↔ (T.Suppliable → N ≤ length.val) ⦄ := by
  unfold plan.lengths.supplied_within
  step with lm_suppliable t T hT as ⟨b, hb⟩
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte, spec_ok]
    have := hb.mp hbt
    constructor
    · intro h _; scalar_tac
    · intro h; have := h this; scalar_tac
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
    have : ¬ T.Suppliable := fun h => hbt (hb.mpr h)
    simp [this]

end Lemma.Link
