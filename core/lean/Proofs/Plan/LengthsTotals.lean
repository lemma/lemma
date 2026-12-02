module
public import Specification.Link.Plan
public import Proofs.Plan.LengthsBase

/-! `Lengths::bound_totals`, `arg_total` and `given_total`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

theorem ArgsRep.labels {nodes : List ir.program.Node} {args : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes args ars) :
    List.Forall₂ (fun (r : ir.program.Argument) (q : Nat × Expr) => NatRep r.label q.1) args ars := by
  induction args generalizing ars with
  | nil => cases h; exact .nil
  | cons a xs ih => cases h with | cons hl he hr => exact .cons hl (ih hr)

/-- `Lengths::bound_totals` of the application `i` of the lengths. -/
theorem lm_lengths_bound_totals (lens : plan.lengths.Lengths) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (hw : WfAnnotations ra) (hp : lens.program = rp)
    (ha : lens.annotations = ra) (i : Usize) (app : plan.occurrences.Application)
    (x : Nat × Nat × List (Nat × Expr) × Bool × Ann) (hi : lens.apps.val[i.val]? = some app)
    (hrep : ApplicationRep rp ra app x) (l : Usize) (ln : Nat) (hln : NatRep l ln) :
    plan.lengths.Lengths.bound_totals lens i l ⦃ r =>
      r.val = min (boundSum x.2.2.1 x.2.2.2.2.parts ln) planCap ⦄ := by
  unfold plan.lengths.Lengths.bound_totals
  rw [slice_at i hi]
  simp only [alloc.vec.Vec.index_slice_index, bind_ok]
  obtain ⟨-, -, ⟨n, hn⟩, -, hann⟩ := hrep
  subst hp ha
  cases hn with
  | @apply _ _ _ args _ _ ars h' hd hn' hargs =>
    rw [vec_idx _ h']
    simp only [bind_ok]
    exact lm_bound_totals lens.annotations hw _ _ hann (alloc.vec.Vec.deref _) _
      (by simpa using hargs.labels) l ln hln

/-- What the applications of `d` bind to the label `l`, from the applications `xs`. -/
def argSum (xs : List (Nat × Nat × List (Nat × Expr) × Bool × Ann)) (dn ln : Nat) : Nat :=
  ((xs.filter fun a => a.2.1 = dn).map fun a => boundSum a.2.2.1 a.2.2.2.2.parts ln).sum

theorem argSum_take (xs : List (Nat × Nat × List (Nat × Expr) × Bool × Ann)) (dn ln j : Nat)
    (x : Nat × Nat × List (Nat × Expr) × Bool × Ann) (h : xs[j]? = some x) :
    argSum (xs.take (j + 1)) dn ln =
      argSum (xs.take j) dn ln + if x.2.1 = dn then boundSum x.2.2.1 x.2.2.2.2.parts ln else 0 := by
  unfold argSum
  rw [List.take_add_one, h]
  simp only [Option.toList_some, List.filter_append, List.map_append, List.sum_append]
  by_cases hx : x.2.1 = dn <;> simp [hx]

theorem argTotal_eq (P : Program) (A : Annotations) (dn ln : Nat) :
    P.argTotal A dn ln = argSum (P.applications A) dn ln := rfl

/-- `Lengths::arg_total` is `Program.argTotal`. -/
theorem lm_arg_total (lens : plan.lengths.Lengths) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (P : Program) (A : Annotations) (N : Nat)
    (hw : WfAnnotations ra) (hl : LengthsRep lens rp ra P A N) (d : Usize) (dn : Nat)
    (hd : NatRep d dn) (l : Usize) (ln : Nat) (hln : NatRep l ln) :
    plan.lengths.Lengths.arg_total lens d l ⦃ r =>
      r.val = min (P.argTotal A dn ln) planCap ⦄ := by
  obtain ⟨hp, ha, hxs, -⟩ := hl
  unfold plan.lengths.Lengths.arg_total plan.lengths.Lengths.arg_total_loop
    plan.lengths.Lengths.arg_total_loop.body
  rw [argTotal_eq]
  have hlen : lens.apps.val.length = (P.applications A).length := hxs.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × Usize) => (P.applications A).length - q.2.val)
    (inv := fun q => q.2.val ≤ (P.applications A).length ∧
      q.1.val = min (argSum ((P.applications A).take q.2.val) dn ln) planCap)
  · rintro ⟨s, j⟩ ⟨hj, hs⟩
    simp only at hj hs ⊢
    by_cases hjl : j.val < (P.applications A).length
    · have h1 : j < Slice.len lens.apps := (slice_len_lt lens.apps j).mpr (by omega)
      simp only [h1, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, (P.applications A)[j.val]? = some x :=
        ⟨(P.applications A)[j.val], by simp [hjl]⟩
      obtain ⟨app, hap, hrep⟩ := forall₂_getElem?' hxs hx
      rw [slice_at j hap]
      simp only [bind_ok]
      by_cases happ : app.applied = d
      · simp only [happ, ↓reduceIte]
        have hx1 : x.2.1 = dn := by
          have h1 : app.applied.val = x.2.1 := hrep.2.1.1
          have h2 : d.val = dn := hd.1
          rw [← h1, ← h2, happ]
        have hbt := lm_lengths_bound_totals ⟨lens.program, lens.annotations, lens.apps, lens.rows⟩
          rp ra hw hp ha j app x hap hrep l ln hln
        step with hbt as ⟨i3, hi3⟩
        have hle : i3.val ≤ planCap := by rw [hi3]; omega
        step with sat_add_spec s i3 hle as ⟨s1, hs1⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hs1, hs, hi3, hj1, argSum_take _ dn ln j.val x hx]
        simp [hx1]
        omega
      · simp only [happ, ↓reduceIte]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        have hx1 : ¬ x.2.1 = dn := by
          intro h
          apply happ
          apply UScalar.eq_of_val_eq
          rw [hrep.2.1.1, hd.1]; exact h
        rw [hs, hj1, argSum_take _ dn ln j.val x hx]
        simp [hx1]
    · have h1 : ¬ j < Slice.len lens.apps := fun h => hjl (by have := (slice_len_lt lens.apps j).mp h; omega)
      simp only [h1, ↓reduceIte, spec_ok]
      have : j.val = (P.applications A).length := by omega
      rw [hs, this, List.take_length]
  · exact ⟨by simp, by simp [argSum]⟩

/-- The total of the fallback of a `given`: the first part of its evidence, if it has one. -/
def fbSum (hasFb : Bool) (ps : List Ann) : Nat :=
  if hasFb then ((ps.take 1).map (·.total)).sum else 0

theorem fb_zip_sum (fb : Option Expr) (ps : List Ann) :
    ((fb.toList.zip ps).map (·.2.total)).sum = fbSum fb.isSome ps := by
  cases fb with
  | none => simp [fbSum]
  | some e => cases ps <;> simp [fbSum]

/-- `Lengths::given_total`. -/
theorem lm_given_total (lens : plan.lengths.Lengths) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (P : Program) (A : Annotations) (N : Nat)
    (hw : WfAnnotations ra) (hl : LengthsRep lens rp ra P A N) (d : Usize) (dn : Nat)
    (hd : NatRep d dn) (l : Usize) (ln : Nat) (hln : NatRep l ln) (hasFb : Bool)
    (t : ir.syntax.Ty) (T : Ty) (hT : TyRep t T) (a : plan.AnnRef) (xa : Ann)
    (hrep : AnnRefRep ra a xa) :
    plan.lengths.Lengths.given_total lens d l hasFb t a ⦃ r =>
      r.val = min (P.argTotal A dn ln + fbSum hasFb xa.parts +
        (if T.Suppliable then N else 0)) planCap ⦄ := by
  have hrows : lens.rows.val = N := hl.2.2.2.1
  have ha : lens.annotations = ra := hl.2.1
  unfold plan.lengths.Lengths.given_total
  step with lm_arg_total lens rp ra P A N hw hl d dn hd l ln hln as ⟨s0, hs0⟩
  -- the fallback
  obtain ⟨s1, hs1, hs1v⟩ : ∃ s1 : U128, (if hasFb = true then (do
        let i ← plan.ann_parts_len lens.annotations a
        if i >= 1#usize then
          do
          let fallback ← plan.ann_part lens.annotations a 0#usize
          let i1 ← plan.ann_total lens.annotations fallback
          let i2 ← lift (UScalar.cast UScalarTy.U128 i1)
          plan.bound.sat_add s0 i2
        else ok s0) else ok s0 : Result U128) = ok s1 ∧
      s1.val = min (P.argTotal A dn ln + fbSum hasFb xa.parts) planCap := by
    by_cases hfb : hasFb = true
    · simp only [hfb, ↓reduceIte]
      obtain ⟨cnt, hcnt, hcv⟩ := hrep.parts_len
      rw [ha]
      rw [hcnt]
      simp only [bind_ok]
      by_cases hc1 : cnt ≥ 1#usize
      · simp only [hc1, ↓reduceIte]
        have hc1' : 0 < xa.parts.length := by scalar_tac
        obtain ⟨f, hf, hfrep⟩ := AnnRefRep.part hw hrep 0#usize (by simpa using hc1')
        rw [hf]
        simp only [bind_ok]
        obtain ⟨t1, ht1, ht1v⟩ := hfrep.total
        rw [ht1]
        simp only [bind_ok, lift]
        have hc : (UScalar.cast UScalarTy.U128 t1).val ≤ planCap := by
          rw [cast_usize_u128]; exact usize_le_cap _
        obtain ⟨r, hr, hrv⟩ := Lemma.Proofs.spec_imp_exists (sat_add_spec s0 _ hc)
        refine ⟨r, hr, ?_⟩
        rw [hrv, hs0, cast_usize_u128, ht1v]
        obtain ⟨p0, ps, hps⟩ : ∃ p0 ps, xa.parts = p0 :: ps := by
          cases hh : xa.parts with
          | nil => rw [hh] at hc1'; simp at hc1'
          | cons p0 ps => exact ⟨p0, ps, rfl⟩
        simp only [fbSum, ↓reduceIte, hps, List.take_succ_cons, List.take_zero, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        simp
        omega
      · simp only [hc1, ↓reduceIte]
        refine ⟨s0, rfl, ?_⟩
        have : xa.parts = [] := by
          have : xa.parts.length = 0 := by scalar_tac
          exact List.length_eq_zero_iff.mp this
        simp [fbSum, hs0, this]
    · simp only [hfb]
      refine ⟨s0, rfl, ?_⟩
      simp [fbSum, hs0]
  rw [hs1]
  simp only [bind_ok]
  step with lm_suppliable t T hT as ⟨b, hb⟩
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte]
    have hsup : T.Suppliable := hb.mp hbt
    simp only [lift, bind_ok]
    have hc : (UScalar.cast UScalarTy.U128 lens.rows).val ≤ planCap := by
      rw [cast_usize_u128]; exact usize_le_cap _
    step with sat_add_spec s1 _ hc as ⟨s2, hs2⟩
    rw [hs2, hs1v, cast_usize_u128, hrows]
    simp [hsup]
    omega
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
    have : ¬ T.Suppliable := fun h => hbt (hb.mpr h)
    rw [hs1v]
    simp [this]

end Lemma.Link
