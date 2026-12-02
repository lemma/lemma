module
public import Specification.Link.Plan
public import Proofs.Plan.LengthsHelpers
public import Proofs.Plan.OccRep

/-! `Lengths::total_local` and `Lengths::long_self`: the checks of one expression, against
`Expr.TotalLocal` and `Expr.LongSelf`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

theorem lm_within (sum : U128) (total : Usize) :
    plan.lengths.within sum total ⦃ r => r = true ↔ sum.val ≤ total.val ⦄ := by
  unfold plan.lengths.within
  simp only [lift, bind_ok, spec_ok, decide_eq_true_eq]
  have := cast_usize_u128 total
  constructor <;> intro h <;> scalar_tac

/-- A member that the definition has is a member that the evidence is looked up for. -/
theorem hasMember_of_memberTy (P : Program) (d l : Nat) (h : (P.memberTy d l).isSome = true) :
    HasMember P d l := by
  unfold Program.memberTy at h
  cases hD : P.definitions[d]? with
  | none => simp [hD] at h
  | some D =>
    cases hm : D.member l with
    | none => simp [hD, hm] at h
    | some m =>
      refine ⟨D, m, hD, ?_, ?_⟩
      · exact List.mem_of_find?_eq_some hm
      · have := List.find?_some hm
        simpa using this

theorem parts_two_of_len {ps : List Ann} (h : ps.length = 2) : ∃ x y, ps = [x, y] := by
  match ps, h with
  | [x, y], _ => exact ⟨x, y, rfl⟩

theorem parts_one_of_len {ps : List Ann} (h : ps.length = 1) : ∃ x, ps = [x] := by
  match ps, h with
  | [x], _ => exact ⟨x, rfl⟩

/-- The part `0` has a total at most the total of the evidence, when there are two parts. -/
theorem lm_two_first (ra : ir.annotations.Annotations) (hw : WfAnnotations ra) (a : plan.AnnRef)
    (xa : Ann) (hrep : AnnRefRep ra a xa) (count : Usize) (hcv : count.val = xa.parts.length)
    (total : Usize) (htv : total.val = xa.total) :
    (if count != 2#usize then ok true else do
      let ar ← plan.ann_part ra a 0#usize
      let i3 ← plan.ann_total ra ar
      ok (decide (i3 ≤ total)) : Result Bool) ⦃ r =>
      r = true ↔ ∀ x y, xa.parts = [x, y] → x.total ≤ xa.total ⦄ := by
  by_cases hc : count = 2#usize
  · have hne : ¬ (count != 2#usize) = true := by simp [hc]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hlen : xa.parts.length = 2 := by rw [← hcv, hc]; rfl
    obtain ⟨p0, p1, hps⟩ := parts_two_of_len hlen
    have h0 : 0 < xa.parts.length := by omega
    obtain ⟨pr, hpr, hprep⟩ := AnnRefRep.part hw hrep 0#usize (by simpa using h0)
    rw [hpr]
    simp only [bind_ok]
    obtain ⟨t, ht, htv'⟩ := hprep.total
    rw [ht]
    simp only [bind_ok, spec_ok]
    have hx : xa.parts[(0#usize).val] = p0 := by simp [hps]
    rw [hx] at htv'
    simp only [decide_eq_true_eq]
    constructor
    · intro h x y hxy
      rw [hps] at hxy
      simp only [List.cons.injEq, and_true] at hxy
      obtain ⟨rfl, -⟩ := hxy
      scalar_tac
    · intro h; have := h p0 p1 hps; scalar_tac
  · have hne : (count != 2#usize) = true := by simpa using hc
    simp only [hne, ↓reduceIte, spec_ok]
    refine ⟨fun _ x y hxy => ?_, fun _ => trivial⟩
    have : xa.parts.length = 2 := by rw [hxy]; rfl
    exact absurd (UScalar.eq_of_val_eq (by rw [hcv, this]; rfl)) hc

/-- The part `0` has a total at most the total of the evidence, when there is one part. -/
theorem lm_one_first (ra : ir.annotations.Annotations) (hw : WfAnnotations ra) (a : plan.AnnRef)
    (xa : Ann) (hrep : AnnRefRep ra a xa) (count : Usize) (hcv : count.val = xa.parts.length)
    (total : Usize) (htv : total.val = xa.total) :
    (if count != 1#usize then ok true else do
      let ar ← plan.ann_part ra a 0#usize
      let i3 ← plan.ann_total ra ar
      ok (decide (i3 ≤ total)) : Result Bool) ⦃ r =>
      r = true ↔ ∀ x, xa.parts = [x] → x.total ≤ xa.total ⦄ := by
  by_cases hc : count = 1#usize
  · have hne : ¬ (count != 1#usize) = true := by simp [hc]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hlen : xa.parts.length = 1 := by rw [← hcv, hc]; rfl
    obtain ⟨p0, hps⟩ := parts_one_of_len hlen
    have h0 : 0 < xa.parts.length := by omega
    obtain ⟨pr, hpr, hprep⟩ := AnnRefRep.part hw hrep 0#usize (by simpa using h0)
    rw [hpr]
    simp only [bind_ok]
    obtain ⟨t, ht, htv'⟩ := hprep.total
    rw [ht]
    simp only [bind_ok, spec_ok]
    have hx : xa.parts[(0#usize).val] = p0 := by simp [hps]
    rw [hx] at htv'
    simp only [decide_eq_true_eq]
    constructor
    · intro h x hx'
      rw [hps] at hx'
      simp only [List.cons.injEq, and_true] at hx'
      subst hx'
      scalar_tac
    · intro h; have := h p0 hps; scalar_tac
  · have hne : (count != 1#usize) = true := by simpa using hc
    simp only [hne, ↓reduceIte, spec_ok]
    refine ⟨fun _ x hx => ?_, fun _ => trivial⟩
    have : xa.parts.length = 1 := by rw [hx]; rfl
    exact absurd (UScalar.eq_of_val_eq (by rw [hcv, this]; rfl)) hc

/-- The sum of the totals of the two parts is at most the total of the evidence. -/
theorem lm_two_sum (ra : ir.annotations.Annotations) (hw : WfAnnotations ra) (a : plan.AnnRef)
    (xa : Ann) (hrep : AnnRefRep ra a xa) (count : Usize) (hcv : count.val = xa.parts.length)
    (total : Usize) (htv : total.val = xa.total) :
    (if count != 2#usize then ok true else do
      let ar ← plan.ann_part ra a 0#usize
      let i3 ← plan.ann_total ra ar
      let ar1 ← plan.ann_part ra a 1#usize
      let i5 ← plan.ann_total ra ar1
      let i7 ← plan.bound.sat_add (UScalar.cast UScalarTy.U128 i3) (UScalar.cast UScalarTy.U128 i5)
      plan.lengths.within i7 total : Result Bool) ⦃ r =>
      r = true ↔ ∀ x y, xa.parts = [x, y] → x.total + y.total ≤ xa.total ⦄ := by
  by_cases hc : count = 2#usize
  · have hne : ¬ (count != 2#usize) = true := by simp [hc]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hlen : xa.parts.length = 2 := by rw [← hcv, hc]; rfl
    obtain ⟨p0, p1, hps⟩ := parts_two_of_len hlen
    have h0 : 0 < xa.parts.length := by omega
    have h1 : 1 < xa.parts.length := by omega
    obtain ⟨pr, hpr, hprep⟩ := AnnRefRep.part hw hrep 0#usize (by simpa using h0)
    obtain ⟨pr1, hpr1, hprep1⟩ := AnnRefRep.part hw hrep 1#usize (by simpa using h1)
    rw [hpr]
    simp only [bind_ok]
    obtain ⟨t, ht, htv0⟩ := hprep.total
    obtain ⟨t1, ht1, htv1⟩ := hprep1.total
    rw [ht]
    simp only [bind_ok]
    rw [hpr1]
    simp only [bind_ok]
    rw [ht1]
    simp only [bind_ok]
    have hx0 : xa.parts[(0#usize).val] = p0 := by simp [hps]
    have hx1 : xa.parts[(1#usize).val] = p1 := by simp [hps]
    rw [hx0] at htv0
    rw [hx1] at htv1
    have hc1 : (UScalar.cast UScalarTy.U128 t1).val ≤ planCap := by
      rw [cast_usize_u128]; exact usize_le_cap _
    step with sat_add_spec (UScalar.cast UScalarTy.U128 t) (UScalar.cast UScalarTy.U128 t1) hc1
      as ⟨s, hs⟩
    step with lm_within s total as ⟨b, hb⟩
    have hcap := usize_lt_cap total
    have hsv : s.val = min (t.val + t1.val) planCap := by
      rw [hs, cast_usize_u128, cast_usize_u128]
    constructor
    · intro h x y hxy
      rw [hps] at hxy
      simp only [List.cons.injEq, and_true] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      have := hb.mp h
      omega
    · intro h
      have := h p0 p1 hps
      apply hb.mpr
      omega
  · have hne : (count != 2#usize) = true := by simpa using hc
    simp only [hne, ↓reduceIte, spec_ok]
    refine ⟨fun _ x y hxy => ?_, fun _ => trivial⟩
    have : xa.parts.length = 2 := by rw [hxy]; rfl
    exact absurd (UScalar.eq_of_val_eq (by rw [hcv, this]; rfl)) hc

/-- `total_local` of a `given`. -/
theorem lm_total_given (lens : plan.lengths.Lengths) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (P : Program) (A : Annotations) (N : Nat)
    (hw : WfAnnotations ra) (hP : ProgramRep rp P)
    (hl : LengthsRep lens rp ra P A N) (d : Usize) (dl : Nat) (hd : NatRep d dl)
    (u : Usize) (ul : Nat) (hu : NatRep u ul) (fbN : Option Usize) (fb : Option Expr)
    (hfb : fbN.isSome = fb.isSome) (a : plan.AnnRef) (xa : Ann) (hrep : AnnRefRep ra a xa)
    (total : Usize) (htv : total.val = xa.total) :
    (do
      let o ← plan.measures.member_ty lens.program d u
      match o with
      | none => ok false
      | some t =>
        let b1 ← plan.lengths.is_seq t
        if b1 then
          do
          let b2 := core.option.Option.is_some fbN
          let i3 ← plan.lengths.Lengths.given_total lens d u b2 t a
          plan.lengths.within i3 total
        else ok false : Result Bool) ⦃ r =>
      r = true ↔ ∃ T, P.memberTy dl ul = some T ∧ T.IsSeq ∧
        P.argTotal A dl ul + ((fb.toList.zip xa.parts).map (·.2.total)).sum +
          (if T.Suppliable then N else 0) ≤ xa.total ⦄ := by
  have hp : lens.program = rp := hl.1
  rw [hp]
  step with lm_member_ty rp P hP d u dl ul hd hu as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    simp [ho]
  | some t =>
    obtain ⟨T, hT, hmT⟩ := ho
    step with lm_is_seq t T hT as ⟨b1, hb1⟩
    by_cases hb1t : b1 = true
    · simp only [hb1t, ↓reduceIte]
      rw [hfb]
      step with lm_given_total lens rp ra P A N hw hl d dl hd u ul hu fb.isSome t T hT a xa hrep
        as ⟨i3, hi3⟩
      step with lm_within i3 total as ⟨bb, hbb⟩
      have hcap := usize_lt_cap total
      have hseq := hb1.mp hb1t
      rw [fb_zip_sum]
      constructor
      · intro h
        refine ⟨T, hmT, hseq, ?_⟩
        have := hbb.mp h
        rw [hi3] at this
        omega
      · rintro ⟨T', hT', -, hle⟩
        rw [hmT] at hT'
        cases hT'
        apply hbb.mpr
        rw [hi3]
        omega
    · simp only [hb1t, Bool.false_eq_true, ↓reduceIte, spec_ok]
      have hseq : ¬ T.IsSeq := fun h => hb1t (hb1.mpr h)
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨T', hT', hs', -⟩
        rw [hmT] at hT'
        cases hT'
        exact absurd hs' hseq

/-- The Lean `TotalLocal` of an expression, but for the first disjunct. -/
theorem lm_total_local (lens : plan.lengths.Lengths) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (P : Program) (A : Annotations) (N : Nat)
    (hw : WfAnnotations ra) (hP : ProgramRep rp P) (hann : AnnRep ra P A)
    (hl : LengthsRep lens rp ra P A N) (d : Usize) (dl : Nat) (hd : NatRep d dl)
    (frames : U128) (F : Nat) (hF : frames.val = min F planCap) (in_body : Bool)
    (a : plan.AnnRef) (xa : Ann) (hrep : AnnRefRep ra a xa) {i : Nat} {e : Expr}
    {n : ir.program.Node} (he : ExprRep rp.exprs.nodes.val i e)
    (hn : rp.exprs.nodes.val[i]? = some n) (hmem : P.MembersOf dl e) :
    plan.lengths.Lengths.total_local lens d frames in_body a n ⦃ r =>
      r = true ↔ Expr.TotalLocal P A N dl F in_body xa e ⦄ := by
  have hp : lens.program = rp := hl.1
  have ha : lens.annotations = ra := hl.2.1
  unfold plan.lengths.Lengths.total_local
  rw [ha]
  obtain ⟨total, htot, htv⟩ := hrep.total
  obtain ⟨count, hcount, hcv⟩ := hrep.parts_len
  obtain ⟨len, hlen, hlv⟩ := hrep.length
  rw [htot, hcount, hlen]
  simp only [bind_ok, lift]
  have hc : (UScalar.cast UScalarTy.U128 len).val ≤ planCap := by
    rw [cast_usize_u128]; exact usize_le_cap _
  step with sat_mul_spec frames (UScalar.cast UScalarTy.U128 len) as ⟨i2, hi2⟩
  step with lm_within i2 total as ⟨b, hb⟩
  have hW : b = true ↔ F * xa.length ≤ xa.total := by
    rw [hb, hi2, hF, cast_usize_u128, hlv, ← htv, clamp_mul_cap]
    have := usize_lt_cap total
    omega
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte, spec_ok]
    simp [Expr.TotalLocal, hW.mp hbt]
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
    have hnW : ¬ (F * xa.length ≤ xa.total) := fun h => hbt (hW.mpr h)
    cases he with
    | boolean h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | number h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | text h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | @givenNone _ u l h' hl0 =>
      rw [h'] at hn; cases hn; dsimp only
      have := lm_total_given lens rp ra P A N hw hP hl d dl hd u l hl0 none none rfl a xa hrep
        total htv
      refine spec_mono this ?_
      intro r hr
      rw [hr]
      simp [Expr.TotalLocal, hnW]
    | @givenSome _ u j l e0 h' hl0 he0 =>
      rw [h'] at hn; cases hn; dsimp only
      have := lm_total_given lens rp ra P A N hw hP hl d dl hd u l hl0 (some j) (some e0) rfl a xa
        hrep total htv
      refine spec_mono this ?_
      intro r hr
      rw [hr]
      simp [Expr.TotalLocal, hnW]
    | self h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | @«name» _ u l0 h' hl0 =>
      rw [h'] at hn; cases hn; dsimp only
      by_cases hib : in_body = true
      · simp only [hib, ↓reduceIte, spec_ok]
        simp [Expr.TotalLocal, hnW]
      · simp only [hib, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨D, m, hD, hm, hml⟩ := hasMember_of_memberTy P dl l0 hmem
        have hnl : NatRep u m.label := by rw [hml]; exact hl0
        step with PremMemberAnn_rep hann d u dl D m hd hD hm hnl as ⟨ar, har⟩
        rw [hml] at har
        obtain ⟨t, ht, htv2⟩ := har.total
        rw [ht]
        simp only [bind_ok, spec_ok, decide_eq_true_eq]
        simp [Expr.TotalLocal, hnW]
        constructor <;> intro h <;> scalar_tac
    | binder h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | project h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | apply h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | unit h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | prim h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | range h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | lower h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | upper h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | member h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | and h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | or h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | choose h' =>
      rw [h'] at hn; cases hn; dsimp only
      step with lm_even_totals ra hw a xa hrep as ⟨s, hs⟩
      step with lm_within s total as ⟨bb, hbb⟩
      have hcap := usize_lt_cap total
      simp only [Expr.TotalLocal, hnW, false_or]
      change bb = true ↔ evenSum xa.parts ≤ xa.total
      rw [hbb, hs, htv]
      omega
    | violate h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | list h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | append h' =>
      rw [h'] at hn; cases hn; dsimp only
      refine spec_mono (lm_two_sum ra hw a xa hrep count hcv total htv) ?_
      intro r hr
      rw [hr]
      simp [Expr.TotalLocal, hnW]
    | map h' =>
      rw [h'] at hn; cases hn; dsimp only
      refine spec_mono (lm_two_first ra hw a xa hrep count hcv total htv) ?_
      intro r hr
      rw [hr]
      simp [Expr.TotalLocal, hnW]
    | filter h' =>
      rw [h'] at hn; cases hn; dsimp only
      refine spec_mono (lm_two_first ra hw a xa hrep count hcv total htv) ?_
      intro r hr
      rw [hr]
      simp [Expr.TotalLocal, hnW]
    | sort h' =>
      rw [h'] at hn; cases hn; dsimp only
      refine spec_mono (lm_two_first ra hw a xa hrep count hcv total htv) ?_
      intro r hr
      rw [hr]
      simp [Expr.TotalLocal, hnW]
    | find h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | any h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | all h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | sum h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | product h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | top h' =>
      rw [h'] at hn; cases hn; dsimp only
      refine spec_mono (lm_two_first ra hw a xa hrep count hcv total htv) ?_
      intro r hr
      rw [hr]
      simp [Expr.TotalLocal, hnW]
    | first h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | last h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | unique h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | index h' =>
      rw [h'] at hn; cases hn; dsimp only
      refine spec_mono (lm_one_first ra hw a xa hrep count hcv total htv) ?_
      intro r hr
      rw [hr]
      simp [Expr.TotalLocal, hnW]
    | lookup h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]
    | sizeOf h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.TotalLocal, hnW]

end Lemma.Link
