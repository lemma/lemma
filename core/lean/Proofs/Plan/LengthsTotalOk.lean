module
public import Specification.Link.Plan
public import Proofs.Plan.LengthsSelf

/-! `Decide.totalOk`: the total of a member with a `given` of a list type holds the totals of its
fallback, of the arguments that bind it, and `N` when a request can supply it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

/-- `total_ok` of a member whose expression is a `given`. -/
theorem lm_total_ok_given (lens : plan.lengths.Lengths) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (P : Program) (A : Annotations) (N : Nat)
    (hw : WfAnnotations ra) (hP : ProgramRep rp P) (hann : AnnRep ra P A)
    (hl : LengthsRep lens rp ra P A N) (d : Usize) (dl : Nat) (hd : NatRep d dl)
    (D : Definition) (hD : P.definitions[dl]? = some D) (m : MemberDecl) (hm : m ∈ D.members)
    (lab : Usize) (hlab : NatRep lab m.label) (u : Usize) (ul : Nat) (hu : NatRep u ul)
    (fbN : Option Usize) (fb : Option Expr) (hfb : fbN.isSome = fb.isSome) :
    (if u = lab then
      do
      let o ← plan.measures.member_ty rp d lab
      match o with
      | none => ok true
      | some t =>
        do
        let b ← plan.lengths.is_seq t
        if b then
          do
          let a ← plan.member_ann lens.annotations d lab
          let i ← plan.lengths.Lengths.given_total lens d lab (core.option.Option.is_some fbN) t a
          let i1 ← plan.ann_total lens.annotations a
          plan.lengths.within i i1
        else ok true
     else ok true : Result Bool) ⦃ r =>
      r = true ↔ (ul = m.label → ∀ T, P.memberTy dl m.label = some T → T.IsSeq →
        P.argTotal A dl m.label + ((fb.toList.zip (A.member dl m.label).parts).map (·.2.total)).sum +
          (if T.Suppliable then N else 0) ≤ (A.member dl m.label).total) ⦄ := by
  have hp : lens.program = rp := hl.1
  have ha : lens.annotations = ra := hl.2.1
  by_cases hul : u = lab
  · simp only [hul, ↓reduceIte]
    have hul' : ul = m.label := by rw [← hu.1, hul]; exact hlab.1
    rw [ha]
    step with lm_member_ty rp P hP d lab dl m.label hd hlab as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [spec_ok]
      simp [ho]
    | some t =>
      obtain ⟨T, hT, hmT⟩ := ho
      step with lm_is_seq t T hT as ⟨b, hb⟩
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        step with PremMemberAnn_rep hann d lab dl D m hd hD hm hlab as ⟨ar, har⟩
        obtain ⟨xa, hxa, hrepx⟩ : ∃ xa, xa = A.member dl m.label ∧ AnnRefRep ra ar xa := ⟨_, rfl, har⟩
        have hgt := lm_given_total lens rp ra P A N hw hl d dl hd lab m.label hlab fb.isSome t T hT
          ar xa hrepx
        rw [hfb]
        step with hgt as ⟨i, hi⟩
        obtain ⟨t1, ht1, ht1v⟩ := hrepx.total
        rw [ht1]
        simp only [bind_ok]
        step with lm_within i t1 as ⟨bb, hbb⟩
        have hcap := usize_lt_cap t1
        have hseq := hb.mp hbt
        rw [fb_zip_sum, ← hxa]
        constructor
        · intro h _ T' hT' _
          rw [hmT] at hT'; cases hT'
          have := hbb.mp h
          rw [hi] at this
          omega
        · intro h
          have := h hul' T hmT hseq
          apply hbb.mpr
          rw [hi]
          omega
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hseq : ¬ T.IsSeq := fun h => hbt (hb.mpr h)
        refine ⟨fun _ _ T' hT' hs' => ?_, fun _ => trivial⟩
        rw [hmT] at hT'; cases hT'
        exact absurd hs' hseq
  · simp only [hul, ↓reduceIte, spec_ok]
    have hul' : ¬ ul = m.label := by
      intro h; apply hul; apply UScalar.eq_of_val_eq; rw [hu.1, hlab.1]; exact h
    exact ⟨fun _ h => absurd h hul', fun _ => trivial⟩

/-- `Lengths::total_ok` is `Program.TotalOk`. -/
theorem Decide.totalOk_proof : Decide.totalOk := by
  intro rp ra P A lens N d mi dl D m hin hl hd hD hm
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep⟩ := hin
  apply PremDecides_of_spec
  have hp : lens.program = rp := hl.1
  have hmem : m ∈ D.members := List.mem_of_getElem? hm
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hprog hd hD
  obtain ⟨rm, hrm0, hrm⟩ := PremMember_of_rep hdr hm
  unfold Program.TotalOk
  unfold plan.lengths.Lengths.total_ok
  rw [hp]
  simp only [alloc.vec.Vec.index_slice_index]
  rw [vec_idx d hrd]
  simp only [bind_ok]
  rw [vec_idx mi hrm0]
  simp only [bind_ok]
  obtain ⟨n, hn⟩ := PremNode_of_rep hrm.2.2.2
  rw [vec_idx rm.expr hn]
  simp only [bind_ok]
  have hexp := hrm.2.2.2
  generalize m.expr = E at hexp ⊢
  cases hexp with
    | boolean h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | number h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | text h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | @givenNone _ u l h' hl0 =>
      rw [h'] at hn; cases hn; dsimp only
      refine spec_mono (lm_total_ok_given lens rp ra P A N hwa hprog hann hl d dl hd D hD m hmem
        rm.label hrm.1 u l hl0 none none rfl) ?_
      intro r hr
      rw [hr]
      simp only [Expr.given.injEq]
      constructor
      · rintro h fb ⟨hlm, hfb⟩ T hT hs
        subst hfb
        exact h hlm T hT hs
      · intro h hlm T hT hs
        exact h none ⟨hlm, rfl⟩ T hT hs
    | @givenSome _ u j l e0 h' hl0 he0 =>
      rw [h'] at hn; cases hn; dsimp only
      refine spec_mono (lm_total_ok_given lens rp ra P A N hwa hprog hann hl d dl hd D hD m hmem
        rm.label hrm.1 u l hl0 (some j) (some e0) rfl) ?_
      intro r hr
      rw [hr]
      simp only [Expr.given.injEq]
      constructor
      · rintro h fb ⟨hlm, hfb⟩ T hT hs
        subst hfb
        exact h hlm T hT hs
      · intro h hlm T hT hs
        exact h (some e0) ⟨hlm, rfl⟩ T hT hs
    | self h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | «name» h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | binder h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | project h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | apply h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | unit h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | prim h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | range h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | lower h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | upper h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | member h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | and h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | or h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | choose h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | violate h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | list h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | append h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | map h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | filter h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | sort h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | find h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | any h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | all h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | sum h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | product h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | top h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | first h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | last h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | unique h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | index h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | lookup h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp
    | sizeOf h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp

end Lemma.Link
