module
public import Specification.Link.Plan
public import Proofs.Plan.LengthsLocal

/-! `Lengths::long_self`: the lengths of one expression, against `Expr.LongSelf`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

/-- The part `0` has a length at most the length of the evidence, when there are two parts. -/
theorem lm_two_first_len (ra : ir.annotations.Annotations) (hw : WfAnnotations ra) (a : plan.AnnRef)
    (xa : Ann) (hrep : AnnRefRep ra a xa) (count : Usize) (hcv : count.val = xa.parts.length)
    (length : Usize) (hlv : length.val = xa.length) :
    (if count != 2#usize then ok true else do
      let ar ← plan.ann_part ra a 0#usize
      let i3 ← plan.ann_length ra ar
      ok (decide (i3 ≤ length)) : Result Bool) ⦃ r =>
      r = true ↔ ∀ x y, xa.parts = [x, y] → x.length ≤ xa.length ⦄ := by
  by_cases hc : count = 2#usize
  · have hne : ¬ (count != 2#usize) = true := by simp [hc]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hlen : xa.parts.length = 2 := by rw [← hcv, hc]; rfl
    obtain ⟨p0, p1, hps⟩ := parts_two_of_len hlen
    have h0 : 0 < xa.parts.length := by omega
    obtain ⟨pr, hpr, hprep⟩ := AnnRefRep.part hw hrep 0#usize (by simpa using h0)
    rw [hpr]
    simp only [bind_ok]
    obtain ⟨t, ht, htv'⟩ := hprep.length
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

/-- The part `0` has a length at most the length of the evidence, when there is one part. -/
theorem lm_one_first_len (ra : ir.annotations.Annotations) (hw : WfAnnotations ra) (a : plan.AnnRef)
    (xa : Ann) (hrep : AnnRefRep ra a xa) (count : Usize) (hcv : count.val = xa.parts.length)
    (length : Usize) (hlv : length.val = xa.length) :
    (if count != 1#usize then ok true else do
      let ar ← plan.ann_part ra a 0#usize
      let i3 ← plan.ann_length ra ar
      ok (decide (i3 ≤ length)) : Result Bool) ⦃ r =>
      r = true ↔ ∀ x, xa.parts = [x] → x.length ≤ xa.length ⦄ := by
  by_cases hc : count = 1#usize
  · have hne : ¬ (count != 1#usize) = true := by simp [hc]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hlen : xa.parts.length = 1 := by rw [← hcv, hc]; rfl
    obtain ⟨p0, hps⟩ := parts_one_of_len hlen
    have h0 : 0 < xa.parts.length := by omega
    obtain ⟨pr, hpr, hprep⟩ := AnnRefRep.part hw hrep 0#usize (by simpa using h0)
    rw [hpr]
    simp only [bind_ok]
    obtain ⟨t, ht, htv'⟩ := hprep.length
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

/-- The sum of the lengths of the two parts is at most the length of the evidence. -/
theorem lm_two_sum_len (ra : ir.annotations.Annotations) (hw : WfAnnotations ra) (a : plan.AnnRef)
    (xa : Ann) (hrep : AnnRefRep ra a xa) (count : Usize) (hcv : count.val = xa.parts.length)
    (length : Usize) (hlv : length.val = xa.length) :
    (if count != 2#usize then ok true else do
      let ar ← plan.ann_part ra a 0#usize
      let i ← plan.ann_length ra ar
      let ar1 ← plan.ann_part ra a 1#usize
      let i2 ← plan.ann_length ra ar1
      let i4 ← plan.bound.sat_add (UScalar.cast UScalarTy.U128 i) (UScalar.cast UScalarTy.U128 i2)
      ok (decide (i4 ≤ UScalar.cast UScalarTy.U128 length)) : Result Bool) ⦃ r =>
      r = true ↔ ∀ x y, xa.parts = [x, y] → x.length + y.length ≤ xa.length ⦄ := by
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
    obtain ⟨t, ht, htv0⟩ := hprep.length
    obtain ⟨t1, ht1, htv1⟩ := hprep1.length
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
    have hcap := usize_lt_cap length
    have hsv : s.val = min (t.val + t1.val) planCap := by
      rw [hs, cast_usize_u128, cast_usize_u128]
    have hcl := cast_usize_u128 length
    simp only [decide_eq_true_eq]
    constructor
    · intro h x y hxy
      rw [hps] at hxy
      simp only [List.cons.injEq, and_true] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      scalar_tac
    · intro h
      have := h p0 p1 hps
      scalar_tac
  · have hne : (count != 2#usize) = true := by simpa using hc
    simp only [hne, ↓reduceIte, spec_ok]
    refine ⟨fun _ x y hxy => ?_, fun _ => trivial⟩
    have : xa.parts.length = 2 := by rw [hxy]; rfl
    exact absurd (UScalar.eq_of_val_eq (by rw [hcv, this]; rfl)) hc

theorem even_iff (ps : List Ann) (n : Nat) :
    ((∀ x, ps[0]? = some x → x.length ≤ n) ∧ ∀ j x, ps[2 + 2 * j]? = some x → x.length ≤ n) ↔
      ∀ i x, i % 2 = 0 → ps[i]? = some x → x.length ≤ n := by
  constructor
  · rintro ⟨h0, h1⟩ i x hi hx
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact h0 x hx
    · have : i = 2 + 2 * (i / 2 - 1) := by omega
      exact h1 (i / 2 - 1) x (by rw [← this]; exact hx)
  · intro h
    exact ⟨fun x hx => h 0 x rfl hx, fun j x hx => h (2 + 2 * j) x (by omega) hx⟩

/-- A `given` of a list type: the fallback and the rows that a request supplies fit the length. -/
theorem lm_long_given (lens : plan.lengths.Lengths) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (P : Program) (A : Annotations) (N : Nat)
    (hw : WfAnnotations ra) (hP : ProgramRep rp P) (hl : LengthsRep lens rp ra P A N)
    (d : Usize) (dl : Nat) (hd : NatRep d dl) (u : Usize) (ul : Nat) (hu : NatRep u ul)
    (fbN : Option Usize) (fb : Option Expr) (hfb : fbN.isNone = fb.isNone) (a : plan.AnnRef)
    (xa : Ann) (hrep : AnnRefRep ra a xa) (count length : Usize)
    (hcv : count.val = xa.parts.length) (hlv : length.val = xa.length) :
    (do
      let o ← plan.measures.member_ty lens.program d u
      match o with
      | none => ok true
      | some t =>
        do
        let b ← plan.lengths.is_seq t
        if b then
          do
          let b1 := core.option.Option.is_none fbN
          let fallback ← plan.lengths.fallback_within ra a b1 count length
          if fallback then plan.lengths.supplied_within t lens.rows length else ok false
        else ok true : Result Bool) ⦃ r =>
      r = true ↔ ∀ T, P.memberTy dl ul = some T → T.IsSeq →
        (∀ x ∈ fb.toList.zip xa.parts, x.2.length ≤ xa.length) ∧ (T.Suppliable → N ≤ xa.length) ⦄ := by
  have hp : lens.program = rp := hl.1
  have hrows : lens.rows.val = N := hl.2.2.2.1
  rw [hp]
  step with lm_member_ty rp P hP d u dl ul hd hu as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    simp [ho]
  | some t =>
    obtain ⟨T, hT, hmT⟩ := ho
    step with lm_is_seq t T hT as ⟨b, hb⟩
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      have hseq := hb.mp hbt
      rw [hfb]
      step with lm_fallback_within ra hw a xa hrep fb fb.isNone rfl count hcv length as ⟨fl, hfl⟩
      by_cases hflt : fl = true
      · simp only [hflt, ↓reduceIte]
        step with lm_supplied_within t T hT lens.rows N hrows length as ⟨sw, hsw⟩
        constructor
        · intro h T' hT' _
          rw [hmT] at hT'; cases hT'
          exact ⟨fun x hx => by rw [← hlv]; exact hfl.mp hflt x hx, fun hs => by
            rw [← hlv]; exact hsw.mp h hs⟩
        · intro h
          have := h T hmT hseq
          apply hsw.mpr
          intro hs; rw [hlv]; exact this.2 hs
      · simp only [hflt, Bool.false_eq_true, ↓reduceIte, spec_ok]
        constructor
        · intro h; exact absurd h (by simp)
        · intro h
          have := (h T hmT hseq).1
          apply absurd _ hflt
          apply hfl.mpr
          intro x hx; rw [hlv]; exact this x hx
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
      have hseq : ¬ T.IsSeq := fun h => hbt (hb.mpr h)
      refine ⟨fun _ T' hT' hs' => ?_, fun _ => trivial⟩
      rw [hmT] at hT'; cases hT'
      exact absurd hs' hseq

theorem natreps_list (l : List Usize) (h : ∀ x ∈ l.map (·.val), x < nameLimit) :
    List.Forall₂ NatRep l (l.map (·.val)) := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    refine .cons ⟨rfl, h x.val (by simp)⟩ (ih ?_)
    intro y hy; exact h y (by simp at hy ⊢; right; exact hy)

/-- A set of definitions that a `Vec` stands for: each of its items stands for a number. -/
theorem SetRep.natreps {v : alloc.vec.Vec Usize} {s : Finset Nat} (h : SetRep v s) :
    List.Forall₂ NatRep v.val (ids v) := by
  obtain ⟨-, hlt, -⟩ := h
  exact natreps_list v.val hlt

/-- A member that the definition has by `Definition.member`. -/
theorem hasMember_of_member (P : Program) (f l : Nat)
    (h : ((P.definitions[f]?).bind (·.member l)).isSome = true) : HasMember P f l := by
  cases hD : P.definitions[f]? with
  | none => simp [hD] at h
  | some D =>
    cases hm : D.member l with
    | none => simp [hD, hm] at h
    | some m =>
      refine ⟨D, m, hD, ?_, ?_⟩
      · exact List.mem_of_find?_eq_some hm
      · have := List.find?_some hm
        simpa using this

/-- `Lengths::long_self` is `Expr.LongSelf`. -/
theorem lm_long_self (lens : plan.lengths.Lengths) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (P : Program) (A : Annotations) (N : Nat)
    (hw : WfAnnotations ra) (hP : ProgramRep rp P) (hann : AnnRep ra P A)
    (hl : LengthsRep lens rp ra P A N) (d : Usize) (dl : Nat) (hd : NatRep d dl)
    (bl : Slice Usize) (blL : List Nat)
    (hbl : List.Forall₂ (fun (r : Usize) (n : Nat) => r.val = n) bl.val blL)
    (a : plan.AnnRef) (xa : Ann) (hrep : AnnRefRep ra a xa) {i : Nat} {e : Expr}
    {n : ir.program.Node} (he : ExprRep rp.exprs.nodes.val i e)
    (hn : rp.exprs.nodes.val[i]? = some n) (hmem : P.MembersOf dl e) :
    plan.lengths.Lengths.long_self lens d bl a n ⦃ r =>
      r = true ↔ Expr.LongSelf P A N dl blL xa e ⦄ := by
  have hp : lens.program = rp := hl.1
  have ha : lens.annotations = ra := hl.2.1
  unfold plan.lengths.Lengths.long_self
  rw [ha]
  obtain ⟨count, hcount, hcv⟩ := hrep.parts_len
  obtain ⟨length, hlength, hlv⟩ := hrep.length
  rw [hlength, hcount]
  simp only [bind_ok]
  cases he with
    | boolean h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | number h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | text h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | @givenNone _ u l h' hl0 =>
      rw [h'] at hn; cases hn; dsimp only
      have := lm_long_given lens rp ra P A N hw hP hl d dl hd u l hl0 none none rfl a xa hrep count
        length hcv hlv
      refine spec_mono this ?_
      intro r hr
      rw [hr]
      simp [Expr.LongSelf]
    | @givenSome _ u j l e0 h' hl0 he0 =>
      rw [h'] at hn; cases hn; dsimp only
      have := lm_long_given lens rp ra P A N hw hP hl d dl hd u l hl0 (some j) (some e0) rfl a xa
        hrep count length hcv hlv
      refine spec_mono this ?_
      intro r hr
      rw [hr]
      simp [Expr.LongSelf]
    | self h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | @«name» _ u l0 h' hl0 =>
      rw [h'] at hn; cases hn; dsimp only
      obtain ⟨D, m, hD, hm, hml⟩ := hasMember_of_memberTy P dl l0 hmem
      have hnl : NatRep u m.label := by rw [hml]; exact hl0
      step with PremMemberAnn_rep hann d u dl D m hd hD hm hnl as ⟨ar, har⟩
      rw [hml] at har
      obtain ⟨t, ht, htv2⟩ := har.length
      rw [ht]
      simp only [bind_ok, spec_ok, decide_eq_true_eq]
      simp only [Expr.LongSelf]
      constructor <;> intro h <;> scalar_tac
    | @binder _ u k h' hk =>
      rw [h'] at hn; cases hn; dsimp only
      have hbl' := hbl.length_eq
      by_cases hge : u ≥ Slice.len bl
      · simp only [hge, ↓reduceIte, spec_ok]
        simp only [Expr.LongSelf]
        refine ⟨fun _ n hn' => ?_, fun _ => trivial⟩
        have := (List.getElem?_eq_some_iff.mp hn').1
        have : ¬ u.val ≥ bl.val.length := by
          rw [hk.1]; omega
        exact absurd (by have := (slice_len_lt bl u); scalar_tac) this
      · simp only [hge, ↓reduceIte]
        have hlt : u.val < bl.val.length := by
          have : ¬ u.val ≥ (Slice.len bl).val := fun h => hge (by scalar_tac)
          have h2 : (Slice.len bl).val = bl.val.length := rfl
          omega
        obtain ⟨y, hy⟩ : ∃ y, bl.val[u.val]? = some y := ⟨bl.val[u.val], by simp [hlt]⟩
        obtain ⟨nn, hnn, hyn⟩ := forall₂_getElem? hbl hy
        rw [slice_at u hy]
        simp only [bind_ok, spec_ok, decide_eq_true_eq]
        simp only [Expr.LongSelf]
        have hnn' : blL[k]? = some nn := by rw [← hk.1]; exact hnn
        constructor
        · intro h n hn'
          rw [hnn'] at hn'; cases hn'
          scalar_tac
        · intro h
          have := h nn hnn'
          scalar_tac
    | @project _ j u ds t0 e0 l s0 ty h' he0 hl0 hs0 ht0 =>
      rw [h'] at hn; cases hn; dsimp only
      have hnat := SetRep.natreps hs0
      have hxs : ∀ x ∈ ids ds, HasMember P x l := by
        intro x hx
        have : x ∈ s0 := by rw [hs0.2.2]; exact List.mem_toFinset.mpr hx
        exact hasMember_of_memberTy P x l (hmem x this)
      have := lm_members_within ra P A hann (alloc.vec.Vec.deref ds) (ids ds)
        (by simpa using hnat) u l hl0 hxs length
      refine spec_mono this ?_
      intro r hr
      rw [hr]
      simp only [Expr.LongSelf]
      rw [← hlv]
      constructor
      · intro h x hx
        apply h
        rw [hs0.2.2] at hx
        exact List.mem_toFinset.mp hx
      · intro h x hx
        apply h
        rw [hs0.2.2]
        exact List.mem_toFinset.mpr hx
    | @apply _ f nn args fl nl ars h' hd0 hn0 hargs =>
      rw [h'] at hn; cases hn; dsimp only
      have hmem' : ∀ q ∈ ars, HasMember P fl q.1 := by
        intro q hq
        obtain ⟨-, hq'⟩ := hmem
        have := hq' q hq
        exact hasMember_of_member P fl q.1 this
      have := lm_arguments_within ra hw P A hann a xa hrep f fl hd0 (alloc.vec.Vec.deref args) ars
        (by simpa using hargs.labels) hmem'
      refine spec_mono this ?_
      intro r hr
      rw [hr]
      simp only [Expr.LongSelf]
    | unit h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | prim h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | range h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | lower h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | upper h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | member h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | and h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | or h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | choose h' =>
      rw [h'] at hn; cases hn; dsimp only
      refine spec_mono (lm_even_lengths_within ra hw a xa hrep length) ?_
      intro r hr
      rw [hr]
      simp only [Expr.LongSelf]
      rw [hlv]
      exact (even_iff xa.parts xa.length).symm
    | violate h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | @list _ v0 t0 es0 ty0 h' he0 ht0 =>
      rw [h'] at hn; cases hn; dsimp only
      simp only [spec_ok, decide_eq_true_eq]
      simp only [Expr.LongSelf]
      have hl2 := he0.length_eq
      simp only [ids, List.length_map] at hl2
      constructor <;> intro h <;> scalar_tac
    | append h' =>
      rw [h'] at hn; cases hn; dsimp only
      simp only [lift, bind_ok]
      refine spec_mono (lm_two_sum_len ra hw a xa hrep count hcv length hlv) ?_
      intro r hr
      rw [hr]
      simp [Expr.LongSelf]
    | map h' =>
      rw [h'] at hn; cases hn; dsimp only
      refine spec_mono (lm_two_first_len ra hw a xa hrep count hcv length hlv) ?_
      intro r hr
      rw [hr]
      simp [Expr.LongSelf]
    | filter h' =>
      rw [h'] at hn; cases hn; dsimp only
      refine spec_mono (lm_two_first_len ra hw a xa hrep count hcv length hlv) ?_
      intro r hr
      rw [hr]
      simp [Expr.LongSelf]
    | sort h' =>
      rw [h'] at hn; cases hn; dsimp only
      refine spec_mono (lm_two_first_len ra hw a xa hrep count hcv length hlv) ?_
      intro r hr
      rw [hr]
      simp [Expr.LongSelf]
    | find h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | any h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | all h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | sum h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | product h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | top h' =>
      rw [h'] at hn; cases hn; dsimp only
      refine spec_mono (lm_two_first_len ra hw a xa hrep count hcv length hlv) ?_
      intro r hr
      rw [hr]
      simp [Expr.LongSelf]
    | first h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | last h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | unique h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | index h' =>
      rw [h'] at hn; cases hn; dsimp only
      refine spec_mono (lm_one_first_len ra hw a xa hrep count hcv length hlv) ?_
      intro r hr
      rw [hr]
      simp [Expr.LongSelf]
    | lookup h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]
    | sizeOf h' => rw [h'] at hn; cases hn; dsimp only; simp only [spec_ok]; simp [Expr.LongSelf]

end Lemma.Link
