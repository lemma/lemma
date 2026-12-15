module
public import Specification.Link.Plan
public import Proofs.Plan.LengthsLocal
public import Proofs.Plan.LengthsSelf
public import Proofs.Plan.RankingBase

/-! `total_local` and `long_self` of the Rust are `Expr.TotalLocal` and `Expr.LongSelf` for every
expression, whether or not the members that it names exist: the evidence is read through
`AnnRepAll` (`member_ann` finds the default tree at a member that no definition has). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

/-- `members_within`: the members `l` of the definitions `xs` have a length at most `length`. -/
theorem lr_members_within (ra : ir.annotations.Annotations) (A : Annotations)
    (hAll : AnnRepAll ra A) (s : Slice Usize) (xs : List Nat)
    (hs : List.Forall₂ NatRep s.val xs) (l : Usize) (ln : Nat) (hl : NatRep l ln)
    (length : Usize) :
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
      step with rk_member_ann hAll u l as ⟨ar, har⟩
      rw [hurep.1, hl.1] at har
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
theorem lr_arguments_within (ra : ir.annotations.Annotations) (hw : WfAnnotations ra)
    (A : Annotations) (hAll : AnnRepAll ra A) (a : plan.AnnRef) (xa : Ann)
    (hrep : AnnRefRep ra a xa) (f : Usize) (fl : Nat) (hf : NatRep f fl)
    (args : Slice ir.program.Argument) (als : List (Nat × Expr))
    (hl : List.Forall₂ (fun (r : ir.program.Argument) (q : Nat × Expr) => NatRep r.label q.1)
      args.val als) :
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
      step with rk_member_ann hAll f ar.label as ⟨mar, hmar⟩
      rw [hf.1, hr.1] at hmar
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

/-- The Lean `TotalLocal` of an expression, but for the first disjunct. -/
theorem lr_total_local (lens : plan.lengths.Lengths) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (P : Program) (A : Annotations) (N : Nat)
    (hw : WfAnnotations ra) (hP : ProgramRep rp P) (hAll : AnnRepAll ra A)
    (hl : LengthsRep lens rp ra P A N) (d : Usize) (dl : Nat) (hd : NatRep d dl)
    (frames : U128) (F : Nat) (hF : frames.val = min F planCap) (in_body : Bool)
    (a : plan.AnnRef) (xa : Ann) (hrep : AnnRefRep ra a xa) {i : Nat} {e : Expr}
    {n : ir.program.Node} (he : ExprRep rp.exprs.nodes.val i e)
    (hn : rp.exprs.nodes.val[i]? = some n) :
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
        step with rk_member_ann hAll d u as ⟨ar, har⟩
        rw [hd.1, hl0.1] at har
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

/-- `Lengths::long_self` is `Expr.LongSelf`. -/
theorem lr_long_self (lens : plan.lengths.Lengths) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (P : Program) (A : Annotations) (N : Nat)
    (hw : WfAnnotations ra) (hP : ProgramRep rp P) (hAll : AnnRepAll ra A)
    (hl : LengthsRep lens rp ra P A N) (d : Usize) (dl : Nat) (hd : NatRep d dl)
    (bl : Slice Usize) (blL : List Nat)
    (hbl : List.Forall₂ (fun (r : Usize) (n : Nat) => r.val = n) bl.val blL)
    (a : plan.AnnRef) (xa : Ann) (hrep : AnnRefRep ra a xa) {i : Nat} {e : Expr}
    {n : ir.program.Node} (he : ExprRep rp.exprs.nodes.val i e)
    (hn : rp.exprs.nodes.val[i]? = some n) :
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
      step with rk_member_ann hAll d u as ⟨ar, har⟩
      rw [hd.1, hl0.1] at har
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
      have := lr_members_within ra A hAll (alloc.vec.Vec.deref ds) (ids ds)
        (by simpa using hnat) u l hl0 length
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
      have := lr_arguments_within ra hw A hAll a xa hrep f fl hd0 (alloc.vec.Vec.deref args) ars
        (by simpa using hargs.labels)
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
