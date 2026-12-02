module
public import Specification.Link.ReasonsLengths
public import Proofs.Reasons.LengthsFailures

/-! `lengths_reasons::secondary`: the secondary flag of a failure, given `FlagLengths`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

theorem childrenOf_expr_part (F : Nat) (b : Bool) (bl : List Nat) (e : Expr) (x : Ann) (i : Nat)
    (ch : LItem) (h : (childrenOf F b bl e x)[i]? = some ch) : e.parts[i]? = some ch.expr := by
  unfold childrenOf at h
  simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff] at h
  obtain ⟨c, ⟨a, ha, rfl⟩, rfl⟩ := h
  have := (List.getElem?_zip_eq_some.mp ha).1
  simpa [LItem.expr] using this

/-- The positions of a worklist that is `LEnum` and that the Rust holds are `WalkedPath`s. -/
theorem walkedPath_of_enum (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (N dl : Nat) {T : List LPos} {L0 : LItem} (hE : LEnum T L0)
    (nodes : List plan.lengths_reasons.Walked)
    (hT : List.Forall₂ (WalkedRep rp ra P A N dl) nodes T) :
    ∀ j p, T[j]? = some p → WalkedPath rp nodes j p.item.expr p.path := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro p hp
    obtain ⟨w, hw, hwrep⟩ := forall₂_getElem?' hT hp
    by_cases hj : 0 < j
    · obtain ⟨q, hq, hlt, hch, hpath⟩ := hE.sound j p hp hj
      have hqrec := ih p.parent hlt q hq
      have hpart := childrenOf_expr_part _ _ _ _ _ _ _ hch
      have := WalkedPath.step hw hj hwrep.parent hlt hqrec
        (by rw [hwrep.index]; exact hpart) hwrep.expr
      rw [hpath, ← hwrep.index]
      exact this
    · have hj0 : j = 0 := by omega
      subst hj0
      have h0 := hE.root
      rw [h0] at hp
      cases hp
      exact WalkedPath.root hw hwrep.expr

theorem given_rep {nodes : List ir.program.Node} {i : Nat} {e : Expr} {u : Usize}
    {f : Option Usize} (h : ExprRep nodes i e) (hn : nodes[i]? = some (.Given u f)) :
    ∃ l fb, e = .given l fb ∧ NatRep u l := by
  cases h <;> simp_all

/-- `secondary` is the second part of `Long.SecondaryAt`, given `FlagLengths`. -/
theorem secondary_spec (hFlag : FlagLengths) (lens : plan.lengths.Lengths)
    (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program) (A : Annotations)
    (N : Nat) (hinp : PlanInputs rp ra P A) (hP : ProgramRep rp P)
    (hl : LengthsRep lens rp ra P A N)
    (d : Usize) (dl : Nat) (hd : NatRep d dl) (e0 : Expr) (x0 : Ann) (fit : Bool)
    (hfit : fit = true ↔ Ann.Fits x0 e0) (hx0 : x0.size < nameLimit)
    {T : List LPos} {L0 : LItem} (hE : LEnum T L0) (hL0 : L0.expr = e0)
    (nodes : Slice plan.lengths_reasons.Walked)
    (hT : List.Forall₂ (WalkedRep rp ra P A N dl) nodes.val T)
    (j : Usize) (p : LPos) (hp : T[j.val]? = some p) :
    plan.lengths_reasons.secondary lens d nodes j fit ⦃ b =>
      (b = true ↔ (p.item.ann.parts.length ≠ p.item.expr.parts.length ∨
        (¬ p.item.1 * p.item.ann.length ≤ p.item.ann.total ∧
          (∃ l fb, p.item.expr = .given l fb ∧ P.memberTy dl l = none) ∧ Ann.Fits x0 e0 ∧
          ∃ Γ' x, Walk P.NameStep p.path ⟨dl, []⟩ e0 Γ' x))) ⦄ := by
  have hRep := hinp.2.2.2.2.1
  have hWf := hinp.2.1
  have hprog : lens.program = rp := hl.1
  have han : lens.annotations = ra := hl.2.1
  unfold plan.lengths_reasons.secondary
  obtain ⟨w, hw', hwrep⟩ := forall₂_getElem?' hT hp
  rw [slice_at j hw']
  simp only [bind_ok]
  by_cases hmis : w.mismatch = true
  · simp only [hmis, ↓reduceIte, spec_ok, true_iff]
    exact Or.inl (hwrep.mismatch.mp hmis)
  · simp only [hmis, Bool.false_eq_true, ↓reduceIte]
    have hmis' : ¬ (p.item.ann.parts.length ≠ p.item.expr.parts.length) :=
      fun h => hmis (hwrep.mismatch.mpr h)
    obtain ⟨n, hn⟩ := PremNode_of_rep hwrep.expr
    rw [hprog]
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx w.expr hn]
    simp only [bind_ok]
    by_cases hg : p.item.expr.IsGiven
    · obtain ⟨u0, f0, hn0⟩ := (PremGiven_of_rep hwrep.expr).mpr hg
      rw [hn0] at hn; cases hn
      obtain ⟨l, fb, hfb, hlu⟩ := given_rep hwrep.expr hn0
      simp only
      obtain ⟨o, hmo, ho⟩ := Lemma.Proofs.spec_imp_exists (lm_member_ty rp P hP d u0 dl l hd hlu)
      rw [hmo]
      simp only [bind_ok]
      cases o with
      | none =>
        have hnone : core.option.Option.is_none (none : Option ir.syntax.Ty) = true := rfl
        simp only [hnone, ↓reduceIte]
        obtain ⟨len, hlen, hlv⟩ := hwrep.ann.length
        obtain ⟨total, htot, htv⟩ := hwrep.ann.total
        rw [han, hlen]
        simp only [bind_ok, lift]
        have hc : (UScalar.cast UScalarTy.U128 len).val ≤ planCap := by
          rw [cast_usize_u128]; exact usize_le_cap _
        step with sat_mul_spec w.frames (UScalar.cast UScalarTy.U128 len) as ⟨i2, hi2⟩
        rw [htot]
        simp only [bind_ok]
        have hW : (i2 > UScalar.cast UScalarTy.U128 total) ↔
            ¬ p.item.1 * p.item.ann.length ≤ p.item.ann.total := by
          have h1 : (i2 > UScalar.cast UScalarTy.U128 total) ↔
              (UScalar.cast UScalarTy.U128 total).val < i2.val := by scalar_tac
          rw [h1, hi2, hwrep.frames]
          simp only [cast_usize_u128]
          rw [hlv, clamp_mul_cap, htv]
          have := usize_lt_cap total
          omega
        by_cases hgt : i2 > UScalar.cast UScalarTy.U128 total
        · simp only [hgt, ↓reduceIte]
          by_cases hf : fit = true
          · simp only [hf, ↓reduceIte]
            have hroot := walkedPath_of_enum rp ra P A N dl hE nodes.val hT 0 ⟨L0, [], 0, 0⟩ hE.root
            have hpth := walkedPath_of_enum rp ra P A N dl hE nodes.val hT j.val p hp
            simp only [hL0] at hroot
            obtain ⟨bb, hbb, hbbiff⟩ := hFlag rp ra P A d dl nodes j e0 p.item.expr p.path x0 hinp hd
              (hfit.mp hf) hx0 hroot hpth
            rw [hbb]
            refine (spec_ok _).mpr ?_
            rw [hbbiff]
            constructor
            · intro h
              exact Or.inr ⟨hW.mp hgt, ⟨l, fb, hfb, ho⟩, hfit.mp hf, h⟩
            · rintro (h | ⟨-, -, -, h⟩)
              · exact absurd h hmis'
              · exact h
          · simp only [hf, Bool.false_eq_true, ↓reduceIte, spec_ok]
            constructor
            · intro h; exact absurd h (by simp)
            · rintro (h | ⟨-, -, h, -⟩)
              · exact absurd h hmis'
              · exact absurd (hfit.mpr h) hf
        · simp only [hgt, ↓reduceIte, spec_ok]
          constructor
          · intro h; exact absurd h (by simp)
          · rintro (h | ⟨h, -, -, -⟩)
            · exact absurd h hmis'
            · exact absurd (hW.mpr h) hgt
      | some t =>
        obtain ⟨T0, -, hT0⟩ := ho
        have hsome : core.option.Option.is_none (some t) = false := rfl
        simp only [hsome, Bool.false_eq_true, ↓reduceIte]
        rw [spec_ok]
        constructor
        · intro h; exact absurd h (by simp)
        · rintro (h | ⟨-, ⟨l', fb', h1, h2⟩, -, -⟩)
          · exact absurd h hmis'
          · rw [hfb] at h1
            cases h1
            rw [hT0] at h2
            cases h2
    · have hnn : ∀ u f, n ≠ .Given u f := by
        intro u f hnf
        subst hnf
        exact hg ((PremGiven_of_rep hwrep.expr).mp ⟨u, f, hn⟩)
      have hnog : ¬ ∃ l fb, p.item.expr = .given l fb ∧ P.memberTy dl l = none := by
        rintro ⟨l, fb, h1, -⟩
        exact hg (by rw [h1]; trivial)
      cases n <;> first | exact absurd rfl (hnn _ _) |
        (simp only [spec_ok, Bool.false_eq_true, false_iff, not_or]
         exact ⟨hmis', fun ⟨_, h, _, _⟩ => hnog h⟩)

end Lemma.Link
