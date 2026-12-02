module
public import Proofs.Plan.PremisesInstance

/-! `declared_type_ok` and `row_fallback_ok`: clause 1 of `Program.MemberOk`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

theorem PremListEmpty {nodes : List ir.program.Node} {j : Nat} {x : Expr}
    (h : ExprRep nodes j x) :
    (∃ ty, x = .list [] ty) ↔ ∃ (v : alloc.vec.Vec Usize) (t : ir.syntax.Elem),
      nodes[j]? = some (ir.program.Node.List v t) ∧ v.val = [] := by
  constructor
  · rintro ⟨ty, rfl⟩
    cases h with
    | list hn he ht =>
      rename_i v t
      exact ⟨v, t, hn, by simpa [ids] using (List.forall₂_nil_right_iff.mp he)⟩
  · rintro ⟨v, t, hn, hv⟩
    obtain ⟨es, ty, hes, ht, rfl⟩ := PremInv_List h hn
    have hids : ids v = [] := by simp [ids, hv]
    rw [hids] at hes
    have : es = [] := List.forall₂_nil_left_iff.mp hes
    exact ⟨ty, by rw [this]⟩

theorem PremRowFallback_spec {rp : ir.program.Program} (ty : ir.syntax.Ty) (T : Ty) (expr : Usize)
    (e : Expr) (hty : TyRep ty T) (he : ExprRep rp.exprs.nodes.val expr.val e) :
    plan.premises.row_fallback_ok rp ty expr ⦃ r =>
      r = true ↔ ∀ (r : Nat) (l : Nat) (fb : Option Expr) (x : Expr), T = .list (.row r) →
        e = .given l fb → fb = some x → ∃ ty', x = .list [] ty' ⦄ := by
  unfold plan.premises.row_fallback_ok
  cases ty with
  | Elem a =>
    simp only [spec_ok]
    refine ⟨fun _ r l fb x hT => ?_, fun _ => trivial⟩
    cases T <;> simp_all [TyRep]
  | Keyed a b =>
    simp only [spec_ok]
    refine ⟨fun _ r l fb x hT => ?_, fun _ => trivial⟩
    cases T <;> simp_all [TyRep]
  | List a =>
    cases a with
    | Boolean | Number | Text | Measure _ | Range _ | Inst _ =>
      simp only [spec_ok]
      refine ⟨fun _ r l fb x hT => ?_, fun _ => trivial⟩
      cases T <;> simp_all [TyRep, ElemRep]
    | Row r0 =>
      obtain ⟨r1, hT, hr1⟩ : ∃ r1, T = .list (.row r1) ∧ r0.val = r1 := by
        cases T with
        | list f =>
          cases f <;> simp_all [TyRep, ElemRep, NatRep]
        | _ => simp_all [TyRep]
      subst hT
      obtain ⟨n0, hn0⟩ := PremNode_of_rep he
      have hnb := (PremIndex_of_getElem? hn0).1
      step as ⟨n, hn⟩
      have hn' : n = n0 := by rw [hn]; exact (PremIndex_of_getElem? hn0).2
      subst hn'
      cases n with
      | Given u o =>
        cases o with
        | none =>
          simp only [spec_ok]
          have hx := PremGiven_none_inv he hn0
          refine ⟨fun _ r l fb x _ hg hfb => ?_, fun _ => trivial⟩
          rw [hx] at hg
          simp only [Expr.given.injEq] at hg
          rw [← hg.2] at hfb
          simp at hfb
        | some fb =>
          obtain ⟨x, hx, rfl⟩ := PremGiven_some_inv2 he hn0
          obtain ⟨n1, hn1⟩ := PremNode_of_rep hx
          have hn1b := (PremIndex_of_getElem? hn1).1
          step as ⟨n1', hn1'⟩
          have hn1'' : n1' = n1 := by rw [hn1']; exact (PremIndex_of_getElem? hn1).2
          subst hn1''
          have hlist := PremListEmpty hx
          have hkey : (∀ (r : Nat) (l : Nat) (fb' : Option Expr) (x' : Expr), Ty.list (.row r1) = .list (.row r) →
              Expr.given u.val (some x) = .given l fb' → fb' = some x' → ∃ ty', x' = .list [] ty') ↔
              ∃ ty, x = .list [] ty := by
            constructor
            · intro h
              exact h r1 u.val (some x) x rfl rfl rfl
            · rintro hh r l fb' x' _ hg hfb
              simp only [Expr.given.injEq] at hg
              rw [← hg.2] at hfb
              have := Option.some.inj hfb
              subst this
              exact hh
          cases n1' with
          | List v t =>
            simp only [alloc.vec.Vec.is_empty]
            by_cases hv : v.val = []
            · have : v.length = 0 := by simp [alloc.vec.Vec.length, hv]
              simp only [this, decide_true, Std.bind_ok, ↓reduceIte, spec_ok]
              refine ⟨fun _ => hkey.mpr (hlist.mpr ⟨v, t, hn1, hv⟩), fun _ => trivial⟩
            · have : ¬ v.length = 0 := by simp [alloc.vec.Vec.length, hv]
              simp only [this, decide_false, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, spec_ok]
              refine ⟨fun h => absurd h (by simp), fun h => ?_⟩
              obtain ⟨v', t', hn', hv'⟩ := hlist.mp (hkey.mp h)
              rw [hn1] at hn'
              have := Option.some.inj hn'
              injection this with h1 h2
              subst h1
              exact absurd hv' hv
          | _ =>
            simp only [spec_ok]
            refine ⟨fun h => absurd h (by simp), fun h => ?_⟩
            obtain ⟨v', t', hn', _⟩ := hlist.mp (hkey.mp h)
            rw [hn1] at hn'
            simp at hn'
      | _ =>
        simp only [spec_ok]
        refine ⟨fun _ r l fb x _ hg hfb => ?_, fun _ => trivial⟩
        rw [hg] at he
        obtain ⟨u', f', h'⟩ := (PremGiven_of_rep he).mpr trivial
        rw [hn0] at h'
        simp at h'


theorem PremRowFallback_elem (rp : ir.program.Program) (a : ir.syntax.Elem) (expr : Usize) :
    plan.premises.row_fallback_ok rp (.Elem a) expr = ok true := by
  unfold plan.premises.row_fallback_ok; rfl

theorem PremRowFallback_list_other (rp : ir.program.Program) (a : ir.syntax.Elem) (expr : Usize)
    (h : ∀ r, a ≠ .Row r) : plan.premises.row_fallback_ok rp (.List a) expr = ok true := by
  unfold plan.premises.row_fallback_ok
  cases a <;> first | rfl | exact absurd rfl (h _)

theorem PremElemRep_row {r0 : Usize} {f : Elem} (h : ElemRep (.Row r0) f) :
    ∃ r1, f = .row r1 ∧ r0.val = r1 := by
  cases f <;> simp_all [ElemRep, NatRep]

theorem PremTyRep_elem {a : ir.syntax.Elem} {T : Ty} (h : TyRep (.Elem a) T) :
    ∃ f, T = .elem f ∧ ElemRep a f := by
  cases T <;> simp_all [TyRep]

theorem PremTyRep_list {a : ir.syntax.Elem} {T : Ty} (h : TyRep (.List a) T) :
    ∃ f, T = .list f ∧ ElemRep a f := by
  cases T <;> simp_all [TyRep]

theorem PremTyRep_keyed {a : alloc.vec.Vec Usize} {c : alloc.vec.Vec ir.syntax.KeyPart} {T : Ty}
    (h : TyRep (.Keyed a c) T) : ∃ S qs, T = .keyed S qs := by
  cases T <;> simp_all [TyRep]

theorem PremDeclared_spec (hTyWf : Decide.tyWf) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    (d : Usize) (dl : Nat) (ty : ir.syntax.Ty) (expr : Usize) (T : Ty) (e : Expr)
    (hd : NatRep d dl) (hty : TyRep ty T) (he : ExprRep rp.exprs.nodes.val expr.val e) :
    plan.premises.declared_type_ok rp d ty expr ⦃ r =>
      r = true ↔ (T.WF P dl ∧ (∀ r, T ≠ .elem (.row r)) ∧
        ((∀ r, T = .list (.row r) → r = dl ∧ e.IsGiven) ∧
          ∀ (r : Nat) (l : Nat) (fb : Option Expr) (x : Expr), T = .list (.row r) →
            e = .given l fb → fb = some x → ∃ ty', x = .list [] ty')) ⦄ := by
  unfold plan.premises.declared_type_ok
  step with PremSpec_of_decides (hTyWf rp ra P A d ty dl T hI hd hty) as ⟨b, hb⟩
  by_cases hbt : b = true
  · have hwf := hb.mp hbt
    cases ty with
    | Keyed a c =>
      simp [hbt]
      refine spec_mono (PremRowFallback_spec (rp := rp) _ T expr e hty he) ?_
      intro r hr
      rw [hr]
      obtain ⟨S, qs, rfl⟩ := PremTyRep_keyed hty
      simp [hwf]
    | Elem a =>
      obtain ⟨f, rfl, hf⟩ := PremTyRep_elem hty
      cases a <;> cases f <;> simp_all [ElemRep, PremRowFallback_elem]
    | List a =>
      obtain ⟨f, rfl, hf⟩ := PremTyRep_list hty
      cases a with
      | Row r0 =>
        obtain ⟨r1, rfl, hr0⟩ := PremElemRep_row hf
        simp [hbt]
        by_cases hrd : r0 = d
        · subst hrd
          have hr1 : r1 = dl := by rw [← hr0, hd.1]
          obtain ⟨n0, hn0⟩ := PremNode_of_rep he
          simp only [↓reduceIte]
          step with PremIsGiven_spec rp expr n0 hn0 as ⟨bg, hbg⟩
          have hgv : (∃ u f, n0 = ir.program.Node.Given u f) ↔ e.IsGiven := by
            rw [← PremGiven_of_rep he]
            constructor
            · rintro ⟨u, f, rfl⟩; exact ⟨u, f, hn0⟩
            · rintro ⟨u, f, h1⟩; rw [hn0] at h1; exact ⟨u, f, Option.some.inj h1⟩
          by_cases hbgt : bg = true
          · simp only [hbgt, ↓reduceIte]
            refine spec_mono (PremRowFallback_spec (rp := rp) _ (.list (.row r1)) expr e hty he) ?_
            intro r hr
            rw [hr]
            subst hr1
            constructor
            · intro hh; exact ⟨hwf, rfl, hgv.mp (hbg.mp hbgt), fun r l fb x hT => hh r l fb x (by
                simpa using hT)⟩
            · rintro ⟨_, _, _, h4⟩ r l fb x hT; exact h4 r l fb x (by simpa using hT)
          · have hbgf : bg = false := Bool.eq_false_iff.mpr hbgt
            simp only [hbgf, Bool.false_eq_true, ↓reduceIte, spec_ok]
            constructor
            · intro hh; exact absurd hh (by simp)
            · rintro ⟨_, _, h3, _⟩
              exact absurd (hbg.mpr (hgv.mpr h3)) hbgt
        · have hr1 : r1 ≠ dl := by
            intro h; apply hrd; exact UScalar.eq_of_val_eq (by rw [hr0, h, hd.1])
          simp only [hrd, ↓reduceIte, Bool.false_eq_true, Std.bind_ok, spec_ok]
          constructor
          · intro hh; exact absurd hh (by simp)
          · rintro ⟨_, h2, _⟩; exact absurd h2 hr1
      | Boolean | Number | Text | Measure _ | Range _ | Inst _ =>
        cases f <;> simp_all [ElemRep, PremRowFallback_list_other]
  · have hnwf : ¬ T.WF P dl := fun h => hbt (hb.mpr h)
    cases ty with
    | Keyed a c => simp [hbt, hnwf]
    | Elem a => cases a <;> simp [hbt, hnwf]
    | List a => cases a <;> simp [hbt, hnwf]

end Lemma.Link
