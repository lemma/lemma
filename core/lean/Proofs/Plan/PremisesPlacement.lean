module
public import Proofs.Plan.PremisesRepFun
public import Proofs.Plan.PremisesGlue

/-! `given_placement_ok`: clause 5 of `Program.MemberOk`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-- A node of the table stands for one expression, and the ids of two expressions are equal
exactly when the expressions are. -/
theorem PremRep_id_iff {nodes : List ir.program.Node} (hW : WfExprs nodes) {i j : Nat}
    {e e' : Expr} (h : ExprRep nodes i e) (h' : ExprRep nodes j e') : i = j ↔ e = e' := by
  constructor
  · rintro rfl
    exact PremRep_functional hW.1 i e e' h h'
  · rintro rfl
    exact hW.2.1 i j e h h'

/-- The node is a `given`. -/
def PremGivenAt (rp : ir.program.Program) (e : Nat) : Prop :=
  ∃ u f, rp.exprs.nodes.val[e]? = some (ir.program.Node.Given u f)

theorem PremGivenLoop_spec (rp : ir.program.Program) (expr : Usize)
    (occ : alloc.vec.Vec plan.occurrences.Occurrence)
    (hocc : ∀ (k : Nat) (o : plan.occurrences.Occurrence), occ.val[k]? = some o → ∃ n, rp.exprs.nodes.val[o.expr.val]? = some n) :
    plan.premises.given_placement_ok_loop rp.exprs rp.definitions rp.measures rp.root expr occ true
      0#usize ⦃ r => r = true ↔ ∀ (k : Nat) (o : plan.occurrences.Occurrence), occ.val[k]? = some o →
        PremGivenAt rp o.expr.val → o.expr = expr ⦄ := by
  unfold plan.premises.given_placement_ok_loop plan.premises.given_placement_ok_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => occ.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ occ.val.length ∧ (q.1 = true ↔ ∀ (k : Nat) (o : plan.occurrences.Occurrence), k < q.2.val →
      occ.val[k]? = some o → PremGivenAt rp o.expr.val → o.expr = expr))
  · rintro ⟨ok1, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    by_cases hok : ok1 = true
    · simp only [hok, ↓reduceIte]
      by_cases hlt : i < alloc.vec.Vec.len occ
      · have hs : i.val < occ.val.length := hlt
        simp only [hlt, ↓reduceIte]
        step as ⟨o, ho⟩
        have hoo : occ.val[i.val]? = some o := by rw [ho, List.getElem?_eq_getElem hs]
        obtain ⟨n, hn⟩ := hocc _ o hoo
        step with PremIsGiven_spec rp o.expr n hn as ⟨b, hb⟩
        have hgiven : b = true ↔ PremGivenAt rp o.expr.val := by
          rw [hb]
          constructor
          · rintro ⟨u, f, rfl⟩; exact ⟨u, f, hn⟩
          · rintro ⟨u, f, h1⟩
            rw [hn] at h1
            exact ⟨u, f, Option.some.inj h1⟩
        have hok' := h.mp hok
        by_cases hbt : b = true
        · simp only [hbt, ↓reduceIte]
          step as ⟨i', hi'⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hi']
          constructor
          · intro hh k o' hk hk' hg
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt' | heq
            · exact hok' k o' hlt' hk' hg
            · subst heq
              rw [hoo] at hk'
              have := Option.some.inj hk'
              subst this
              simpa using hh
          · intro hh
            have := hh i.val o (by omega) hoo (hgiven.mp hbt)
            simpa using this
        · have hbf : b = false := Bool.eq_false_iff.mpr hbt
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          step as ⟨i', hi'⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hi']
          constructor
          · intro _ k o' hk hk' hg
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt' | heq
            · exact hok' k o' hlt' hk' hg
            · subst heq
              rw [hoo] at hk'
              have := Option.some.inj hk'
              subst this
              exact absurd (hgiven.mpr hg) hbt
          · intro _; trivial
      · simp only [hlt, ↓reduceIte, spec_ok]
        have : i.val = occ.val.length := by
          have : ¬ i.val < occ.val.length := hlt
          omega
        constructor
        · intro _ k o hk hk'
          exact h.mp hok k o (by have := (PremIndex_of_getElem? hk).1; omega) hk hk'
        · intro _; trivial
    · have hokf : ok1 = false := Bool.eq_false_iff.mpr hok
      simp only [hokf, Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · intro hh; exact absurd hh (by simp)
      · intro hh
        apply absurd _ hok
        rw [h]
        intro k o hk hk' hg
        exact hh k o hk' hg
  · refine ⟨by simp, by simp, ?_⟩
    simp

theorem PremOcc_iff {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    (hW : WfExprs rp.exprs.nodes.val) {expr : Usize} {e : Expr}
    (he : ExprRep rp.exprs.nodes.val expr.val e)
    {v : List plan.occurrences.Occurrence} {L : List (Expr × Nat × Bool × Ann)}
    (hv : List.Forall₂ (OccurrenceRep rp ra) v L) :
    (∀ (k : Nat) (o : plan.occurrences.Occurrence), v[k]? = some o → PremGivenAt rp o.expr.val →
        o.expr = expr) ↔ ∀ x ∈ L, x.1.IsGiven → x.1 = e := by
  constructor
  · intro h x hx hg
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨o, ho, hor⟩ := PremForall₂_getElem? hv k x hk
    have hrep := hor.1
    have hgv : PremGivenAt rp o.expr.val := (PremGiven_of_rep hrep).mpr hg
    exact (PremRep_id_iff hW hrep he).mp (by rw [h k o ho hgv])
  · intro h k o ho hgv
    obtain ⟨x, hx, hor⟩ := PremForall₂_getElem?' hv k o ho
    have hrep := hor.1
    have hg : x.1.IsGiven := (PremGiven_of_rep hrep).mp hgv
    have := h x (List.mem_of_getElem? hx) hg
    exact UScalar.eq_of_val_eq ((PremRep_id_iff hW hrep he).mpr this)

end Lemma.Link
