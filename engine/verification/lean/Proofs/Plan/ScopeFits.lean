module
public import Proofs.Plan.OccParts
public import Proofs.Plan.ScopeNames

/-! `fits` of `engine/src/core/plan/scope.rs` is `Ann.Fits`. The walk is a queue: it takes the parts of
every expression after it. The queue grows by one item for every node of the tree that the
expression is, and a `Vec` of the Rust holds at most `Usize.max` items, so the statement is for an
expression whose tree has fewer nodes (`scopeA_Cnt`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The number of nodes of the tree of an expression. -/
inductive scopeA_Cnt : Expr → Nat → Prop where
  | mk {e : Expr} {ns : List Nat} (hl : ns.length = e.parts.length)
      (h : ∀ (i : Nat) (h1 : i < e.parts.length) (h2 : i < ns.length),
        scopeA_Cnt e.parts[i] ns[i]) : scopeA_Cnt e (1 + ns.sum)

theorem scopeA_Cnt.pos {e : Expr} {n : Nat} (h : scopeA_Cnt e n) : 1 ≤ n := by
  cases h; omega

theorem scopeA_Cnt.inv {e : Expr} {n : Nat} (h : scopeA_Cnt e n) :
    ∃ ns : List Nat, n = 1 + ns.sum ∧ List.Forall₂ scopeA_Cnt e.parts ns := by
  cases h with
  | mk hl h =>
    rename_i ns
    refine ⟨ns, rfl, ?_⟩
    rw [List.forall₂_iff_get]
    exact ⟨hl.symm, fun i h1 h2 => by simpa using h i h1 h2⟩

/-- The pushes of the parts of an expression and of its evidence, one after the other. -/
theorem scopeA_fits_push {ra : ir.annotations.Annotations} (hw : WfAnnotations ra)
    (ae : plan.AnnRef) (x : Ann) (hx : AnnRefRep ra ae x) (node : ir.program.Node) (parts : alloc.vec.Vec Usize)
    (view : ids parts = nodeParts node)
    (hlen : parts.val.length = x.parts.length)
    (stack : alloc.vec.Vec (Usize × plan.AnnRef)) (i : Usize) (hi : i.val = 0)
    (hcap : stack.val.length + parts.val.length ≤ Usize.max) :
    plan.scope.fits_loop0_loop0 ra stack ae node parts.len i ⦃ r => ∃ ps : List plan.AnnRef,
      List.Forall₂ (AnnRefRep ra) ps x.parts ∧ r.val = stack.val ++ List.zip parts.val ps ⦄ := by
  unfold plan.scope.fits_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × plan.AnnRef) × Usize) =>
      parts.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ parts.val.length ∧
      q.1.val.length + (parts.val.length - q.2.val) = stack.val.length + parts.val.length ∧
      ∃ ps : List plan.AnnRef, ps.length = q.2.val ∧
        List.Forall₂ (AnnRefRep ra) ps (x.parts.take q.2.val) ∧
        q.1.val = stack.val ++ List.zip (parts.val.take q.2.val) ps)
  · rintro ⟨o, j⟩ ⟨hj, hl, ps, hpl, hps, ho⟩
    simp only at hj hl ps hpl hps ho ⊢
    unfold plan.scope.fits_loop0_loop0.body
    split
    · rename_i hc
      have hj' : j.val < parts.val.length := by simpa using hc
      have hp := operand_read view j (List.getElem?_eq_getElem hj')
      rw [hp]
      simp only [bind_ok]
      have hj2 : j.val < x.parts.length := by omega
      obtain ⟨ar, har, hrep⟩ := AnnRefRep.part hw hx j hj2
      rw [har]
      simp only [bind_ok]
      have hol : o.val.length < Usize.max := by omega
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, by simp [ho1]; omega, ⟨ps ++ [ar], ?_, ?_, ?_⟩, by scalar_tac⟩
      · simp [hpl, hj1]
      · rw [hj1, List.take_add_one, List.getElem?_eq_getElem hj2]
        exact List.rel_append hps (List.Forall₂.cons hrep List.Forall₂.nil)
      · rw [ho1, ho, hj1, List.take_add_one, List.getElem?_eq_getElem hj']
        simp only [Option.toList_some]
        rw [List.zip_append (by simp [hpl]; omega)]
        simp
    · rename_i hc
      have h1 : parts.val.length ≤ j.val := by simpa using hc
      have hjn : j.val = parts.val.length := by omega
      simp only [spec_ok]
      refine ⟨ps, ?_, ?_⟩
      · have : x.parts.take j.val = x.parts := List.take_of_length_le (by omega)
        rw [this] at hps; exact hps
      · rw [ho, List.take_of_length_le h1]
  · refine ⟨by simp [hi], by simp [hi], [], by simp [hi], ?_, ?_⟩
    · simp [hi]
    · simp [hi]

theorem scopeA_fits_iff {x : Ann} {e : Expr} :
    Ann.Fits x e ↔ x.parts.length = e.parts.length ∧
      ∀ q ∈ x.parts.zip e.parts, Ann.Fits q.1 q.2 := by
  constructor
  · intro h; cases h with | node hl h => exact ⟨hl, h⟩
  · rintro ⟨hl, h⟩; exact .node hl h

end Lemma.Link
