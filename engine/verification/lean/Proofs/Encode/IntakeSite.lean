module
public import Proofs.Encode.IntakePaths
public import Proofs.Heap.Intern
public import Proofs.Heap.Parts
public import Proofs.Encode.IntakeRun

/-! `Ctx::site` against the instance sites of the evidence of the plan. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- What the lookups of a context need: it stands for the program, its tables agree with the program
and the annotations, and the program is planned. -/
structure CtxAgree (ctx : eval.context.Ctx) (P : Program) (A : Annotations) : Prop where
  prog : ProgramRep ctx.program P
  tables : TablesRep ctx.program ctx.annotations ctx.tables
  shaped : Shaped P A
  nodup : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → (D.names A d).Nodup
  wf : TableSpec.PartsBelow ctx.program.exprs.nodes.val

/-- `Ctx::row_site`: the definition of the rows of a supplied list member, or none when the
member is no such list. -/
theorem row_site_agree {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (hca : CtxAgree ctx P A) (d1 l : Usize) :
    eval.context.Ctx.row_site ctx d1 l ⦃ r =>
      (r = none → ∀ f D m, P.definitions[d1.val]? = some D → D.member l.val = some m →
        m.expr.IsGiven → (m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) → False) ∧
      (∀ f, r = some f → ∃ D md, P.definitions[d1.val]? = some D ∧ D.member l.val = some md ∧
        md.expr.IsGiven ∧ (md.ty = .list (.inst {f.val}) ∨ md.ty = .list (.row f.val))) ⦄ := by
  unfold eval.context.Ctx.row_site
  refine spec_bind (given_member hca.prog hca.tables d1 l) ?_
  intro o ho
  cases hDl : P.definitions[d1.val]? with
  | none =>
    rw [hDl] at ho
    simp only at ho
    subst ho
    simp only [spec_ok]
    exact ⟨fun _ f D m h1 => (by cases h1), fun f h => (by simp at h)⟩
  | some D =>
    rw [hDl] at ho
    simp only at ho
    cases hmm : D.member l.val with
    | none =>
      rw [hmm] at ho
      simp only at ho
      subst ho
      simp only [spec_ok]
      exact ⟨fun _ f D' m h1 h2 => (by cases h1; rw [hmm] at h2; cases h2),
        fun f h => (by simp at h)⟩
    | some md =>
      rw [hmm] at ho
      simp only at ho
      obtain ⟨m, rfl, hmr⟩ := ho
      refine spec_bind (is_given_agree _ m md hmr) ?_
      intro b hb
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        refine spec_mono (row_definition_agree m.ty md.ty hmr.2.1) ?_
        rintro o1 ⟨hn1, hs1'⟩
        refine ⟨fun h f D' m' h1 h2 _ h4 => ?_, fun f h => ?_⟩
        · cases h1; rw [hmm] at h2; cases h2
          exact hn1 h f h4
        · exact ⟨D, md, rfl, hmm, hb.mp hbt, hs1' f h⟩
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨fun _ f D' m' h1 h2 h3 _ => ?_, fun f h => (by simp at h)⟩
        cases h1; rw [hmm] at h2; cases h2
        exact hbt (hb.mpr h3)

end Lemma.Link.Encode
