module
public import Proofs.Encode.IntakeSite

/-! `Ctx::sealed` against `Evidence.Sealed`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem sealed_loop_spec (label : Usize) (args : alloc.vec.Vec ir.program.Argument) :
    eval.context.Ctx.application_binds_loop label args false 0#usize ⦃ r =>
      r = true ↔ ∃ a ∈ args.val, a.label.val = label.val ⦄ := by
  unfold eval.context.Ctx.application_binds_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => args.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ args.val.length ∧
      (q.1 = true ↔ ∃ a ∈ args.val.take q.2.val, a.label.val = label.val))
  · rintro ⟨fd, j⟩ ⟨hj, hfd⟩
    simp only at hj hfd ⊢
    unfold eval.context.Ctx.application_binds_loop.body
    cases fd with
    | true =>
      simp only [↓reduceIte, spec_ok]
      obtain ⟨a, ha, h⟩ := hfd.mp rfl
      exact ⟨fun _ => ⟨a, List.mem_of_mem_take ha, h⟩, fun _ => trivial⟩
    | false =>
      by_cases hc : j < alloc.vec.Vec.len args
      · have hc' : j.val < args.val.length := by simpa [alloc.vec.Vec.len] using hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        step as ⟨a, ha⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        have htk : args.val.take (j.val + 1) = args.val.take j.val ++ [args.val[j.val]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hc']; rfl
        rw [hj1, htk]
        have hno : ¬ ∃ a ∈ args.val.take j.val, a.label.val = label.val := fun h => by
          have := hfd.mpr h; simp at this
        constructor
        · intro h
          have h' : a.label = label := by simpa using h
          exact ⟨a, by rw [ha]; exact List.mem_append_right _ (List.mem_singleton_self _), by rw [h']⟩
        · rintro ⟨b, hb, hbl⟩
          rcases List.mem_append.mp hb with hb | hb
          · exact absurd ⟨b, hb, hbl⟩ hno
          · have hba : b = a := by rw [ha]; simpa using hb
            subst hba
            simpa using UScalar.eq_of_val_eq hbl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hc' : args.val.length ≤ j.val := by simpa [alloc.vec.Vec.len] using hc
        constructor
        · intro h; simp at h
        · rintro ⟨a, ha, hl⟩
          have ha' : a ∈ args.val.take j.val := by rw [List.take_of_length_le hc']; exact ha
          have := hfd.mpr ⟨a, ha', hl⟩
          simp at this
  · exact ⟨by simp, by simp⟩

theorem argsRep_labels {nodes : List ir.program.Node} {args : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes args ars) (l : Nat) :
    (∃ a ∈ args, a.label.val = l) ↔ l ∈ ars.map Prod.fst := by
  induction args generalizing ars with
  | nil => cases h; simp
  | cons a xs ih =>
    cases h with
    | cons hl he hr =>
      rename_i l0 e0 rest
      simp only [List.mem_cons, List.map_cons, exists_eq_or_imp]
      rw [ih hr]
      rw [hl.1]
      simp [eq_comm]

theorem exprRep_apply_args {nodes : List ir.program.Node} {j f nm : Nat} {args : List (Nat × Expr)}
    (h : ExprRep nodes j (.apply f nm args)) :
    ∃ fr nr ars, nodes[j]? = some (ir.program.Node.Apply fr nr ars) ∧ ArgsRep nodes ars.val args := by
  cases h with
  | apply hn hd hnn ha => exact ⟨_, _, _, hn, ha⟩

/-- `Ctx::application_binds`: the application `n` of the definition `d` binds the member. -/
theorem application_binds_agree (self : eval.context.Ctx) (d n label : Usize)
    {P : Program} {A : Annotations} (hca : CtxAgree self P A) :
    eval.context.Ctx.application_binds self d n label ⦃ r =>
      r = true ↔ ∃ o f args, (Evidence.ofPlan P A).application d.val n.val =
        some (o, .apply f n.val args) ∧ label.val ∈ args.map Prod.fst ⦄ := by
  simp only [eval.context.Ctx.application_binds]
  refine spec_bind (application_agree self d n hca.prog hca.tables hca.shaped hca.wf) ?_
  intro o1 ⟨hn1, hs1⟩
  cases o1 with
  | none =>
    simp only [spec_ok]
    exact ⟨fun h => by simp at h, fun ⟨o', f, args, hap, _⟩ => (hn1 rfl o' _ hap).elim⟩
  | some pr =>
    obtain ⟨o', e⟩ := pr
    obtain ⟨l, x, hx, hev, _⟩ := hs1 o' e rfl
    have hApp := (Evidence.ofPlan_application hca.shaped hca.nodup _ _ _ _).mp hev
    obtain ⟨D, _, r, _, _, o2, _, _, hoe, f, args, rfl⟩ := hApp
    obtain ⟨fr, nr, ars, hnode, hars⟩ := exprRep_apply_args hx
    have hlt2 : e.val < self.program.exprs.nodes.val.length :=
      (List.getElem?_eq_some_iff.mp hnode).1
    simp only []
    step as ⟨nd, hnd⟩
    have : nd = ir.program.Node.Apply fr nr ars := by
      rw [List.getElem?_eq_getElem hlt2] at hnode
      rw [hnd]; exact Option.some.inj hnode
    subst this
    refine spec_mono (sealed_loop_spec label ars) ?_
    intro rr hrr
    rw [hrr, argsRep_labels hars]
    constructor
    · intro hl
      exact ⟨l, f, args, hev, hl⟩
    · rintro ⟨o'', f', args', hap', hl'⟩
      rw [hev] at hap'
      simp only [Option.some.injEq, Prod.mk.injEq, Expr.apply.injEq] at hap'
      obtain ⟨_, _, _, rfl⟩ := hap'
      exact hl'

end Lemma.Link.Encode
