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

/-- `Ctx::sealed` against `Evidence.Sealed`. -/
theorem sealed_agree {nodes : List ir.program.Node} (self : eval.context.Ctx)
    (heap : eval.heap.Heap) (hw : WfHeap nodes heap) (path label : Usize) (k : Key)
    {P : Program} {A : Annotations} (hca : CtxAgree self P A)
    (hp : PathRep heap path.val k) :
    eval.context.Ctx.sealed self heap path label ⦃ r =>
      r = true ↔ (Evidence.ofPlan P A).Sealed k label.val ⦄ := by
  unfold eval.context.Ctx.sealed
  have hlt := pathRep_lt hp
  step as ⟨c, hc⟩
  have hcell : heap.cells.val[path.val]? = some c := by
    rw [List.getElem?_eq_getElem hlt, hc]
  have hsites := Evidence.ofPlan_sitesRight P A
  cases hp with
  | nil hn =>
    rw [hn] at hcell
    cases hcell
    simp only [spec_ok]
    refine ⟨fun h => by simp at h, ?_⟩
    rintro ⟨q, d, n, f, args, h, _⟩
    simp at h
  | @push i p s kp g hn hpp hs =>
    rw [hn] at hcell
    cases hcell
    cases s with
    | Label l =>
      simp only [spec_ok]
      refine ⟨fun h => by simp at h, ?_⟩
      rintro ⟨q, d, n, f, args, h, _⟩
      have := (List.append_inj' h (by simp)).2
      simp only [List.cons.injEq, and_true] at this
      subst this
      simp [SegRep] at hs
    | Application n2 =>
      have hg : g = Segment.application n2.val := by
        revert hs; cases g <;> simp [SegRep, NatRep]; intro h _; exact h.symm
      subst hg
      simp only []
      refine spec_bind (site_agree self heap hw p kp hca hpp) ?_
      intro o ⟨hn0, hs0⟩
      have hsealed : (Evidence.ofPlan P A).Sealed (kp ++ [Segment.application n2.val])
          label.val → ∃ d, (Evidence.ofPlan P A).site kp = some d ∧ ∃ o' f args,
          (Evidence.ofPlan P A).application d n2.val = some (o', .apply f n2.val args) ∧
          label.val ∈ args.map Prod.fst := by
        intro ⟨q, d, n, f, args, h, hsite, ⟨o', hap⟩, hl⟩
        have := List.append_inj' h (by simp)
        simp only [List.cons.injEq, Segment.application.injEq, and_true] at this
        obtain ⟨rfl, rfl⟩ := this
        exact ⟨d, hsite, o', f, args, hap, hl⟩
      cases o with
      | none =>
        simp only [spec_ok]
        refine ⟨fun h => by simp at h, fun hsl => ?_⟩
        obtain ⟨d, hsite, _⟩ := hsealed hsl
        exact (hn0 rfl d ((hsites kp d).mp hsite)).elim
      | some d =>
        have hsd := (hsites kp d.val).mpr (hs0 d rfl)
        refine spec_mono (application_binds_agree self d n2 label hca) ?_
        intro rr hrr
        rw [hrr]
        constructor
        · rintro ⟨o', f, args, hap, hl⟩
          exact ⟨kp, d.val, n2.val, f, args, rfl, hsd, ⟨o', hap⟩, hl⟩
        · intro hsl
          obtain ⟨d', hsite, o'', f', args', hap', hl'⟩ := hsealed hsl
          have hsd' : (Evidence.ofPlan P A).site kp = some d.val := hsd
          rw [hsite] at hsd'
          obtain rfl := Option.some.inj hsd'
          exact ⟨o'', f', args', hap', hl'⟩
    | Position j =>
      simp only [spec_ok]
      refine ⟨fun h => by simp at h, ?_⟩
      rintro ⟨q, d, n, f, args, h, _⟩
      have := (List.append_inj' h (by simp)).2
      simp only [List.cons.injEq, and_true] at this
      subst this
      simp [SegRep] at hs

end Lemma.Link.Encode
