module
public import Proofs.Encode.IntakeLink
public import Proofs.EvidenceOfPlan
public import Proofs.Steps.GivenContext

/-! The lookups of the context (`application`, `applied_definition`, `is_given`, `member`) against
the Lean evidence of the plan. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem forall₂_getElem?' {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (i : Nat) :
    match l₁[i]?, l₂[i]? with
    | none, none => True
    | some x, some y => R x y
    | _, _ => False := given_forall₂_getElem? h i

/-- `Ctx::application` against the evidence of the plan. -/
theorem application_agree (self : eval.context.Ctx) (d nm : Usize) {P : Program}
    {A : Annotations} (hprog : ProgramRep self.program P)
    (hp : PartsEarlier self.program.exprs.nodes.val)
    (hr : RootsOk self.program.exprs.nodes.val self.program.definitions.val)
    (hsh : Shaped P A)
    (hnd : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → (D.names A d).Nodup) :
    eval.context.Ctx.application self d nm ⦃ r =>
      (r = none → ∀ l x, (Evidence.ofPlan P A).application d.val nm.val ≠ some (l, x)) ∧
      (∀ o e, r = some (o, e) → ∃ l x, ExprRep self.program.exprs.nodes.val e.val x ∧
        (Evidence.ofPlan P A).application d.val nm.val = some (l, x) ∧ o.map (·.val) = l) ⦄ := by
  refine spec_mono (application_spec self d nm hp hr) ?_
  intro r hr'
  have h1 := forall₂_getElem?' hprog.1 d.val
  cases hD : self.program.definitions.val[d.val]? with
  | none =>
    rw [hD] at hr' h1
    cases hP : P.definitions[d.val]? with
    | none =>
      refine ⟨fun _ l x hx => ?_, fun o e h => by simp [hr'] at h⟩
      rw [Evidence.ofPlan_application hnd] at hx
      obtain ⟨D, hD', _⟩ := hx
      rw [hP] at hD'; simp at hD'
    | some Dl => rw [hP] at h1; simp at h1
  | some D =>
    rw [hD] at hr' h1
    cases hP : P.definitions[d.val]? with
    | none => rw [hP] at h1; simp at h1
    | some Dl =>
      rw [hP] at h1
      obtain ⟨hn, hf⟩ := hr'
      have hfit : ∀ r ∈ Dl.roots A d.val, Ann.Fits r.2 r.1 := hsh d.val Dl hP
      refine ⟨fun h l x hx => ?_, fun o e h => ?_⟩
      · rw [Evidence.ofPlan_application hnd] at hx
        obtain ⟨hm, ht⟩ := hn h
        exact noApp_lean h1 hP hfit hm ht l x hx
      · obtain ⟨l, x, hx, hApp, hl⟩ := appFound_lean h1 hP hfit (hf o e h)
        exact ⟨l, x, hx, (Evidence.ofPlan_application hnd _ _ _ _).mpr hApp, hl⟩

theorem exprRep_apply_node {nodes : List ir.program.Node} {j f nm : Nat} {args : List (Nat × Expr)}
    (h : ExprRep nodes j (.apply f nm args)) :
    ∃ fr nr ars, nodes[j]? = some (ir.program.Node.Apply fr nr ars) ∧ fr.val = f ∧ nr.val = nm := by
  cases h with
  | apply hn hd hnn ha => exact ⟨_, _, _, hn, hd.1, hnn.1⟩

/-- `applied_definition` against the evidence of the plan. -/
theorem applied_definition_agree (self : eval.context.Ctx) (d nm : Usize) {P : Program}
    {A : Annotations} (hprog : ProgramRep self.program P)
    (hp : PartsEarlier self.program.exprs.nodes.val)
    (hr : RootsOk self.program.exprs.nodes.val self.program.definitions.val)
    (hsh : Shaped P A)
    (hnd : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → (D.names A d).Nodup) :
    eval.context.Ctx.applied_definition self d nm ⦃ r =>
      (r = none → ∀ l x, (Evidence.ofPlan P A).application d.val nm.val ≠ some (l, x)) ∧
      (∀ f, r = some f → ∃ l args,
        (Evidence.ofPlan P A).application d.val nm.val = some (l, .apply f.val nm.val args)) ⦄ := by
  unfold eval.context.Ctx.applied_definition
  refine spec_bind (application_agree self d nm hprog hp hr hsh hnd) ?_
  intro o ⟨hn, hs⟩
  cases o with
  | none => simpa using hn rfl
  | some p =>
    obtain ⟨o', e⟩ := p
    obtain ⟨l, x, hx, hev, _⟩ := hs o' e rfl
    have hApp := (Evidence.ofPlan_application hnd _ _ _ _).mp hev
    obtain ⟨D, _, r, _, _, o2, _, _, hoe, f, args, rfl⟩ := hApp
    obtain ⟨fr, nr, ars, hnode, hfr, hnr⟩ := exprRep_apply_node hx
    have hlt : e.val < self.program.exprs.nodes.val.length := (List.getElem?_eq_some_iff.mp hnode).1
    step as ⟨nd, hnd'⟩
    have : nd = ir.program.Node.Apply fr nr ars := by
      rw [List.getElem?_eq_getElem hlt] at hnode
      rw [hnd']; exact Option.some.inj hnode
    subst this
    simp only [spec_ok]
    refine ⟨fun h => by simp at h, fun f' hf' => ?_⟩
    simp at hf'
    subst hf'
    exact ⟨l, args, by rw [hev, hfr]⟩

theorem is_given_agree (self : eval.context.Ctx) (m : ir.program.Member) (dm : MemberDecl)
    (hm : MemberRep self.program.exprs.nodes.val m dm) :
    eval.context.Ctx.is_given self m ⦃ r => r = true ↔ dm.expr.IsGiven ⦄ := by
  obtain ⟨_, _, _, hex⟩ := hm
  generalize dm.expr = ex at hex ⊢
  unfold eval.context.Ctx.is_given
  have hlt : m.expr.val < self.program.exprs.nodes.val.length := by
    cases hex <;> rename_i hn <;> exact (List.getElem?_eq_some_iff.mp hn).1
  step as ⟨nd, hnd⟩
  have hnode : self.program.exprs.nodes.val[m.expr.val]? = some nd := by
    rw [List.getElem?_eq_getElem hlt, hnd]
  cases hex <;> rename_i hn <;> rw [hn] at hnode <;> cases hnode <;> simp [Expr.IsGiven]

theorem no_instance_agree (e : ir.syntax.Elem) (E : Elem) (h : ElemRep e E) :
    eval.given.no_instance e ⦃ r => r = true ↔ E.NoInstance ⦄ := by
  cases e <;> cases E <;> simp_all [ElemRep, eval.given.no_instance, Elem.NoInstance]

theorem set_len_one {v : alloc.vec.Vec Usize} {s : Finset Nat} (h : SetRep v s) :
    v.val.length = 1 ↔ ∃ d, s = {d} := by
  obtain ⟨hpw, _, hs⟩ := h
  constructor
  · intro h1
    match hv : v.val, h1 with
    | [x], _ => exact ⟨x.val, by rw [hs]; simp [ids, hv]⟩
  · rintro ⟨d, hd⟩
    rw [hs] at hd
    have : (ids v).toFinset.card = 1 := by rw [hd]; simp
    have hnd : (ids v).Nodup := hpw.imp (fun h => ne_of_lt h)
    rw [List.toFinset_card_of_nodup hnd] at this
    simpa [ids] using this

theorem set_eq_singleton {v : alloc.vec.Vec Usize} {s : Finset Nat} (h : SetRep v s)
    (hl : v.val.length = 1) : ∃ x : Usize, v.val = [x] ∧ s = {x.val} := by
  obtain ⟨_, _, hs⟩ := h
  match hv : v.val, hl with
  | [x], _ => exact ⟨x, rfl, by rw [hs]; simp [ids, hv]⟩

theorem suppliable_agree (ty : ir.syntax.Ty) (T : Ty) (h : TyRep ty T) :
    eval.intake.suppliable ty ⦃ r => r = true ↔ T.Suppliable ⦄ := by
  cases ty with
  | Elem e =>
    cases T with
    | elem E =>
      unfold eval.intake.suppliable
      exact no_instance_agree e E h
    | list _ => exact absurd h (by simp [TyRep])
    | keyed _ _ => exact absurd h (by simp [TyRep])
  | List e =>
    cases T with
    | list E =>
      unfold eval.intake.suppliable
      refine spec_bind (no_instance_agree e E h) ?_
      intro b hb
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte, spec_ok]
        simp [Ty.Suppliable, hb.mp hbt]
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
        have hni : ¬ E.NoInstance := fun h' => hbt (hb.mpr h')
        have h' : ElemRep e E := h
        cases e <;> cases E <;> simp only [ElemRep] at h' <;> simp [Elem.NoInstance] at hni
        · rename_i ds s
          simp only [Ty.Suppliable, Elem.NoInstance, false_or]
          have hl := set_len_one h'
          simp only [spec_ok, Elem.inst.injEq, reduceCtorEq, exists_false, or_false, decide_eq_true_eq]
          have hlen : ds.len = 1#usize ↔ ds.val.length = 1 := by
            constructor
            · intro h1; have := congrArg UScalar.val h1; simpa [alloc.vec.Vec.len] using this
            · intro h1; apply UScalar.eq_of_val_eq; simpa [alloc.vec.Vec.len] using h1
          rw [hlen]; exact hl
        · simp [Ty.Suppliable]
    | elem _ => exact absurd h (by simp [TyRep])
    | keyed _ _ => exact absurd h (by simp [TyRep])
  | Keyed ds ps =>
    cases T with
    | keyed s qs => simp [eval.intake.suppliable, Ty.Suppliable, spec_ok]
    | elem _ => exact absurd h (by simp [TyRep])
    | list _ => exact absurd h (by simp [TyRep])

theorem row_definition_agree (ty : ir.syntax.Ty) (T : Ty) (h : TyRep ty T) :
    eval.context.Ctx.row_definition ty ⦃ r =>
      (r = none → ∀ f : Nat, ¬ (T = .list (.inst {f}) ∨ T = .list (.row f))) ∧
      (∀ f, r = some f → T = .list (.inst {f.val}) ∨ T = .list (.row f.val)) ⦄ := by
  cases ty with
  | Elem e =>
    cases T <;> simp_all [TyRep, eval.context.Ctx.row_definition]
  | List e =>
    cases T with
    | list E =>
      have h' : ElemRep e E := h
      cases e <;> cases E <;> simp only [ElemRep] at h' <;>
        simp [eval.context.Ctx.row_definition, spec_ok]
      · rename_i ds s
        have hl := set_len_one h'
        by_cases h1 : ds.val.length = 1
        · have hc : Usize.ofNatCore ds.val.length (by have := ds.property; scalar_tac) = 1#usize := by
            apply UScalar.eq_of_val_eq; simp [h1]
          simp only [hc, ↓reduceIte]
          obtain ⟨x, hx, hs⟩ := set_eq_singleton h' h1
          have hi : (ds.index_usize 0#usize) = ok x := by
            simp [alloc.vec.Vec.index_usize, hx]
          rw [hi]
          simp only [Std.bind_ok, spec_ok]
          exact ⟨fun h => by simp at h, fun f hf => by simp at hf; subst hf; exact hs⟩
        · have hc : ¬ Usize.ofNatCore ds.val.length (by have := ds.property; scalar_tac) = 1#usize := by
            intro h2; apply h1; have := congrArg UScalar.val h2; simpa using this
          simp only [hc, ↓reduceIte]
          simp only [spec_ok]
          refine ⟨fun _ f hf => ?_, fun f hf => by simp at hf⟩
          exact h1 (hl.mpr ⟨f, hf⟩)
      · rename_i f f'
        exact h'.1.symm
    | elem _ => exact absurd h (by simp [TyRep])
    | keyed _ _ => exact absurd h (by simp [TyRep])
  | Keyed ds ps =>
    cases T <;> simp_all [TyRep, eval.context.Ctx.row_definition]

end Lemma.Link.Encode
