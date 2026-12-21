module
public import Proofs.Plan.TypingMachineOps

/-! The frame of an expression (`Typer::frame`) and the delivery of the type of a part to the
frame that asked for it (`deliver`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

theorem TMKidsPre.nil (P : Program) (Γ : Scope) (e : Expr) : TMKidsPre P Γ e [] := by
  unfold TMKidsPre
  split
  · simp
  · exact Or.inl rfl

/-- The frame of an expression in a scope: no kids yet. -/
theorem tm_frame {rp : ir.program.Program} {P : Program} {D : Nat}
    {scopes : List plan.typing.ScopeNode} (self : plan.typing.Typer) (expr scope : Usize)
    {e : Expr} {bs : List Ty} (he : ExprRep rp.exprs.nodes.val expr.val e)
    (hs : ScopeIdRep scopes scope.val bs) (hparts : e.parts.length ≤ Usize.max) :
    Spec' (plan.typing.Typer.frame self rp expr scope) (fun g =>
      g.expr = expr ∧ g.scope = scope ∧ g.kids.val = [] ∧ g.failed = false ∧
        TMFrame rp P D scopes g e bs) := by
  obtain ⟨n, hn⟩ := he.node
  have hl := he.lt
  unfold plan.typing.Typer.frame
  simp only [alloc.vec.Vec.index_slice_index]
  have hl' : expr.val < rp.exprs.nodes.length := hl
  sstep n' hn'
  have hnn : n' = n := by
    have h1 := List.getElem?_eq_getElem hl
    rw [hn] at h1
    rw [hn']
    exact (Option.some.inj h1).symm
  subst hnn
  have hnl : (nodeParts n').length ≤ Usize.max := by
    have := (he.parts_rep hn).length_eq
    omega
  refine Spec'.bind (frame_arity n' hnl) ?_
  intro v hv
  refine Spec'.of_ok ⟨rfl, rfl, by simp, rfl, ?_⟩
  refine ⟨he, hs, ?_, ⟨n', hn⟩, by simp, fun _ => ⟨[], by simp, TMKidsPre.nil _ _ _⟩⟩
  rw [hv]
  exact (he.parts_rep hn).length_eq

theorem forall₂_tyRep_fun {l : List ir.syntax.Ty} {ks ks' : List Ty}
    (h : List.Forall₂ TyRep l ks) (h' : List.Forall₂ TyRep l ks') : ks = ks' := by
  induction h generalizing ks' with
  | nil => cases h'; rfl
  | cons ha _ ih =>
    cases h' with
    | cons ha' hr' => rw [TMFun.tyRep_fun ha ha', ih hr']

/-- `deliver`: the frame gets the kid, or fails when the part has no type. -/
theorem tm_deliver {rp : ir.program.Program} {P : Program} {D : Nat}
    {scopes : List plan.typing.ScopeNode} (f : plan.typing.Frame) (r : Option ir.syntax.Ty)
    {e e' : Expr} {bs bs' : List Ty} (hwf : ∀ T ∈ bs, Ty.WF P D T)
    (hf : TMFrame rp P D scopes f e bs) (hl : TMLink P D f e bs e' bs')
    (hr : TMRes P ⟨D, bs'⟩ e' r) :
    ∃ f2, directDeliver f r () = ok (.Ok (),f2,()) ∧ TMFrame rp P D scopes f2 e bs ∧
      f2.expr = f.expr ∧ f2.scope = f.scope ∧ f2.parts = f.parts ∧ tmR f2 + 1 ≤ tmR f := by
  have hlt := hf.rep
  have hlt' := TMLink.lt hf hl
  obtain ⟨hnf, ks, hk, hreq⟩ := hl
  obtain ⟨ks', hk', hpre⟩ := hf.kids hnf
  have hks := forall₂_tyRep_fun hk hk'
  subst hks
  have hR : tmR f = f.parts.val + 1 - f.kids.val.length := by
    simp [tmR, hnf]
  cases r with
  | none =>
    refine ⟨{ f with failed := true }, by simp [directDeliver,plan.typing.try_deliver], ?_, rfl, rfl, rfl, ?_⟩
    · refine ⟨hf.rep, hf.scope, hf.parts, hf.node, ?_, by simp⟩
      intro _
      exact TMKidsPre.fail hwf hpre hreq hr
    · simp only [tmR, hnf, Bool.false_eq_true, ↓reduceIte]
      omega
  | some t =>
    obtain ⟨T, hT, hLeast⟩ := hr
    have hroom : f.kids.val.length < Usize.max := by
      have : f.parts.val ≤ Usize.max := by scalar_tac
      omega
    obtain ⟨v, hv, hvv⟩ := Lemma.Proofs.spec_imp_exists (alloc.vec.Vec.push_spec f.kids t hroom)
    refine ⟨{ f with kids := v }, by simp [directDeliver,plan.typing.try_deliver,
      plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,hv,uncurry], ?_, rfl, rfl, rfl, ?_⟩
    · refine ⟨hf.rep, hf.scope, hf.parts, hf.node, by simp [hnf], fun _ => ?_⟩
      refine ⟨ks ++ [T], ?_, TMKidsPre.snoc hpre hreq hLeast⟩
      show List.Forall₂ TyRep v.val _
      rw [hvv]
      exact List.rel_append hk (List.Forall₂.cons hT List.Forall₂.nil)
    · have hv2 : v.val.length = f.kids.val.length + 1 := by rw [hvv]; simp
      simp only [tmR, hnf, Bool.false_eq_true, ↓reduceIte]
      show f.parts.val + 1 - v.val.length + 1 ≤ _
      omega

end Lemma.Link
