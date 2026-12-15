module
public import Proofs.Plan.TypingMachineBase
public import Proofs.Plan.OccRep
public import Proofs.Plan.TypingRustNeeds
public import Proofs.Plan.TypingFormsParts
public import Proofs.Plan.TypingNarrowSub
public import Proofs.Plan.TypingMachineFun

/-! The invariants of the machine of `Typer::least` (`engine/src/core/plan/typing.rs`): what a frame, the
stack of frames and the tables of the typer stand for, and the measure that goes down. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-- A result of the typer is right for an expression in a scope: the least type, or no type. -/
def TMRes (P : Program) (Γ : Scope) (e : Expr) : Option ir.syntax.Ty → Prop
  | some t => ∃ T, TyRep t T ∧ Typed.Least P Γ e T
  | none => Typing.NoType P Γ e

/-- The kids of a frame are a prefix of the least types of the parts of its expression (of a list
operator with a body: of the operand, and of the body in the scope of its element type). -/
def TMKidsPre (P : Program) (Γ : Scope) (e : Expr) (ks : List Ty) : Prop :=
  match e.bodyOp? with
  | none => ks.length ≤ e.parts.length ∧
      List.Forall₂ (Typed.Least P Γ) (e.parts.take ks.length) ks
  | some (l, b) =>
    ks = [] ∨ (∃ kl, ks = [kl] ∧ Typed.Least P Γ l kl) ∨
    (∃ kl kb E0, ks = [kl, kb] ∧ Typed.Least P Γ l kl ∧
      Typing.listBase P Γ.definition kl = some E0 ∧ Typed.Least P (Γ.push (.elem E0)) b kb)

/-- What a frame stands for: the expression and the scope, its parts, and either that it failed
because its expression has no type, or that its kids are a prefix of the least types of the parts. -/
structure TMFrame (rp : ir.program.Program) (P : Program) (D : Nat)
    (scopes : List plan.typing.ScopeNode) (f : plan.typing.Frame) (e : Expr) (bs : List Ty) :
    Prop where
  rep : ExprRep rp.exprs.nodes.val f.expr.val e
  scope : ScopeIdRep scopes f.scope.val bs
  parts : List.Forall₂ (ExprRep rp.exprs.nodes.val) (ids f.parts) e.parts
  node : ∃ n, rp.exprs.nodes.val[f.expr.val]? = some n ∧ ids f.parts = nodeParts n
  failed : f.failed = true → Typing.NoType P ⟨D, bs⟩ e
  kids : f.failed = false → ∃ ks, List.Forall₂ TyRep f.kids.val ks ∧ TMKidsPre P ⟨D, bs⟩ e ks

/-- The next part that an expression with the kids `ks` needs typed, and the scope it is typed in. -/
def TMReq (P : Program) (Γ : Scope) (e : Expr) (ks : List Ty) (e' : Expr) (Γ' : Scope) : Prop :=
  match e.bodyOp? with
  | none => ks.length < e.parts.length ∧ e.parts[ks.length]? = some e' ∧ Γ' = Γ
  | some (l, b) =>
    (ks = [] ∧ e' = l ∧ Γ' = Γ) ∨
    (∃ kl E0, ks = [kl] ∧ Typing.listBase P Γ.definition kl = some E0 ∧ e' = b ∧
      Γ' = Γ.push (.elem E0))

/-- The frame `f` asks for the type of `e'` in the scope `bs'`. -/
def TMLink (P : Program) (D : Nat) (f : plan.typing.Frame) (e : Expr) (bs : List Ty) (e' : Expr)
    (bs' : List Ty) : Prop :=
  f.failed = false ∧ ∃ ks, List.Forall₂ TyRep f.kids.val ks ∧
    TMReq P ⟨D, bs⟩ e ks e' ⟨D, bs'⟩

/-- The active frames of the stack, the nearest to the top first: the bottom one is the request
(`e0`, `bs0`), and every other asks for the one above it. The top is for `e` in `bs`. -/
inductive TMStack (rp : ir.program.Program) (P : Program) (D : Nat)
    (scopes : List plan.typing.ScopeNode) (e0 : Expr) (bs0 : List Ty) :
    List plan.typing.Frame → Expr → List Ty → Prop where
  | one {f : plan.typing.Frame} (h : TMFrame rp P D scopes f e0 bs0) :
      TMStack rp P D scopes e0 bs0 [f] e0 bs0
  | up {g f : plan.typing.Frame} {rest : List plan.typing.Frame} {e e' : Expr} {bs bs' : List Ty}
      (hg : TMFrame rp P D scopes g e' bs') (hl : TMLink P D f e bs e' bs')
      (hr : TMStack rp P D scopes e0 bs0 (f :: rest) e bs) :
      TMStack rp P D scopes e0 bs0 (g :: f :: rest) e' bs'

/-! ## The measure -/

/-- What a frame still has to do: one if it failed, else its parts without its kids, and one. -/
def tmR (f : plan.typing.Frame) : Nat :=
  if f.failed then 1 else f.parts.val.length + 1 - f.kids.val.length

/-- The base of the weights of the expressions. -/
def tmB : Nat := Usize.max + 3

/-- The weights of the frames that wait for the frame above them. -/
def tmWait : List plan.typing.Frame → Nat
  | [] => 0
  | f :: r => (tmR f - 1) * tmB ^ f.expr.val + tmWait r

/-- The weight of the stack: the top frame counts what it has to do, the others one less. -/
def tmMu : List plan.typing.Frame → Nat
  | [] => 0
  | f :: r => tmR f * tmB ^ f.expr.val + tmWait r

/-! ## The tables of the typer -/

/-- The memo of the typer is right: a row for every node, and an entry of a row is the least type
or no type of the expression of the node, in the scopes that the id of the entry stands for. -/
def TMMemoOk (rp : ir.program.Program) (P : Program) (D : Nat) (self : plan.typing.Typer) :
    Prop :=
  self.memo.val.length = rp.exprs.nodes.val.length ∧
  ∀ (x : Nat) (row : alloc.vec.Vec (Usize × Option ir.syntax.Ty)), self.memo.val[x]? = some row →
    ∀ (s : Usize) (r : Option ir.syntax.Ty), (s, r) ∈ row.val →
      s.val ≤ self.scopes.val.length ∧ (∀ t, r = some t → ∃ T, TyRep t T) ∧
      ∀ e, ExprRep rp.exprs.nodes.val x e → ∀ bs, ScopeIdRep self.scopes.val s.val bs →
        TMRes P ⟨D, bs⟩ e r

/-- The typer is for the definition `D`, its scopes are right, and so is its memo. -/
def TyperOk (rp : ir.program.Program) (P : Program) (D : Nat) (self : plan.typing.Typer) : Prop :=
  NatRep self.definition D ∧ TMScopesOk P D self.scopes.val ∧ TMMemoOk rp P D self

/-- The scopes of a typer only grow. -/
def TMGrow (s s' : List plan.typing.ScopeNode) : Prop := ∃ extra, s' = s ++ extra

theorem TMGrow.refl (s : List plan.typing.ScopeNode) : TMGrow s s := ⟨[], by simp⟩

theorem TMGrow.trans {s s' s'' : List plan.typing.ScopeNode} (h : TMGrow s s') (h' : TMGrow s' s'') :
    TMGrow s s'' := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a ++ b, by simp⟩

/-! ## Frames and stacks under growth of the scopes -/

theorem TMFrame.grow {rp : ir.program.Program} {P : Program} {D : Nat}
    {s s' : List plan.typing.ScopeNode} {f : plan.typing.Frame} {e : Expr} {bs : List Ty}
    (h : TMFrame rp P D s f e bs) (hg : TMGrow s s') : TMFrame rp P D s' f e bs := by
  obtain ⟨extra, rfl⟩ := hg
  exact ⟨h.rep, TMScopeIdRep_append extra h.scope, h.parts, h.node, h.failed, h.kids⟩

theorem TMStack.grow {rp : ir.program.Program} {P : Program} {D : Nat}
    {s s' : List plan.typing.ScopeNode} {e0 : Expr} {bs0 : List Ty}
    {st : List plan.typing.Frame} {e : Expr} {bs : List Ty}
    (h : TMStack rp P D s e0 bs0 st e bs) (hg : TMGrow s s') : TMStack rp P D s' e0 bs0 st e bs := by
  induction h with
  | one h => exact .one (h.grow hg)
  | up hg' hl hr ih => exact .up (hg'.grow hg) hl ih

theorem TMStack.top {rp : ir.program.Program} {P : Program} {D : Nat}
    {s : List plan.typing.ScopeNode} {e0 : Expr} {bs0 : List Ty}
    {f : plan.typing.Frame} {rest : List plan.typing.Frame} {e : Expr} {bs : List Ty}
    (h : TMStack rp P D s e0 bs0 (f :: rest) e bs) : TMFrame rp P D s f e bs := by
  cases h with
  | one h => exact h
  | up hg => exact hg

/-- The top frame is replaced by one for the same expression and scope. -/
theorem TMStack.replace {rp : ir.program.Program} {P : Program} {D : Nat}
    {s : List plan.typing.ScopeNode} {e0 : Expr} {bs0 : List Ty}
    {f f2 : plan.typing.Frame} {rest : List plan.typing.Frame} {e : Expr} {bs : List Ty}
    (h : TMStack rp P D s e0 bs0 (f :: rest) e bs) (h2 : TMFrame rp P D s f2 e bs) :
    TMStack rp P D s e0 bs0 (f2 :: rest) e bs := by
  cases h with
  | one h => exact .one h2
  | up hg hl hr => exact .up h2 hl hr

theorem TMStack.bottom {rp : ir.program.Program} {P : Program} {D : Nat}
    {s : List plan.typing.ScopeNode} {e0 : Expr} {bs0 : List Ty}
    {f : plan.typing.Frame} {e : Expr} {bs : List Ty}
    (h : TMStack rp P D s e0 bs0 [f] e bs) : e = e0 ∧ bs = bs0 := by
  cases h with
  | one h => exact ⟨rfl, rfl⟩

/-! ## Expressions with a body -/

theorem bodyOp_parts {e l b : Expr} (h : e.bodyOp? = some (l, b)) : e.parts = [l, b] := by
  cases e <;> simp only [Expr.bodyOp?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    first
    | (obtain ⟨rfl, rfl⟩ := h; simp [Expr.parts])

theorem TMFrame.kids_le {rp : ir.program.Program} {P : Program} {D : Nat}
    {s : List plan.typing.ScopeNode} {f : plan.typing.Frame} {e : Expr} {bs : List Ty}
    (h : TMFrame rp P D s f e bs) (hf : f.failed = false) :
    f.kids.val.length ≤ f.parts.val.length := by
  have hp : f.parts.val.length = e.parts.length := by
    have := h.parts.length_eq
    simpa [ids] using this
  obtain ⟨ks, hk, hpre⟩ := h.kids hf
  have hl : f.kids.val.length = ks.length := hk.length_eq
  rw [hp, hl]
  unfold TMKidsPre at hpre
  split at hpre
  · exact hpre.1
  · rename_i l b hb
    rw [bodyOp_parts hb]
    rcases hpre with rfl | ⟨kl, rfl, _⟩ | ⟨kl, kb, E0, rfl, _⟩ <;> simp

theorem tmR_pos {rp : ir.program.Program} {P : Program} {D : Nat}
    {s : List plan.typing.ScopeNode} {f : plan.typing.Frame} {e : Expr} {bs : List Ty}
    (h : TMFrame rp P D s f e bs) : 1 ≤ tmR f := by
  unfold tmR
  by_cases hf : f.failed = true
  · simp [hf]
  · have hf' : f.failed = false := by simpa using hf
    have := h.kids_le hf'
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    omega

theorem TMLink.lt {rp : ir.program.Program} {P : Program} {D : Nat}
    {s : List plan.typing.ScopeNode} {f : plan.typing.Frame} {e e' : Expr} {bs bs' : List Ty}
    (hf : TMFrame rp P D s f e bs) (hl : TMLink P D f e bs e' bs') :
    f.kids.val.length < f.parts.val.length := by
  obtain ⟨hnf, ks, hk, hr⟩ := hl
  have hp : f.parts.val.length = e.parts.length := by
    have := hf.parts.length_eq
    simpa [ids] using this
  have hl : f.kids.val.length = ks.length := hk.length_eq
  rw [hp, hl]
  unfold TMReq at hr
  split at hr
  · exact hr.1
  · rename_i l b hb
    rw [bodyOp_parts hb]
    rcases hr with ⟨rfl, _⟩ | ⟨kl, E0, rfl, _⟩ <;> simp

end Lemma.Link
