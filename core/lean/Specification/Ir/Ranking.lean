module
public import Specification.Ir.Evidence

/-! The ranking: that a program has no cycle is shown by a rank and a layer for
every expression, and a rank for every unit. -/

@[expose] public section

namespace Lemma.Ir

/-- The expressions whose ranking has a rule of its own: a name, a binder, a projection, an
application, a unit, `given`, a list operator with a body, and the keyed operations. -/
def Expr.Plain : Expr → Prop
  | .name _ => False
  | .binder _ => False
  | .project .. => False
  | .apply .. => False
  | .unit _ => False
  | .given .. => False
  | .map .. => False
  | .filter .. => False
  | .sort .. => False
  | .find .. => False
  | .any .. => False
  | .all .. => False
  | .sum .. => False
  | .product .. => False
  | .unique _ => False
  | .index _ => False
  | _ => True

/-- An expression of a scope has the evidence as a ranking. The binders in scope are given
the rank and the layer of what they stand for: the list operand of the operator whose body holds
them. -/
inductive Ranked (P : Program) (A : Annotations) :
    Scope → List (Nat × Nat) → Expr → Ann → Prop where
  /-- Every part of an expression is below it. -/
  | plain {Γ : Scope} {ops : List (Nat × Nat)} {e : Expr} {a : Ann} (hp : e.Plain)
      (hl : a.parts.length = e.parts.length)
      (hb : ∀ p ∈ e.parts.zip a.parts, Ann.Below p.2 a)
      (h : ∀ p ∈ e.parts.zip a.parts, Ranked P A Γ ops p.1 p.2) :
      Ranked P A Γ ops e a
  /-- What a name reads in the same instance is below it. -/
  | name {Γ : Scope} {ops : List (Nat × Nat)} {l : Nat} {a : Ann}
      (hp : a.parts = []) (hb : Ann.Below (A.member Γ.definition l) a) :
      Ranked P A Γ ops (.name l) a
  /-- The binder of a list operator is not below the list operand. -/
  | binder {Γ : Scope} {ops : List (Nat × Nat)} {k : Nat} {a : Ann}
      (hp : a.parts = [])
      (h : ∀ r, ops[k]? = some r → ¬ (a.rank < r.1 ∨ (a.rank = r.1 ∧ a.layer < r.2))) :
      Ranked P A Γ ops (.binder k) a
  /-- What a projection reads in another instance has a lower rank, and in a row of the same
  definition a rank that is not higher (recursion over rows). -/
  | project {Γ : Scope} {ops : List (Nat × Nat)} {e : Expr} {l : Nat} {s : Finset Nat} {T : Ty}
      {a al : Ann} (hp : a.parts = [al]) (hb : Ann.Below al a) (hr : Ranked P A Γ ops e al)
      (hd : ∀ d ∈ s, (A.member d l).rank < a.rank ∨
        (Typed P Γ e (.elem (.row d)) ∧ (A.member d l).rank ≤ a.rank)) :
      Ranked P A Γ ops (.project e l s T) a
  /-- The arguments that bind a member are read by it: they have a lower rank. -/
  | apply {Γ : Scope} {ops : List (Nat × Nat)} {f n : Nat} {args : List (Nat × Expr)} {a : Ann}
      (hl : a.parts.length = args.length)
      (hb : ∀ p ∈ args.zip a.parts, Ann.Below p.2 a)
      (hr : ∀ p ∈ args.zip a.parts, Ranked P A Γ ops p.1.2 p.2)
      (hk : ∀ p ∈ args.zip a.parts, p.2.rank < (A.member f p.1.1).rank) :
      Ranked P A Γ ops (.apply f n args) a
  /-- A unit has a lower rank than every expression that reads it. -/
  | unit {Γ : Scope} {ops : List (Nat × Nat)} {fs : List (Expr × Nat × Nat × Int)}
      {ss : List (Finset Nat)} {a : Ann}
      (hl : a.parts.length = fs.length)
      (hb : ∀ p ∈ fs.zip a.parts, Ann.Below p.2 a)
      (hr : ∀ p ∈ fs.zip a.parts, Ranked P A Γ ops p.1.1 p.2)
      (hss : ss.length = fs.length)
      (ht : ∀ p ∈ fs.zip ss, ∃ E, Typed.Least P Γ p.1.1 (.elem E) ∧ E.instDefs = some p.2)
      (hu : ∀ p ∈ fs.zip ss, ∀ d ∈ p.2, A.unitRank d p.1.2.1 p.1.2.2.1 < a.rank) :
      Ranked P A Γ ops (.unit fs) a
  /-- The fallback has a lower rank. -/
  | given {Γ : Scope} {ops : List (Nat × Nat)} {l : Nat} {fb : Option Expr} {T : Ty} {a : Ann}
      (hT : P.memberTy Γ.definition l = some T)
      (hl : a.parts.length = fb.toList.length)
      (hfb : ∀ p ∈ fb.toList.zip a.parts, p.2.rank < a.rank)
      (hfr : ∀ p ∈ fb.toList.zip a.parts, Ranked P A Γ ops p.1 p.2) :
      Ranked P A Γ ops (.given l fb) a
  /-- The operand and the body of a list operator are below it; the body is ranked in the scope of
  an element, with its binder given the rank and the layer of the operand. -/
  | body {Γ : Scope} {ops : List (Nat × Nat)} {e l b : Expr} {E : Elem} {a al ab : Ann}
      (ho : e.bodyOp? = some (l, b)) (hp : a.parts = [al, ab])
      (hbl : Ann.Below al a) (hbb : Ann.Below ab a)
      (hl : Ranked P A Γ ops l al) (hT : Typed P Γ l (.list E)) {T₀ : Ty}
      (hty : Typed P (Γ.push (.elem E)) b T₀)
      (hb : Ranked P A (Γ.push (.elem E)) ((al.rank, al.layer) :: ops) b ab) :
      Ranked P A Γ ops e a
  /-- The keys of the definitions of the elements are read: they have a lower rank. -/
  | keyed {Γ : Scope} {ops : List (Nat × Nat)} {e x : Expr} {E : Elem} {s : Finset Nat}
      {a al : Ann} (hx : e = .unique x ∨ e = .index x) (hp : a.parts = [al])
      (hb : Ann.Below al a) (hr : Ranked P A Γ ops x al)
      (hT : Typed.LeastElem P Γ x E) (hs : E.instDefs = some s)
      (hk : ∀ d ∈ s, ∀ D, P.definitions[d]? = some D → ∀ k ∈ D.key,
        (A.member d k).rank < a.rank) :
      Ranked P A Γ ops e a

end Lemma.Ir
