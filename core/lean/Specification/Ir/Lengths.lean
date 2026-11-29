module
public import Specification.Ir.Evidence

/-! The lengths (`CORE.md` 6.3): a number for every expression, which no list or table that it is
can exceed. -/

@[expose] public section

namespace Lemma.Ir

/-- A type of a list or a keyed table. -/
def Ty.IsSeq : Ty → Prop
  | .list _ => True
  | .keyed .. => True
  | _ => False

/-- What a request can supply: a type with no instance type, or a list of instances of one
definition (7.2). -/
def Ty.Suppliable : Ty → Prop
  | .elem e => e.NoInstance
  | .list e => e.NoInstance ∨ (∃ d, e = .inst {d}) ∨ ∃ d, e = .row d
  | .keyed .. => False

/-- The totals that an expression must have, by what it is (6.3): at least the frames of its scope
times its length, or at least what its form gives. `F` is the number of frames of its scope, `b`
whether a list operator's body holds it. -/
def Expr.TotalLocal (A : Annotations) (d F : Nat) (b : Bool) (a : Ann) : Expr → Prop
  | e => F * a.length ≤ a.total ∨
    match e with
    | .append _ _ => ∀ x y, a.parts = [x, y] → x.total + y.total ≤ a.total
    | .map .. => ∀ x y, a.parts = [x, y] → x.total ≤ a.total
    | .filter .. => ∀ x y, a.parts = [x, y] → x.total ≤ a.total
    | .sort .. => ∀ x y, a.parts = [x, y] → x.total ≤ a.total
    | .top .. => ∀ x y, a.parts = [x, y] → x.total ≤ a.total
    | .index _ => ∀ x, a.parts = [x] → x.total ≤ a.total
    | .choose .. =>
      ((a.parts.zipIdx.filter fun p => p.2 % 2 = 0).map (·.1.total)).sum ≤ a.total
    | .member l => b = false ∧ (A.member d l).total ≤ a.total
    | _ => False

/-- The lengths by what the expression is. -/
def Expr.LongSelf (P : Program) (A : Annotations) (N d : Nat)
    (bl : List Nat) (a : Ann) : Expr → Prop
  | .list es _ => es.length ≤ a.length
  | .append _ _ => ∀ x y, a.parts = [x, y] → x.length + y.length ≤ a.length
  | .map .. => ∀ x y, a.parts = [x, y] → x.length ≤ a.length
  | .filter .. => ∀ x y, a.parts = [x, y] → x.length ≤ a.length
  | .sort .. => ∀ x y, a.parts = [x, y] → x.length ≤ a.length
  | .top .. => ∀ x y, a.parts = [x, y] → x.length ≤ a.length
  | .index _ => ∀ x, a.parts = [x] → x.length ≤ a.length
  | .choose .. =>
    (∀ x, a.parts[0]? = some x → x.length ≤ a.length) ∧
      ∀ j x, a.parts[2 + 2 * j]? = some x → x.length ≤ a.length
  | .member l => (A.member d l).length ≤ a.length
  | .project _ l s _ => ∀ x ∈ s, (A.member x l).length ≤ a.length
  | .binder k => ∀ n, bl[k]? = some n → n ≤ a.length
  | .apply f _ args =>
    ∀ p ∈ args.zip a.parts, p.2.length ≤ (A.member f p.1.1).length
  | .given l fb =>
    ∀ T, P.memberTy d l = some T → T.IsSeq →
      (∀ x ∈ fb.toList.zip a.parts, x.2.length ≤ a.length) ∧
        (T.Suppliable → N ≤ a.length)
  | _ => True

/-- The lengths that an expression must have, by what it is (6.3), with `N` the greatest number of
rows and elements of a request, in the definition `d`. `bl` has the length of the binders that
stand for a list or a table. `F` is the number of frames of its scope, `b` whether a list
operator's body holds it. -/
def Expr.LongLocal (P : Program) (A : Annotations) (N d F : Nat) (b : Bool)
    (bl : List Nat) (a : Ann) (e : Expr) : Prop :=
  e.TotalLocal A d F b a ∧ e.LongSelf P A N d bl a

/-- The context of the binders for a part of an expression: a list operator's body has a binder
that stands for an element, which is no list. -/
def Expr.ctxAt (bl : List Nat) (_ : Ann) : Expr → Nat → List Nat
  | e, i => if e.bodyOp?.isSome ∧ i = 1 then 0 :: bl else bl

/-- The frames and the body-ness of the part at a position of an expression (6.6): a list operator's
body has as many frames as the operand's total. -/
def Expr.frameAt (F : Nat) (b : Bool) (a : Ann) (e : Expr) (i : Nat) : Nat × Bool :=
  if e.bodyOp?.isSome ∧ i = 1 then
    match a.parts[0]? with
    | some al => (al.total, true)
    | none => (F, b)
  else (F, b)

/-- The evidence is right for the lengths and the totals of the expressions (6.3), in a scope with
`F` frames. -/
inductive Long (P : Program) (A : Annotations) (N d : Nat) :
    Nat → Bool → List Nat → Expr → Ann → Prop where
  | node {F : Nat} {b : Bool} {bl : List Nat} {e : Expr} {a : Ann}
      (hl : a.parts.length = e.parts.length)
      (hloc : e.LongLocal P A N d F b bl a)
      (h : ∀ p ∈ (e.parts.zip a.parts).zipIdx,
        Long P A N d (Expr.frameAt F b a e p.2).1 (Expr.frameAt F b a e p.2).2
          (Expr.ctxAt bl a e p.2) p.1.1 p.1.2) :
      Long P A N d F b bl e a

end Lemma.Ir
