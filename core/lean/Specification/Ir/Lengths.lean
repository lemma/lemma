module
public import Specification.Ir.Evidence

/-! The lengths (`CORE.md` 6.3): a number for every expression, which no list or table that it is
can exceed. -/

@[expose] public section

namespace Lemma.Ir

open Classical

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

/-! ## The roots of a definition

The expressions that a definition has: the expression of each member, and the size of each unit of
each table. The evidence of each is a tree of its own. -/

/-- A root expression of a definition with its evidence, and the member it is the expression of
(none for the size of a unit). -/
def Definition.rootsOf (A : Annotations) (d : Nat) (D : Definition) :
    List (Option Nat × Expr × Ann) :=
  D.members.map (fun m => (some m.label, m.expr, A.member d m.label)) ++
    D.tables.flatMap fun t => t.rows.map fun r => (none, r.size, A.size d t.measure r.name)

/-- A root expression of a definition with its evidence. -/
def Definition.roots (A : Annotations) (d : Nat) (D : Definition) : List (Expr × Ann) :=
  (D.rootsOf A d).map fun r => r.2

/-- Every occurrence in a definition with the number of frames `F` of its scope. -/
noncomputable def Definition.occs (A : Annotations) (d : Nat) (D : Definition) (F : Nat) :
    List (Expr × Nat × Bool × Ann) :=
  (D.roots A d).flatMap fun r => Expr.occ F r.2 r.1

/-- The names of the applications in a definition, one for each occurrence. -/
noncomputable def Definition.names (A : Annotations) (d : Nat) (D : Definition) : List Nat :=
  (D.occs A d 0).filterMap fun o =>
    match o.1 with
    | .apply _ n _ => some n
    | _ => none

/-- An application that binds every member with a `given` of its definition (6.1). -/
def Program.Closed (P : Program) (f : Nat) (args : List (Nat × Expr)) : Prop :=
  ∀ D, P.definitions[f]? = some D → ∀ m ∈ D.members, m.expr.IsGiven → m.label ∈ args.map Prod.fst

/-- The applications in the expressions of a program: the definition they occur in, the definition
applied, the arguments, whether the occurrence is in the body of a list operator, and its evidence. -/
noncomputable def Program.applications (P : Program) (A : Annotations) :
    List (Nat × Nat × List (Nat × Expr) × Bool × Ann) :=
  (P.definitions.zipIdx).flatMap fun p =>
    (p.1.occs A p.2 0).filterMap fun o =>
      match o.1 with
      | .apply f _ args => some (p.2, f, args, o.2.2.1, o.2.2.2)
      | _ => none

/-- The totals of the lists that bind a member of a definition (6.3): the totals of the arguments of
the applications of the definition that bind it. -/
noncomputable def Program.argTotal (P : Program) (A : Annotations) (d l : Nat) : Nat :=
  (((P.applications A).filter fun a => a.2.1 = d).map fun a =>
    (((a.2.2.1.zip a.2.2.2.2.parts).filter fun p => p.1.1 = l).map (·.2.total)).sum).sum

/-- The totals that an expression must have, by what it is (6.3): at least the frames of its scope
times its length, or at least what its form gives. `F` is the number of frames of its scope, `b`
whether a list operator's body holds it. The total of a `given` of a list type that its form gives is
that of its fallback, of the arguments that bind it and `N` when a request can supply it. -/
def Expr.TotalLocal (P : Program) (A : Annotations) (N d F : Nat) (b : Bool) (a : Ann) : Expr → Prop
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
    | .given l fb =>
      ∃ T, P.memberTy d l = some T ∧ T.IsSeq ∧
        P.argTotal A d l + ((fb.toList.zip a.parts).map (·.2.total)).sum +
          (if T.Suppliable then N else 0) ≤ a.total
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
  e.TotalLocal P A N d F b a ∧ e.LongSelf P A N d bl a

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
