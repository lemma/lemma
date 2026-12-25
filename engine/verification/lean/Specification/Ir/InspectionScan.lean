module
public import Specification.Ir.InspectionRequired

@[expose] public section

namespace Lemma.Ir.InspectionScan

/-- Edges traversed to settle inspection. A stated violation still reads
its arguments. A selected branch or a projected member can depend on
values, so only unconditional operands participate here. -/
inductive Edge (P : Program) : Place → Place → Prop where
  | name {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl}
      (definition : P.definitions[Φ.instance.definition]? = some D)
      (member : D.member l = some m) :
      Edge P ⟨Φ,.name l⟩ ⟨Φ.instance.frame l,m.expr⟩
  | strict {Φ : Frame} {e x : Expr} (part : x ∈ e.strictParts) :
      Edge P ⟨Φ,e⟩ ⟨Φ,x⟩
  | stated {Φ : Frame} {args : List Expr} {goal : Nat} {ty : Ty} {x : Expr}
      (part : x ∈ args) : Edge P ⟨Φ,.violate goal args ty⟩ ⟨Φ,x⟩
  | inspect {Φ : Frame} {x : Expr} : Edge P ⟨Φ,.isVeto x⟩ ⟨Φ,x⟩
  | bound {Φ Ψ : Frame} {l : Nat} {fb : Option Expr} {x : Expr}
      (binding : Φ.instance.argument l = some (.pending x Ψ)) :
      Edge P ⟨Φ,.given l fb⟩ ⟨Ψ,x⟩
  | binder {Φ Ψ : Frame} {i : Nat} {x : Expr}
      (binding : Φ.binders[i]? = some (.pending x Ψ)) :
      Edge P ⟨Φ,.binder i⟩ ⟨Ψ,x⟩

def Leaf (π : Place) (k : Key) : Prop :=
  ∃ l, π.expr = .given l none ∧ π.frame.instance.argument l = none ∧ π.frame.keyOf l = k

structure State where
  waiting : Set Place
  keys : Set Key

/-- Visit a marked memo entry once, after all of its dependants.
Shared operands receive a single mark regardless of their fan-in. -/
def visit (P : Program) (e : Entry) (s : State) : State :=
  ⟨{ρ | (ρ ∈ s.waiting ∧ ρ ≠ e.place) ∨ e.place ∈ s.waiting ∧ Edge P e.place ρ},
    {k | k ∈ s.keys ∨ e.place ∈ s.waiting ∧ Leaf e.place k}⟩

def run (P : Program) (es : List Entry) (π : Place) : State :=
  es.foldr (visit P) ⟨{π},∅⟩

end Lemma.Ir.InspectionScan

namespace Lemma.Ir

/-- The surface negative comparison is a Boolean negation of the same
inspection. It cannot settle while the inspection has a missing cause. -/
def negativeProbe : Op → List Expr → Bool
  | .not, [.isVeto _] => true
  | _, _ => false

/-- At an inspection the answer has to settle the operand, even when it
cannot give a value. Other roots use the accepting world's ordinary set. -/
def ReportedRequired (c : Ctx) (A : Annotations) (π : Place) (k : Key) : Prop :=
  match π.expr with
  | .isVeto x => InspectionRequired c.prog ⟨π.frame,x⟩ k
  | .prim op args =>
    if negativeProbe op args then InspectionRequired c.prog π k else RequiredByForm c A π k
  | _ => RequiredByForm c A π k

end Lemma.Ir
