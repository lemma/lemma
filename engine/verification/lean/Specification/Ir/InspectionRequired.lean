module
public import Specification.Ir.Query

@[expose] public section

namespace Lemma.Ir

/-- Inputs whose absence forces a present source whenever the place
is read. Unlike ordinary mandatory inputs, an unconditional violation
does not by itself require any input to settle. -/
inductive InspectionRequired (P : Program) : Place → Key → Prop where
  | given {Φ : Frame} {l : Nat} (free : Φ.instance.argument l = none) :
      InspectionRequired P ⟨Φ,.given l none⟩ (Φ.keyOf l)
  | name {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl} {k : Key}
      (definition : P.definitions[Φ.instance.definition]? = some D)
      (member : D.member l = some m)
      (operand : InspectionRequired P ⟨Φ.instance.frame l,m.expr⟩ k) :
      InspectionRequired P ⟨Φ,.name l⟩ k
  | strict {Φ : Frame} {e x : Expr} {k : Key} (part : x ∈ e.strictParts)
      (operand : InspectionRequired P ⟨Φ,x⟩ k) : InspectionRequired P ⟨Φ,e⟩ k
  | stated {Φ : Frame} {args : List Expr} {goal : Nat} {ty : Ty} {x : Expr} {k : Key}
      (part : x ∈ args) (operand : InspectionRequired P ⟨Φ,x⟩ k) :
      InspectionRequired P ⟨Φ,.violate goal args ty⟩ k
  | inspect {Φ : Frame} {x : Expr} {k : Key} (operand : InspectionRequired P ⟨Φ,x⟩ k) :
      InspectionRequired P ⟨Φ,.isVeto x⟩ k
  | bound {Φ Ψ : Frame} {l : Nat} {fb : Option Expr} {x : Expr} {k : Key}
      (binding : Φ.instance.argument l = some (.pending x Ψ))
      (operand : InspectionRequired P ⟨Ψ,x⟩ k) : InspectionRequired P ⟨Φ,.given l fb⟩ k
  | binder {Φ Ψ : Frame} {i : Nat} {x : Expr} {k : Key}
      (binding : Φ.binders[i]? = some (.pending x Ψ))
      (operand : InspectionRequired P ⟨Ψ,x⟩ k) : InspectionRequired P ⟨Φ,.binder i⟩ k

end Lemma.Ir
