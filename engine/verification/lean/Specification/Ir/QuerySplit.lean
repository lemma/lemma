module
public import Specification.Ir.Query
public import Specification.Ir.InspectionRequired

@[expose] public section

namespace Lemma.Ir

/-- An absent place differs from a place with a pending violation.
A value of a non-Boolean operand can also settle a veto inspection. -/
inductive GuardResult where
  | absent
  | decision (b : Bool)
  | otherValue
  | finalViolation
  | pending
deriving DecidableEq

def GuardResult.classify : Option Outcome → GuardResult
  | none => .absent
  | some (.val (.bool b)) => .decision b
  | some (.val _) => .otherValue
  | some (.violation sources _) =>
      if sources.all Source.IsFinal then .finalViolation else .pending

/-- A condition refers to a concrete frame, with its path, positions
and bindings. The partition is taken at the successful completion.
The earlier request exposing a missing guard may still be undecided. -/
def GuardResult.atRequest (g : Place) (w : Ctx) (result : GuardResult) : Prop :=
  ∃ es, TotalLaw w es ∧ classify (Memo.ofEntries es g) = result

/-- Results of independent restrictions, one per condition. Include
the unrestricted bound even if there are no repeated conditions. -/
structure QuerySplit where
  conditions : Set Place
  needed : Place → GuardResult → Key → Prop
  required : Place → GuardResult → Key → Prop

def QuerySplit.needs (s : QuerySplit) (base : Key → Prop) (k : Key) : Prop :=
  base k ∧ ∀ g ∈ s.conditions, ∃ result, s.needed g result k

def QuerySplit.requires (s : QuerySplit) (base : Key → Prop) (k : Key) : Prop :=
  base k ∨ ∃ g ∈ s.conditions, ∀ result, s.required g result k

/-- The witness obligation on one restriction. It suffices to cover
the sources of an earlier request with a compatible successful completion.
A probe observes the comparison at both ends of this interval. -/
def QuerySplit.Covers (s : QuerySplit) (observe : Outcome → Outcome)
    (c : Ctx) (A : Annotations) (π : Place) : Prop :=
  ∀ g ∈ s.conditions, ∀ result r t, Extends c r → Extends r t →
    SuccessfulAfter observe r A π t → GuardResult.atRequest g t result →
    ∀ k, r.req k = none →
      InputFor (fun o => ∃ src ∈ (observe o).sources,
        src.requirement = .present ∧ src.keyOf = some k) r A π r →
      s.needed g result k

/-- Each mandatory conclusion is checked over all accepted successful
requests of that result, independently of the current partial request. -/
def QuerySplit.Unavoidable (s : QuerySplit) (observe : Outcome → Outcome)
    (c : Ctx) (A : Annotations) (π : Place) : Prop :=
  ∀ g ∈ s.conditions, ∀ result k, s.required g result k →
    RequiredInput (fun t => SuccessfulAfter observe c A π t ∧
      GuardResult.atRequest g t result) k

/-- A read of the condition on the right forces the place on the
left with exactly the same outcome. Follow declared names and actual
pending bindings only. A matching row definition alone is insufficient. -/
inductive ConditionAt (P : Program) (g : Place) : Place → Prop where
  | here : ConditionAt P g g
  | name {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl}
      (definition : P.definitions[Φ.instance.definition]? = some D)
      (member : D.member l = some m)
      (body : ConditionAt P g ⟨Φ.instance.frame l,m.expr⟩) :
      ConditionAt P g ⟨Φ,.name l⟩
  | argument {Φ : Frame} {l fb e Ψ}
      (binding : Φ.instance.argument l = some (.pending e Ψ))
      (argument : ConditionAt P g ⟨Ψ,e⟩) : ConditionAt P g ⟨Φ,.given l fb⟩
  | binder {Φ : Frame} {i : Nat} {e Ψ}
      (binding : Φ.binders[i]? = some (.pending e Ψ))
      (element : ConditionAt P g ⟨Ψ,e⟩) : ConditionAt P g ⟨Φ,.binder i⟩

/-- Propagate mandatory operands under one fixed condition. If the
condition failed or was absent, a successful evaluation cannot have
read it as the first guard. Both Boolean premises are then vacuous. -/
inductive SplitRequired (c : Ctx) (A : Annotations) (g : Place) (r : GuardResult) :
    Place → Key → Prop where
  | base {π k} (h : RequiredByForm c A π k) : SplitRequired c A g r π k
  | strict {Φ e p k} (part : p ∈ Expr.strictParts e)
      (h : SplitRequired c A g r ⟨Φ,p⟩ k) : SplitRequired c A g r ⟨Φ,e⟩ k
  | name {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl} {k : Key}
      (definition : c.prog.definitions[Φ.instance.definition]? = some D)
      (member : D.member l = some m)
      (h : SplitRequired c A g r ⟨Φ.instance.frame l,m.expr⟩ k) :
      SplitRequired c A g r ⟨Φ,.name l⟩ k
  | inspect {Φ x k} (required : InspectionRequired c.prog ⟨Φ,x⟩ k) :
      SplitRequired c A g r ⟨Φ,.isVeto x⟩ k
  | guard {Φ test d body ty k} (required : SplitRequired c A g r ⟨Φ,test⟩ k) :
      SplitRequired c A g r ⟨Φ,.choose d [(test,body)] ty⟩ k
  | ways {Φ test d body ty k} (yes : SplitRequired c A g r ⟨Φ,body⟩ k)
      (no : SplitRequired c A g r ⟨Φ,d⟩ k) :
      SplitRequired c A g r ⟨Φ,.choose d [(test,body)] ty⟩ k
  | branch {Φ test d body ty k} (guard : ConditionAt c.prog g ⟨Φ,test⟩)
      (yes : r = .decision true → SplitRequired c A g r ⟨Φ,body⟩ k)
      (no : r = .decision false → SplitRequired c A g r ⟨Φ,d⟩ k) :
      SplitRequired c A g r ⟨Φ,.choose d [(test,body)] ty⟩ k

end Lemma.Ir
