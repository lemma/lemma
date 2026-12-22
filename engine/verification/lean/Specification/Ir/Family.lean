module
public import Specification.Ir.Answers

/-! A selected definition is an instance returned by a root member.
Running its members extends the answer of the enclosing program. -/

@[expose] public section
namespace Lemma.Ir

structure Selected (c : Ctx) (base : List Entry) (j : Instance) (D : Definition) : Prop where
  roots : EvalLaw c base
  chosen : ∃ π, c.RootPlace π ∧ Memo.ofEntries base π = some (.val (.inst j))
  definition : c.prog.definitions[j.definition]? = some D

def FamilyPlace (j : Instance) (D : Definition) (π : Place) : Prop :=
  ∃ member ∈ D.members, π = ⟨j.frame member.label, member.expr⟩

/-- All the earlier entries keep their positions and outcomes. Every
additional entry either answers a selected member or was read by a later
entry. The selected instance carries its own arguments and path. -/
structure FamilyLaw (c : Ctx) (base : List Entry) (j : Instance) (D : Definition)
    (answer : List Entry) : Prop extends Selected c base j D where
  kept : base <+: answer
  valid : IsAnswer c answer
  members : ∀ π, FamilyPlace j D π → HasEntry answer π
  requested : ∀ i e, answer[i]? = some e →
    (c.RootPlace e.place ∨ FamilyPlace j D e.place) ∨ ReadLater answer i

end Lemma.Ir
