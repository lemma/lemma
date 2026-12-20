module
public import Specification.Ir.Roots
public import Specification.Ir.Preparation

@[expose] public section

namespace Lemma.Ir.Execution

/-- Each application occurrence contributes one entry, including repeated
uses of one expression. A program without applications requests no buffer. -/
noncomputable def applicationEvents (P : Program) (A : Annotations) (stride : Nat) :
    List Event :=
  freshEvents (P.applications A).length stride

end Lemma.Ir.Execution
