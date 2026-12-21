module
public import Specification.Ir.IndexStorage

@[expose] public section

namespace Lemma.Ir.Execution

/-- Each unit table has one measure key per declaration. A unit row
contributes a key scoped to its table. Ranks follow annotation order.
The expression index counts only size nodes in the current program,
including those interned by preparation. -/
def unitIndexEvents (tables rows ranks sizes word entry : Nat) : List Event :=
  indexEvents tables word entry ++ indexEvents rows word entry ++
    indexEvents ranks word entry ++ indexEvents sizes word entry

end Lemma.Ir.Execution
