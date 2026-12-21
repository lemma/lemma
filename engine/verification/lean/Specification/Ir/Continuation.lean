module
public import Specification.Ir.Execution

@[expose] public section

namespace Lemma.Ir.Execution

/-- An operation sees all earlier requests in the same execution. Starting
a new local trace preserves the host's decision on each allocation. -/
def Machine.after (m : Machine) (prior : List Event) : Machine :=
  { m with grants := fun localEvents bytes => m.grants (prior ++ localEvents) bytes }

end Lemma.Ir.Execution
