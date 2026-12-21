module
public import Specification.Ir.IndexStorage

@[expose] public section

namespace Lemma.Ir.Execution

/-- After counting the annotation trees the annotation index remains live.
Only the declaration index needs fresh storage. List validation constructs
it precisely when a request-visible list requires a site check. -/
def lookupEvents (members word entry : Nat) (required : Bool) : List Event :=
  if required then indexEvents members word entry else []

end Lemma.Ir.Execution
