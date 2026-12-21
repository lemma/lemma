module
public import Specification.Link.Heap

@[expose] public section

namespace Lemma.Link

/-- An expression acquires a row on its first completed type check. Rows belong
to expressions, while each entry within a row belongs to a scope. -/
structure TypeRows (index : eval.table.KeyTable) (nodes rows : Nat) : Prop where
  valid : WfKeyTable index
  count : index.entries.val.length = rows
  domain : ∀ x b c, keyGet index x b c ≠ none → x < nodes ∧ b = 0 ∧ c = 0
  bounded : ∀ x i, keyGet index x 0 0 = some i → i < rows
  separate : ∀ x y i, keyGet index x 0 0 = some i → keyGet index y 0 0 = some i → x = y

end Lemma.Link
