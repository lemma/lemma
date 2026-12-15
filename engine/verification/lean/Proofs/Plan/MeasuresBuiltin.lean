module
import all Aeneas.Std.Core.Core
public import Aeneas.Std.Core.Core
public import Aeneas.Std.Primitives

/-! `BuiltinClone` of Aeneas has no exposed body: its `clone` is `ok`, stated here once for the
`module` files of `Proofs.Plan.Measures*` (package PM-A). -/

@[expose] public section

open Aeneas Aeneas.Std

theorem meas_builtin_clone (α : Type) (x : α) : (BuiltinClone α).clone x = Result.ok x := by
  simp [BuiltinClone]
