module
public import Proofs.Query.RustGraphCore

/-! Histories of successful KeyTable calls, including duplicate keys. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.eval.table

namespace Lemma.Machine

inductive Inserts (t : KeyTable) : KeyTable → Prop
  | refl : Inserts t t
  | step {u v key value added} : Inserts t u → u.insert key value = ok (added,v) → Inserts t v

end Lemma.Machine
