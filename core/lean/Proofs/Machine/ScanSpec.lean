module
public import Proofs.Machine.SweepPlace
public import Proofs.Machine.ScanCore

/-! Package M3 (the sweep scan): `SweptValSpec`, the specification of `swept_by_value` that
`sweep_place_spec` takes, from the specification of `Heap::intern` (`GvIntern`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem sweptValSpec_proof (ctx : eval.context.Ctx) (c : Ctx) (E : List Entry) :
    SweptValSpec ctx c E := by
  intro heap x w hwf hrep hcs hx hid hfound _ hroom
  exact swept_by_value_spec hwf hrep hcs hx hid hfound hroom

end Lemma.Machine
