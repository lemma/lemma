module

public import Proofs.Query.WorldRepMono
public import Proofs.Query.WorldStep
public import Proofs.Machine.History

/-! `?` of the Rust on a `Result` whose error is `Halt`, and the facts that the rules of a place
share: a rep over a heap that grew, and a call kept beside its post. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryWorld

export Lemma.Link.WorldMono (repRep_mono)

theorem branch_ok' {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

theorem branch_err' {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

theorem from_residual_err' (T : Type) (e : eval.query.table.Halt) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame eval.query.table.Halt) (.Err e) = ok (.Err e) :=
  WorldEnsure.from_halt e

end Lemma.Link.QueryWorld
