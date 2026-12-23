module
public import Proofs.Math.ApproximateRootStorage
public meta import Lean

/-! Project successful arithmetic out of the generated storage calls for
the numerical invariants. Each projection has a separate correspondence
proof against the original definition, including the refusal branches. -/

public meta section
namespace Lemma.Proofs.Approximate.Watch
open Lean Meta Elab Term

private def arithmeticCall (watch : Expr) (x : Expr) : MetaM Expr := do
  let some n := x.getAppFn.constName? | throwError "expected an arithmetic call, got {x}"
  let args := x.getAppArgs.extract 3
  let calls : List (Name × Name) := [
    (``math.naturals.try_multiply, ``multiply),
    (``math.naturals.try_add, ``add),
    (``math.naturals.try_divide, ``divide),
    (``math.naturals.try_difference, ``difference),
    (``math.naturals.try_without, ``without),
    (``math.naturals.try_unit, ``unit),
    (``math.naturals.try_power_of_two, ``naturals.power_of_two),
    (``math.naturals.try_power, ``power),
    (``math.naturals.try_small, ``small),
    (``math.naturals.try_from_u64, ``from_u64),
    (``math.rationals.try_ratio, ``ratio),
    (``math.rationals.try_parts, ``parts),
    (``math.rationals.try_power, ``ratPower),
    (``math.rationals.try_whole, ``whole)]
  if n == ``math.naturals.try_copy || n == ``math.naturals.try_scale then
    let field := args[0]!.getAppArgs.back!
    unless field.isAppOf ``math.naturals.Natural.limbs do
      throwError "expected a natural's limbs in {x}"
    let op := if n == ``math.naturals.try_copy then ``clone else ``double
    return mkApp2 (mkConst op) watch field.appArg!
  if let some target := calls.lookup n then return mkAppN (mkApp (mkConst target) watch) args
  let .str p s := n | throwError "missing call name in {x}"
  let target := `Lemma.Proofs.Approximate.Watch ++
    (Name.str p ((s.dropPrefix "try_").toString)).replacePrefix `Lemma.math Name.anonymous
  unless (← getEnv).contains target do throwError "unaccounted arithmetic call {n}"
  return mkAppN (mkApp (mkConst target) watch) args

private partial def projectResult (watch : Expr) (raw : Expr) : MetaM Expr := do
  let e := raw.headBeta.consumeMData
  if let .letE _ _ v b _ := e then return ← projectResult watch (b.instantiate1 v)
  if e.isAppOf ``Aeneas.Std.bind then
    let c := e.appFn!.appArg!.consumeMData
    let k := e.appArg!.consumeMData
    if k.isAppOf ``Aeneas.Std.uncurry then
      let .lam _ _ (.lam _ _ body _) _ := k.appArg! | throwError "expected a storage bind in {e}"
      let .lam _ _ branches _ := body.appArg! | throwError "expected a try branch in {body}"
      let success := branches.appFn!.appArg!
      let call ← arithmeticCall watch c
      let cont ← lambdaTelescope success fun xs tail => do
        mkLambdaFVars xs (← projectResult watch tail)
      return ← mkAppM ``Aeneas.Std.bind #[call, cont]
    let call := if c.isConstOf ``math.naturals.zero then mkApp (mkConst ``zero) watch else c
    let cont ← lambdaTelescope k fun xs tail => do
      mkLambdaFVars xs (← projectResult watch tail)
    if let .lam _ _ result _ := cont then
      if result.isAppOf ``Aeneas.Std.Result.ok && result.appArg! == .bvar 0 then return call
    return ← mkAppM ``Aeneas.Std.bind #[call, cont]
  if e.isAppOf ``ite then
    let args := e.getAppArgs
    let yes ← projectResult watch args[3]!
    let no ← projectResult watch args[4]!
    return mkApp5 e.getAppFn (← inferType yes) args[1]! args[2]! yes no
  if e.isAppOf ``Aeneas.Std.Result.ok then
    let tuple := e.appArg!
    let value := tuple.appFn!.appArg!
    unless value.isAppOf ``Aeneas.Std.core.result.Result.Ok do throwError "expected Ok in {e}"
    return ← mkAppM ``Aeneas.Std.Result.ok #[value.appArg!]
  arithmeticCall watch e

elab "projectArithmetic% " fn:ident " with " observer:term : term => do
  let declName ← realizeGlobalConstNoOverloadWithInfo fn
  let .defnInfo info ← getConstInfo declName | throwError "expected generated definition"
  let mon ← elabTerm observer (some (mkConst ``Monitor))
  let value := info.value.instantiateLevelParams info.levelParams (info.levelParams.map fun _ => .zero)
  lambdaTelescope value fun xs body => do
    let projected ← projectResult mon body
    let term ← mkLambdaFVars (xs.extract 3) projected
    check term
    return term

end Lemma.Proofs.Approximate.Watch
end
