module
public meta import Lean

/-! `transfer` proves again, for changed definitions, theorems that are already proven. It takes the
theorems at the roots, and what to put in the place of some constants: another constant (`a => b`)
or, for a theorem whose proof looks inside them, a new proof (`a := term`). Every definition and
theorem between is added once more with these constants replaced. The kernel checks each of them as
it checks any other declaration; nothing is assumed. -/

public meta section

open Lean Meta Elab Command Term

namespace Lemma.Simulation

declare_syntax_cat transferItem
syntax ident " => " ident : transferItem
syntax ident " := " term : transferItem

/-- The constants that a declaration names. -/
def named (env : Environment) (n : Name) : Array Name := Id.run do
  let some c := env.find? n | return #[]
  let used := c.type.getUsedConstants
  match c with
  | .inductInfo i => return (i.ctors.toArray.flatMap fun k =>
      ((env.find? k).map (·.type.getUsedConstants)).getD #[]) ++ used ++ i.ctors.toArray
  | .ctorInfo i => return used.push i.induct
  | .recInfo i => return used ++ i.all.toArray
  | _ => return match c.value? (allowOpaque := true) with
    | some v => used ++ v.getUsedConstants
    | none => used

/-- The constants of this development. The libraries under it name none of the replaced ones. -/
def ours (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i =>
    let root := env.header.moduleNames[i.toNat]!.getRoot
    root == `Proofs || root == `Generated
  | none => true

syntax (name := transferCmd) "transfer " ident+ " into " ident (ppLine "| " transferItem)+ : command

@[command_elab transferCmd]
def elabTransfer : CommandElab := fun stx => liftTermElabM do
  let env ← getEnv
  let roots ← stx[1].getArgs.mapM fun r => realizeGlobalConstNoOverloadWithInfo r
  let space := stx[3].getId
  let mut change : NameMap Name := {}
  let mut proofs : NameMap Syntax := {}
  for item in stx[4].getArgs do
    let item := item[1]
    let source ← realizeGlobalConstNoOverloadWithInfo item[0]
    if item[1].getAtomVal == "=>" then
      change := change.insert source (← realizeGlobalConstNoOverloadWithInfo item[2])
    else proofs := proofs.insert source item[2]
  let given := change
  -- the constants that depend on a replaced one, up to the roots
  let mut users : Std.HashMap Name (Array Name) := {}
  let mut seen : NameSet := {}
  let mut todo := roots.toList
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n || !ours env n then continue
    seen := seen.insert n
    for u in named env n do
      users := users.alter u fun us => some ((us.getD #[]).push n)
      todo := u :: todo
  let mut affected : NameSet := {}
  todo := given.toList.map (·.1)
  repeat
    let n :: rest := todo | break
    todo := rest
    if affected.contains n then continue
    affected := affected.insert n
    todo := (users.getD n #[]).toList ++ todo
  for n in affected.toList do
    unless given.contains n do change := change.insert n (space ++ privateToUserName n)
  let final := change
  let renamed (n : Name) : Name := (final.find? n).getD n
  let replaced (e : Expr) : Expr :=
    let e := e.replace fun
      | .const n ls => (final.find? n).map (.const · ls)
      | _ => none
    if e.find? (fun | .proj s .. => final.contains s | _ => false) |>.isNone then e else
      e.replaceNoCache fun
        | .proj s i b => (final.find? s).map (.proj · i b)
        | _ => none
  -- each after what it names
  let mut added : NameSet := given.foldl (fun s n _ => s.insert n) {}
  let mut order : Array Name := #[]
  let mut stack := roots.toList.map (·,false)
  repeat
    let (n,last) :: rest := stack | break
    stack := rest
    if added.contains n || !affected.contains n then continue
    if last then
      order := order.push n
      added := added.insert n
    else
      let used := (named env n).filter fun u => match env.find? n with
        | some (.inductInfo i) => !i.ctors.contains u && u != n
        | _ => u != n
      stack := used.toList.map (·,false) ++ (n,true) :: stack
  let closed := order.filterMap fun n =>
    if (env.find? n) matches some (.axiomInfo _) then
      (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!) else none
  unless closed.isEmpty do
    throwError "proofs not imported: {closed.toList.eraseDups}"
  for n in order do
    let some c := env.find? n | throwError "no constant {n}"
    let type := replaced c.type
    let declaration : Declaration ← match proofs.find? n, c with
      | some proof, _ =>
        let value ← withCurrHeartbeats <| withDeclName (renamed n) do
          let e ← elabTermEnsuringType proof type
          synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
        pure (.thmDecl { «name» := renamed n, levelParams := c.levelParams, type, value })
      | none, .thmInfo t =>
        pure (.thmDecl { t with «name» := renamed n, type, value := replaced t.value })
      | none, .defnInfo d =>
        pure (.defnDecl { d with
          «name» := renamed n, type, value := replaced d.value, all := [renamed n] })
      | none, .inductInfo i =>
        let ctors ← i.ctors.mapM fun k => do
          pure { «name» := renamed k, type := replaced (← getConstInfo k).type }
        pure (.inductDecl i.levelParams i.numParams [{ «name» := renamed n, type, ctors }] false)
      | none, .ctorInfo _ | none, .recInfo _ => continue
      | none, _ => throwError "{n} is no definition, theorem or inductive type"
    match (← getEnv).addDeclCore (Core.getMaxHeartbeats (← getOptions)).toUSize 100000 declaration none with
    | .ok e => setEnv e
    | .error e => throwError "{n}: {e.toMessageData (← getOptions)}"
  logInfo m!"{order.size} declarations"

end Lemma.Simulation
