module
public import Proofs.Simulation.Steps
public import Proofs.Simulation.Guarded
public meta import Lean
public meta import Proofs.Simulation.Steps

/-! `simulate f` states and proves that the generic function `f` with the storage of the host
simulates `f` with `Direct`. The lemma has the name `Lemma.Simulation.T.f`.

The statement follows from the type of `f`. A dictionary of a buffer trait is the implementation for
every storage on the left and that of `Direct` on the right. The host is a live state on the left
and the value of `Direct` on the right. Every other argument is the same on both sides. -/

public meta section

open Lean Meta Elab Command Tactic

namespace Lemma.Simulation

/-- The name of the lemma for the function `f`. -/
def lemmaName (f : Name) : Name := `Lemma.Simulation.T ++ f.replacePrefix `Lemma .anonymous

/-- The two implementations of the traits: the constants `<trait>.Blanket` and those of `Direct`. -/
def directs : MetaM (NameMap Name) := do
  let mut found : NameMap Name := {}
  for (n,c) in (← getEnv).constants.map₁ do
    if (`Lemma.plan.occurrences.Direct.Insts).isPrefixOf n &&
        n.getNumParts == (`Lemma.plan.occurrences.Direct.Insts).getNumParts + 1 then
      if let some trait := c.type.getForallBody.getAppFn.constName? then
        -- a dictionary that holds one of the two guarded calls has its guarded form
        let guarded := `Lemma.Simulation.Guarded ++ n
        found := found.insert trait (if (← getEnv).contains guarded then guarded else n)
  -- the two calls that answer by the meaning of the data are guarded
  return (found.insert `Lemma.eval.query.astep.SearchStep ``searchStep).insert
    `Lemma.eval.stacks.VisitBuffer ``visitBuffer

initialize directTable : IO.Ref (Option (NameMap Name)) ← IO.mkRef none

def directOf (trait : Name) : MetaM (Option Name) := do
  let table ← match ← directTable.get with
    | some t => pure t
    | none => do let t ← directs; directTable.set (some t); pure t
  return table.find? trait

/-- An implementation of a trait at the type `type`, with the storage where one is asked. -/
def implementation (c : Name) (storage : Expr) (type : Expr) : MetaM Expr := do
  let e ← mkConstWithFreshMVarLevels c
  let (args,_,result) ← forallMetaTelescope (← inferType e)
  for a in args do
    let t ← instantiateMVars (← inferType a)
    if t.getAppFn.isConstOf `Lemma.eval.storage.Storage then
      unless ← isDefEq a storage do throwError "storage of {c}"
  unless ← isDefEq result type do throwError "{c} : {result} is no {type}"
  instantiateMVars (mkAppN e args)

structure Setting where
  M : Expr
  storage : Expr
  machine : Expr
  live : Expr
  prior : Expr
  hosted : Expr

/-- The arguments of the two runs. -/
partial def arguments (s : Setting) (left right : Expr) (l r : Array Expr) (binders : Array Expr)
    (k : Array Expr → Array Expr → Array Expr → MetaM α) : MetaM α := do
  let left ← whnf left
  let right ← whnf right
  let .forallE n t body _ := left | k l r binders
  let .forallE _ t' body' _ := right | throwError "types differ"
  let go (a b : Expr) (bs : Array Expr) : MetaM α :=
    arguments s (body.instantiate1 a) (body'.instantiate1 b) (l.push a) (r.push b) bs k
  if t.isSort then
    if n == `M || n == `Self then return ← go s.M (mkConst `Lemma.plan.occurrences.Direct) binders
    return ← withLocalDecl n .implicit t fun T => do
      let grows ← mkAppM `Lemma.Simulation.Grows #[s.storage,s.machine,s.live,T]
      withLocalDecl `inst .instImplicit grows fun i => go T T ((binders.push T).push i)
  if t == s.M then
    let alive := mkApp2 s.live
    return ← withLocalDecl `state .implicit s.M fun st =>
      withLocalDecl `here .default (alive st s.prior) fun h =>
        go st (mkConst ``Unit.unit) ((binders.push st).push h)
  if t.containsFVar s.M.fvarId! then
    let some trait := t.getAppFn.constName? | throwError "argument {n} : {t}"
    if trait == `Lemma.eval.storage.Storage then throwError "{n} is the storage"
    let a ← implementation (trait ++ `Blanket) s.storage t
    let some d ← directOf trait | throwError "no Direct for {trait}"
    let b ← implementation d s.storage t'
    return ← go a b binders
  withLocalDecl n .default t fun x => go x x (binders.push x)

/-- The statement for `f`. -/
def statement (f : Name) : MetaM Expr := do
  let u := (← getConstInfo f).levelParams.map fun _ => .zero
  let c := mkConst f u
  let type ← instantiateTypeLevelParams (← getConstInfo f).toConstantVal u
  let event := mkConst `Lemma.Ir.Execution.Event
  withLocalDecl `M .implicit (mkSort (.succ .zero)) fun M => do
  withLocalDecl `storage .implicit (← mkAppM `Lemma.eval.storage.Storage #[M]) fun storage => do
  withLocalDecl `machine .implicit (mkConst `Lemma.Ir.Execution.Machine) fun machine => do
  let events ← mkAppM ``List #[event]
  withLocalDecl `live .implicit (← mkArrow M (← mkArrow events (mkSort .zero))) fun live => do
  withLocalDecl `prior .implicit events fun prior => do
  withLocalDecl `hosted .instImplicit
      (← mkAppM `Lemma.Simulation.Hosted #[storage,machine,live]) fun hosted => do
  withLocalDecl `paid .default (← mkAppM `Lemma.Ir.Execution.Passed #[machine,prior]) fun paid => do
    let s : Setting := { M, storage, machine, live, prior, hosted }
    arguments s type type #[] #[] #[] fun l r binders => do
      let body ← mkAppM `Lemma.Simulation.Sim #[machine,live,prior,mkAppN c l,mkAppN c r]
      mkForallFVars (#[M,storage,machine,live,prior,hosted,paid] ++ binders) body

/-- The two runs of a goal. -/
def runs (goal : MVarId) : MetaM (Expr × Expr) := do
  let t ← instantiateMVars (← goal.getType)
  let t := t.consumeMData
  unless t.getAppFn.isConstOf `Lemma.Simulation.Sim do throwError "no simulation: {t}"
  let args := t.getAppArgs
  return (args[args.size - 2]!.consumeMData.headBeta, args[args.size - 1]!.consumeMData.headBeta)

/-- The goal with other forms of the two runs. -/
def withRuns (goal : MVarId) (x y : Expr) : MetaM MVarId := do
  let t := (← instantiateMVars (← goal.getType)).consumeMData
  let args := t.getAppArgs
  goal.change (mkAppN t.getAppFn ((args.set! (args.size - 2) x).set! (args.size - 1) y)) false

/-- Every variable that is a pair, as its parts. -/
partial def parts (goal : MVarId) (x : FVarId) : MetaM MVarId := goal.withContext do
  let t ← whnfR (← x.getType)
  if t.isAppOf ``Prod then
    let #[sub] ← goal.cases x | return goal
    let mut g := sub.mvarId
    for f in sub.fields do
      if f.isFVar then g ← parts g f.fvarId!
    return g
  return goal

/-- Applies the lemma of the function that the checked run calls. -/
def applyLemma (goal : MVarId) (x : Expr) : MetaM (List MVarId) := goal.withContext do
  let mut call := x.consumeMData.headBeta
  if let some f := call.getAppFn.constName? then
    unless (← getEnv).contains (lemmaName f) do call ← whnfR call
  let some f := call.getAppFn.constName? | throwError "no call: {call}"
  let c := lemmaName f
  unless (← getEnv).contains c do throwError "no simulation of {f}"
  let mut lemma_ ← mkConstWithFreshMVarLevels c
  for d in ← getLCtx do
    if d.type.isAppOf `Lemma.eval.storage.Storage then
      lemma_ ← mkAppOptM c #[none,some d.toExpr]
  goal.apply lemma_

/-- The lemma of `x` has the direct call and then its value in the form of the checked answer. -/
def answers (x : Expr) : MetaM Bool := do
  let some f := x.consumeMData.headBeta.getAppFn.constName? | return false
  let some c := (← getEnv).find? (lemmaName f) | return false
  let some right := c.type.getForallBody.getAppArgs.back? | return false
  return right.consumeMData.isAppOf ``Aeneas.Std.bind || right.consumeMData.isAppOf ``Bind.bind

/-- Applies a rule of which one implicit argument is known. The explicit premises are left. -/
def applyWith (goal : MVarId) (c binder : Name) (value : Expr) : MetaM (List MVarId) :=
  goal.withContext do
  let rule ← mkConstWithFreshMVarLevels c
  let type ← inferType rule
  let (args,infos,result) ← forallMetaTelescope type
  let mut t := type
  for a in args do
    let .forallE n _ body _ := t | break
    if n == binder then a.mvarId!.assign value
    t := body
  unless ← isDefEq result (← goal.getType) do throwError "{c} does not apply"
  for (a,info) in args.zip infos do
    if info.isInstImplicit && !(← a.mvarId!.isAssigned) then
      a.mvarId!.assign (← synthInstance (← instantiateMVars (← inferType a)))
  goal.assign (mkAppN rule args)
  return ((args.zip infos).toList.filter (·.2.isExplicit)).map (·.1.mvarId!)

/-- The type of the direct value in the lemma of the function that `x` calls. -/
def answered (x : Expr) : MetaM Expr := do
  let x := x.consumeMData.headBeta
  let c ← mkConstWithFreshMVarLevels (lemmaName x.getAppFn.constName!)
  let (_,_,type) ← forallMetaTelescope (← inferType c)
  let args := type.getAppArgs
  unless ← isDefEq args[args.size - 2]! x do throwError "the lemma is not of {x}"
  let y ← whnf (← inferType args.back!)
  instantiateMVars y.appArg!

def tactic (goal : MVarId) (t : TSyntax `tactic) : TacticM (List MVarId) := do
  let saved ← getGoals
  setGoals [goal]
  try withoutRecover (Term.withoutErrToSorry (evalTactic t))
  catch e => throwError "{← e.toMessageData.toString}\nat {goal}"
  let rest ← getUnsolvedGoals
  setGoals saved
  return rest

/-- The premises of a lemma: the history that the machine passed, and the live state. -/
def premises (goals : List MVarId) : TacticM Unit := do
  for g in goals do
    unless ← g.isAssigned do
      g.withContext do
        unless ← g.assumptionCore do
          let rest ← tactic g (← `(tactic| first | assumption | infer_instance))
          unless rest.isEmpty do throwError "premise {g}"

/-- After a call: the parts of the two values, which are equal but for the host. -/
def related (goal : MVarId) : TacticM (List MVarId) := do
  let (_,goal) ← goal.intro `history
  let (a,goal) ← goal.intro `a
  let (b,goal) ← goal.intro `b
  let (_,goal) ← goal.intro `paid
  let goal ← parts goal a
  let goal ← parts goal b
  tactic goal (← `(tactic| (
    intro same
    simp only [Paired.rel,Prod.mk.injEq,and_true,true_and] at same
    try (obtain_same same))))

/-- The parts of a value that holds no host. -/
def value (goal : MVarId) : TacticM (List MVarId) := do
  let (a,goal) ← goal.intro `a
  let (_,goal) ← goal.intro `made
  return [← parts goal a]

/-- Reduces matches and pairs at the head, and leaves a `do` step as it is. -/
partial def reduce (e : Expr) : MetaM Expr := do
  let e := e.consumeMData.headBeta
  if e.isAppOf ``Aeneas.Std.uncurry then
    if let some e' ← unfoldDefinition? e then return ← reduce e'
  if let .reduced e' ← reduceMatcher? e then return ← reduce e'
  if let .proj _ i x := e then
    if let some y ← projectCore? (← whnfCore x) i then return ← reduce y
  if let .letE _ _ v b _ := e then return ← reduce (b.instantiate1 v)
  return e

/-- A case for each form of the first undecided value that the two matches read. -/
partial def undecided (e : Expr) : MetaM (Option Expr) := do
  let e ← whnfCore e
  if e.isFVar then return some e
  let env ← getEnv
  if let some (.ctorInfo c) := e.getAppFn.constName?.bind env.find? then
    for a in e.getAppArgs[c.numParams:] do
      let t ← whnfR (← inferType a)
      if let some n := t.getAppFn.constName? then
        if (env.find? n matches some (.inductInfo _)) && !(← isProp t) then
          if let some x ← undecided a then return some x
    return none
  return some e

def splitOn (goal : MVarId) (d : Expr) : MetaM (List MVarId) := goal.withContext do
  if d.isFVar then
    let subs ← goal.cases d.fvarId!
    return subs.toList.map (·.mvarId)
  let (_,x,goal) ← do
    let r ← goal.generalize #[{ expr := d, xName? := `d, hName? := `chosen }]
    pure ((), r.1[0]!, r.2)
  let subs ← goal.cases x
  return subs.toList.map (·.mvarId)

/-- One step of the proof of a simulation. `none` when the goal is none that it knows. -/
def step (goal : MVarId) : TacticM (List MVarId) := goal.withContext do
  let (x,y) ← runs goal
  let x ← reduce x
  let y ← reduce y
  let goal ← withRuns goal x y
  goal.withContext do
  -- a value that is known
  let known (e : Expr) : MetaM Bool := do
    if e.isAppOfArity ``Aeneas.Std.bind 4 then
      return (← reduce (e.getArg! 2)).isAppOf ``Aeneas.Std.Result.ok
    else return false
  if (← known x) != (← known y) then
    let shown (e : Expr) : MetaM Expr := do
      if ← known e then return mkAppN e.getAppFn (e.getAppArgs.set! 2 (← reduce (e.getArg! 2)))
      else return e
    return ← tactic (← withRuns goal (← shown x) (← shown y)) (← `(tactic| settled))
  if x.isAppOfArity ``Aeneas.Std.bind 4 then
    let a := x.getArg! 2
    for (f,rule) in [(`Lemma.eval.storage.reserve,`Lemma.Simulation.Sim.reserve),
        (`Lemma.eval.storage.reserve_index,`Lemma.Simulation.Sim.reserve_index)] do
      if a.isAppOf f then
        let mut rest := []
        for g in ← goal.apply (← mkConstWithFreshMVarLevels rule) do
          unless ← g.isAssigned do
            match (← g.getTag).componentsRev.headD .anonymous with
            | `next =>
              let (_,g) ← g.intro `history
              let (_,g) ← g.intro `s
              let (_,g) ← g.intro `paid
              let (_,g) ← g.intro `here
              rest := rest ++ [g]
            | `stops => rest := rest ++ (← tactic g (← `(tactic| refused)))
            | `full =>
              let saved ← saveState
              try rest := rest ++ (← tactic g (← `(tactic| full)))
              catch _ => saved.restore; rest := rest ++ [g]
            | _ => premises [g]
        return rest
    -- a decision on an answer of the host, which the direct run does not make
    if a.getAppFn.isConstOf ``Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch then
      let alone ← if y.isAppOfArity ``Aeneas.Std.bind 4 then
          pure !(← withReducible (isDefEq a (y.getArg! 2)))
        else pure true
      if alone && ((← whnfCore a.appArg!).isAppOf ``Aeneas.Std.core.result.Result.Ok ||
          (← whnfCore a.appArg!).isAppOf ``Aeneas.Std.core.result.Result.Err) then
        return ← tactic goal (← `(tactic| decided))
  if x.isAppOfArity ``Aeneas.Std.bind 4 && y.isAppOfArity ``Aeneas.Std.bind 4 then
    let a := x.getArg! 2
    let b ← reduce (y.getArg! 2)
    let nested (e : Expr) := e.isAppOf ``Aeneas.Std.bind
    unless ← withReducible (isDefEq a b) do
      if nested b && !nested (← reduce a) then
        let goal ← withRuns goal x (mkAppN y.getAppFn (y.getAppArgs.set! 2 b))
        return ← goal.apply (← mkConstWithFreshMVarLevels `Lemma.Simulation.Sim.assoc)
      if nested (← reduce a) && !nested b then
        return ← goal.apply (← mkConstWithFreshMVarLevels `Lemma.Simulation.Sim.assoc_left)
    if ← answers a then
      let goals ← applyWith goal `Lemma.Simulation.Sim.bind_checked `β (← answered a)
      let [first,next,stops] := goals | throwError "bind_checked: {goals.length}"
      premises (← applyLemma first a)
      let next ← related next
      let (_,stops) ← stops.intro `G
      let (a,stops) ← stops.intro `a
      return next ++ (← tactic (← parts stops a) (← `(tactic| stopped)))
    if ← withReducible (isDefEq a b) then
      let [next] ← goal.apply (← mkConstWithFreshMVarLevels `Lemma.Simulation.Sim.pure)
        | throwError "pure"
      return ← value next
    let goals ← goal.apply (← mkConstWithFreshMVarLevels `Lemma.Simulation.Sim.bind)
    let [first,next,stops] := goals | throwError "bind: {goals.length}"
    let calls ← observing? (do premises (← applyLemma first a); pure ())
    let head ← match calls with
      | some _ => pure []
      | none =>
        let a ← reduce a
        if a.isAppOf ``Aeneas.Std.bind || (← isMatcherApp a) || a.isAppOf ``ite then pure [first]
        else do premises (← applyLemma first a); pure []
    let next ← related next
    let (_,stops) ← stops.intro `G
    let (a,stops) ← stops.intro `a
    let stops ← tactic (← parts stops a) (← `(tactic| stopped))
    return head ++ next ++ stops
  if x.isAppOf ``ite && y.isAppOf ``ite then
    let goals ← goal.apply (← mkConstWithFreshMVarLevels `Lemma.Simulation.Sim.ite)
    return ← goals.mapM fun g => do pure (← g.intro1).2
  if x.isAppOf ``ite && y.isAppOfArity ``Aeneas.Std.bind 4 then
    let goals ← goal.apply (← mkConstWithFreshMVarLevels `Lemma.Simulation.Sim.ite_bind)
    return ← goals.mapM fun g => do pure (← g.intro1).2
  if y.isAppOf ``Aeneas.Std.Result.fail then
    return ← goal.apply (← mkConstWithFreshMVarLevels `Lemma.Simulation.Sim.absurd_fail)
  if x.isAppOf ``Aeneas.Std.Result.ok || y.isAppOf ``Aeneas.Std.Result.ok then
    return ← tactic goal (← `(tactic| returned))
  if x.isAppOf ``Aeneas.Std.loop then
    let alike ← withReducible (isDefEq (← inferType x.appArg!) (← inferType y.appArg!))
    let rule := if alike then `Lemma.Simulation.Sim.loop_same else `Lemma.Simulation.Sim.loop
    let round :: keeps :: paid :: start ← goal.apply (← mkConstWithFreshMVarLevels rule)
      | throwError "loop"
    premises [paid]
    for start in start do
      let rest ← tactic start
        (← `(tactic| (simp only [Paired.rel,true_and,and_true]; try assumption)))
      unless rest.isEmpty do throwError "start: {rest}"
    let (_,keeps) ← keeps.intro `G
    let (s,keeps) ← keeps.intro `s
    let keeps ← tactic (← parts keeps s) (← `(tactic| kept))
    unless alike do return (← related round) ++ keeps
    let (_,round) ← round.intro `history
    let (s,round) ← round.intro `s
    let (_,round) ← round.intro `paid
    return (← parts round s) :: keeps
  if ← isMatcherApp x then
    let some app ← matchMatcherApp? x | throwError "match"
    for d in app.discrs do
      if let some u ← undecided d then
        return ← splitOn goal u
    throwError "stuck: {x}"
  premises (← applyLemma goal x)
  return []

/-- Proves a simulation step by step. -/
elab "simulation" : tactic => do
  let goal :: rest ← getGoals | return
  let mut todo := [goal]
  let mut open_ := []
  while !todo.isEmpty do
    let g := todo.head!
    todo := todo.tail
    unless ← g.isAssigned do
      -- a side condition on an index that the direct run uses
      if (← instantiateMVars (← g.getType)).consumeMData.isAppOf `Lemma.Simulation.Sim then
        todo := (← step g) ++ todo
      else open_ := open_ ++ [g]
  setGoals (open_ ++ rest)

/-- The body of the implementation of a trait method. -/
def implemented (e : Expr) : MetaM Expr := do
  let some f := e.getAppFn.constName? | throwError "no method: {e}"
  let some info ← getProjectionFnInfo? f | throwError "no method: {f}"
  let args := e.getAppArgs
  let dictionary ← whnf args[info.numParams]!
  let method := dictionary.getAppArgs[info.numParams + info.i]!
  let call := (mkAppN method (args.extract (info.numParams + 1) args.size)).headBeta
  return (← unfoldDefinition? call).getD call

/-- Unfolds the method that both runs call, each with its implementation. -/
elab "method" : tactic => do
  evalTactic (← `(tactic| intros))
  let goal ← getMainGoal
  goal.withContext do
    let (x,y) ← runs goal
    replaceMainGoal [← withRuns goal (← implemented x) (← implemented y)]

/-- Proves the simulation of a method from those of the functions that it calls. -/
macro "simulate_method" : tactic => `(tactic| (method; simulation))

/-- Unfolds the function that both runs call, and proves the simulation. -/
elab "simulate_body" f:ident : tactic => do
  evalTactic (← `(tactic| (intros; unfold $f:ident)))
  evalTactic (← `(tactic| simulation))

end Lemma.Simulation

open Lemma.Simulation in
def Lemma.Simulation.add (c : Name) (type value : Expr) : TermElabM Unit := do
  let value ← instantiateMVars value
  addDecl (.thmDecl { «name» := lemmaName c, levelParams := [], type, value })

open Lemma.Simulation in
/-- States the simulation of a function, with a proof. -/
elab "simulate " f:ident " by " t:tacticSeq : command => do
  let c ← liftCoreM (realizeGlobalConstNoOverload f)
  liftTermElabM do
    let type ← statement c
    let value ← Term.elabTermEnsuringType (← `(by $t)) type
    Term.synthesizeSyntheticMVarsNoPostponing
    add c type value

open Lemma.Simulation in
/-- States and proves the simulation of each function. -/
elab "simulate " fs:ident+ : command => do
  for f in fs do
    let c ← liftCoreM (realizeGlobalConstNoOverload f)
    let full := mkIdent c
    liftTermElabM do
      let type ← statement c
      let value ← Term.elabTermEnsuringType (← `(by simulate_body $full)) type
      Term.synthesizeSyntheticMVarsNoPostponing
      add c type value

open Lemma.Simulation in
/-- Uses a theorem as the simulation of the function. -/
elab "simulated " f:ident " by " proof:ident : command => do
  let c ← liftCoreM (realizeGlobalConstNoOverload f)
  let t ← liftCoreM (realizeGlobalConstNoOverload proof)
  liftTermElabM do
    let info ← getConstInfo t
    let type := info.type
    let value := mkConst t (info.levelParams.map Level.param)
    addDecl (.thmDecl { «name» := lemmaName c, levelParams := info.levelParams, type, value })
