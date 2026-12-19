module

public import Proofs.Query.Post
public meta import Lean

/-! The tactics for the bounds of the sizes (`Post`).

`post_step` takes the next call `x` of a program `Post (x >>= k) Q`: with the theorem
of the size of the function that `x` calls (`Lemma.Size.eval_heap_mix` for
`eval.heap.mix`), and else with the fact that `x`
returned. The premises of the theorem are goals when no hypothesis is one. -/

open Aeneas Aeneas.Std

@[expose] public section

namespace Lemma.Proofs

theorem post_eq {α : Type} (x : Result α) : Post x fun a => x = .ok a := post_iff.mpr fun _ e => e

theorem post_bind_eq {α β : Type} {x : Result α} {k : α → Result β} {Q : β → Prop}
    (hk : ∀ a, x = .ok a → Post (k a) Q) : Post (Std.bind x k) Q := post_bind (post_eq x) hk

theorem post_ok_bind {α β : Type} {a : α} {k : α → Result β} {Q : β → Prop}
    (hk : Post (k a) Q) : Post (Std.bind (.ok a) k) Q := by rw [bind_ok]; exact hk

theorem post_fail_bind {α β : Type} {e : Error} {k : α → Result β} {Q : β → Prop} :
    Post (Std.bind (.fail e) k) Q := post_bind post_fail fun _ h => (h : False).elim

theorem post_assoc {α β γ : Type} {x : Result α} {f : α → Result β} {k : β → Result γ}
    {Q : γ → Prop} (h : Post (Std.bind x fun a => Std.bind (f a) k) Q) :
    Post (Std.bind (Std.bind x f) k) Q := by
  have e : Std.bind (Std.bind x f) k = Std.bind x fun a => Std.bind (f a) k :=
    Std.bind_assoc_eq x f k
  rw [e]
  exact h

theorem post_branch {T E β : Type} {r : core.result.Result T E}
    {k : core.ops.control_flow.ControlFlow (core.result.Result Never E) T → Result β}
    {Q : β → Prop}
    (ho : ∀ a, r = .Ok a → Post (k (.Continue a)) Q)
    (he : ∀ e, r = .Err e → Post (k (.Break (.Err e))) Q) :
    Post (Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) Q := by
  cases r with
  | Ok a => simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using ho a rfl
  | Err e => simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using he e rfl

theorem post_residual {T E β : Type} {e : E} {k : core.result.Result T E → Result β}
    {Q : β → Prop} (h : Post (k (.Err e)) Q) :
    Post (Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e)) k) Q := by
  simpa only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] using h

theorem post_residual_end {T E : Type} {e : E} {Q : core.result.Result T E → Prop}
    (h : Q (.Err e)) :
    Post (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e)) Q := by
  simpa only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] using post_ok.mpr h

end Lemma.Proofs

end

public meta section

namespace Lemma.Proofs

open Lean Meta Elab Tactic

/-- The theorem of the size of the function that `x` calls. -/
def sizeOf? (x : Expr) : MetaM (Option Name) := do
  let .const f _ := x.getAppFn | return none
  let n := `Lemma.Size ++ Name.mkSimple
    (String.intercalate "_" ((f.replacePrefix `Lemma .anonymous).components.map (·.toString false)))
  return if (← getEnv).contains n then some n else none

/-- The fact `c` at the call `x`: its bound and its premises. -/
def factAt (c : Expr) (x : Expr) : MetaM (Expr × Expr × Array MVarId) := do
  let (ms, _, ty) ← forallMetaTelescope (← instantiateMVars (← inferType c))
  unless ty.isAppOfArity ``Post 3 do throwError "{c} is no fact of Post"
  unless ← isDefEq (ty.getArg! 1) x do throwError "{c} is not of {x}"
  let mut rest := #[]
  for m in ms do
    unless ← m.mvarId!.isAssigned do
      if ← isProp (← m.mvarId!.getType) then rest := rest.push m.mvarId!
  return (← instantiateMVars (ty.getArg! 2), mkAppN c ms, rest)

/-- A fact of the context about the function that `x` calls. -/
def localAt? (x : Expr) : MetaM (Option (Expr × Expr × Array MVarId)) := do
  let .const f _ := x.getAppFn | return none
  for d in (← getLCtx).decls.toArray.reverse do
    if let some d := d then
      unless d.isImplementationDetail do
        let e := (← instantiateMVars d.type).getForallBody.consumeMData
        if e.isAppOfArity ``Post 3 && (e.getArg! 1).getAppFn.isConstOf f then
          if let some r ← observing? (factAt d.toExpr x) then return some r
  return none

/-- The fact of the size of the call `x`: one of the context, else the theorem of its function. -/
def sizeAt? (x : Expr) : MetaM (Option (Name × Expr × Array MVarId)) := do
  if let some (_, h, rest) ← localAt? x then return some (.anonymous, h, rest)
  let some n ← sizeOf? x | return none
  let some (_, h, rest) ← observing? do factAt (← mkConstWithFreshMVarLevels n) x | return none
  return some (n, h, rest)

/-- The goal `g` by the rule `rule` (`post_bind` or `post_mono`) with the proof `h` of the premise at
`i`: what is left of the rule. -/
def byRule (g : MVarId) (rule : Name) (i : Nat) (h : Expr) : MetaM (List MVarId) := do
  let c := mkConst rule
  let (ms, _, ty) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq (← inferType ms[i]!) (← inferType h) do
    throwError "{rule} is not for {← inferType h}"
  unless ← isDefEq ty (← g.getType) do throwError "{rule} is not for {← g.getType}"
  ms[i]!.mvarId!.assign h
  g.assign (mkAppN c ms)
  return [ms.back!.mvarId!]

/-- Closes a premise of the theorem of a call from the context. -/
syntax "post_prem" : tactic

macro_rules | `(tactic| post_prem) => `(tactic| assumption)

/-- The premises that the context does not close. -/
def openPrems (gs : Array MVarId) : TacticM (List MVarId) := do
  let mut left := []
  for g in gs do
    unless ← g.isAssigned do
      let s ← saveState
      try
        let [] ← evalTacticAt (← `(tactic| post_prem)) g | throwError "left"
      catch _ =>
        s.restore
        left := left ++ [g]
  return left

/-- The theorems of the sets of outcomes say nothing without what is known of their operands. -/
def opaqueWithout (n : Name) : Bool :=
  (`Lemma.Size.eval_query_table_Rep).toString.isPrefixOf n.toString

/-- One call of a program: the rest of the program first, then the premises of the theorem of the
call. -/
elab "post_call" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData
  unless t.isAppOfArity ``Post 3 do throwError "no goal of Post"
  let x := (t.getArg! 1).consumeMData
  if x.isAppOf ``Std.bind then
    let y := (x.getArg! 2).consumeMData
    let some (n, h, rest) ← sizeAt? y
      | replaceMainGoal (← g.apply (mkConst ``post_bind_eq))
    let rest ← openPrems rest
    if !rest.isEmpty && opaqueWithout n then
      replaceMainGoal (← g.apply (mkConst ``post_bind_eq))
      return
    let gs ← byRule g ``post_bind 6 (← instantiateMVars h)
    replaceMainGoal (gs ++ rest)
  else
    let some (_, h, rest) ← sizeAt? x
      | throwError "no call: {x.ctorName} {x.getAppFn} {t.getArg! 1 |>.ctorName}"
    let rest ← openPrems rest
    let gs ← byRule g ``post_mono 4 (← instantiateMVars h)
    replaceMainGoal (gs ++ rest)

/-- Introduces the result of a call, each part of it on its own, and what is known of it. -/
elab "post_intro" : tactic => do
  let rec parts (g : MVarId) (f : FVarId) (fuel : Nat) : MetaM MVarId := g.withContext do
    match fuel with
    | 0 => return g
    | fuel + 1 =>
      let t ← whnfR (← f.getType)
      if t.isAppOfArity ``Prod 2 then
        let #[s] ← g.cases f | throwError "a pair has one form"
        let mut g := s.mvarId
        for e in s.fields.reverse do
          g ← parts g e.fvarId! fuel
        return g
      else return g
  let (f, g) ← (← getMainGoal).intro1
  let g ← parts g f 64
  let (_, g) ← g.intro1
  replaceMainGoal [g]

/-- A program is the error that `?` passes on. -/
def isResidual (x : Expr) : Bool :=
  x.isAppOf ``core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- A choice of a Boolean by the form of an expression: which one it is does not matter. -/
def isChoice (y : Expr) : MetaM Bool := do
  let some app ← matchMatcherApp? y | return false
  return app.alts.size > 8 && (← inferType y).isAppOfArity ``Result 1 &&
    ((← inferType y).getArg! 0).isConstOf ``Bool

/-- A program is a choice: a match or a condition. -/
def isSplit (y : Expr) : MetaM Bool := do
  if y.isAppOf ``ite || y.isAppOf ``dite then return true
  return (← matchMatcherApp? y).isSome

/-- One step of a program whose goal is `Post`: what it does not decide stays a goal. -/
elab "post_step" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Post 3 do throwError "no goal of Post"
  let x := (t.getArg! 1).consumeMData
  if x.isLet then evalTactic (← `(tactic| dsimp only [uncurry]))
  else if x.isAppOf ``Result.ok then evalTactic (← `(tactic| refine post_ok.mpr ?_))
  else if x.isAppOf ``Result.fail then evalTactic (← `(tactic| exact post_fail))
  else if x.isAppOf ``Std.bind then
    let y := (x.getArg! 2).consumeMData
    if y.isAppOf ``Result.ok || y.isAppOf ``Std.lift then evalTactic (← `(tactic| refine post_ok_bind ?_))
    else if y.isAppOf ``Result.fail then evalTactic (← `(tactic| exact post_fail_bind))
    else if y.isAppOf ``Std.bind then evalTactic (← `(tactic| refine post_assoc ?_))
    else if y.isAppOf ``core.result.Result.Insts.CoreOpsTry.branch then
      evalTactic (← `(tactic| (refine post_branch ?_ ?_ <;> intro _ e <;> subst e)))
    else if isResidual y then evalTactic (← `(tactic| refine post_residual ?_))
    else if ← isChoice y then evalTactic (← `(tactic| (refine post_bind_eq ?_; post_intro)))
    else if ← isSplit y then evalTactic (← `(tactic| (split <;> try contradiction)))
    else evalTactic (← `(tactic| (post_call; post_intro)))
  else if isResidual x then evalTactic (← `(tactic| refine post_residual_end ?_))
  else if ← isSplit x then evalTactic (← `(tactic| (split <;> try contradiction)))
  else evalTactic (← `(tactic| first
    | dsimp only [uncurry]
    | (post_call; post_intro)))

/-- The steps of a program, as far as they go. -/
macro "post_walk" : tactic => `(tactic| repeat' (post_step <;> try dsimp only [uncurry] at *))

/-- Closes `a <+: b` along the facts `x <+: y` of the context. -/
elab "prefix_chain" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData
  unless t.isAppOfArity ``List.IsPrefix 3 do throwError "no goal of a prefix"
  let a := t.getArg! 1
  let b := t.getArg! 2
  let mut edges := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let ty := (← instantiateMVars d.type).consumeMData
      if ty.isAppOfArity ``List.IsPrefix 3 then
        edges := edges.push (ty.getArg! 1, ty.getArg! 2, d.toExpr)
  let mut reached := #[(a, ← mkAppOptM ``List.prefix_rfl #[none, a])]
  let mut i := 0
  while i < reached.size do
    let (x, p) := reached[i]!
    if ← isDefEq x b then
      g.assign p
      replaceMainGoal []
      return
    for (u, v, e) in edges do
      if ← isDefEq u x then
        unless ← reached.anyM fun r => isDefEq r.1 v do
          reached := reached.push (v, ← mkAppM ``List.IsPrefix.trans #[p, e])
    i := i + 1
  throwError "no chain of prefixes"

end Lemma.Proofs

end
