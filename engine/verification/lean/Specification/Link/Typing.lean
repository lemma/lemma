module
public import Specification.Ir.Static

/-! The typing as `plan` decides it, in the Lean.

`Typed` is a relation (`sub` lets a smaller type serve), and `plan` decides it by the least type of
an expression: `Typing.comb` is the least type of an expression from the least types of its parts
(`kids`, in the order of `Expr.parts`, and for a list operator with a body the least type of the
operand and the least type of the body in the scope with one binder of the element type of the
operand), and `Typing.listBase` is the least element type that an operand of the least type `t` is
typed at as a list. They are the Lean side of `plan::typing::forms` (`Typer::combine`) and
`Typer::list_base`.

The claims that make `least_type` and `typed_as` right are the propositions of this file
(`Typing.CombCorrect` and the others), proven in `Proofs/Plan/Typing*.lean`; `PrincipalTypes` is the
theorem that follows from them.

The premise of the principal types: the types that a program declares are well formed, and so are
the binders of the scope (`Program.DeclWF`, `Scope.WF`). Without it a declared type with an empty set
of definitions (a table or a list of instances of none) is above no least element type: an operand of
that type is typed at the list of the instances of every non-empty set of definitions, and no one of
them is the least. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- Every declared type is well formed in its definition (`MemberOk` 1 of every member). -/
def Program.DeclWF (P : Program) : Prop :=
  ∀ d l T, P.memberTy d l = some T → Ty.WF P d T

/-- Every binder of the scope is a well formed type of its definition. -/
def Scope.WF (P : Program) (Γ : Scope) : Prop :=
  ∀ T ∈ Γ.binders, Ty.WF P Γ.definition T

namespace Typing

/-- `Typer::check`: an expression of the least type `have` is typed at `want` (`Typed.sub`). -/
def check (P : Program) (D : Nat) (have' want : Ty) : Prop :=
  have' = want ∨ (Ty.Sub have' want ∧ Ty.WF P D want)

/-- The type is an element type. -/
def elemOf : Ty → Option Elem
  | .elem e => some e
  | _ => none

/-- `Typer::list_base`: the least element type `E` such that an operand of the least type `t` is
typed at `list E`: the element type of a list, and the instances of the definitions of a table with
keys when that is well formed. -/
noncomputable def listBase (P : Program) (D : Nat) : Ty → Option Elem
  | .list e => some e
  | .keyed s _ => if Elem.WF P D (.inst s) then some (.inst s) else none
  | .elem _ => none

/-- The definitions of an instance type or a row. -/
def instDefsOf (e : Elem) : Option (Finset Nat) := e.instDefs

/-- `keys_of_definitions`: the one key parts that the definitions of a set have, if there is one. -/
noncomputable def keyParts (P : Program) (s : Finset Nat) : Option (List KeyPart) :=
  if h : ∃ ps, KeyParts P s ps then some h.choose else none

/-- `Typer::join_elems`: the least element type that two element types are below, before its well
formedness is asked of it. -/
noncomputable def joinElems (P : Program) (D : Nat) (ea eb : Elem) : Option Elem :=
  match ea.instDefs, eb.instDefs with
  | none, none => if ea = eb then some ea else none
  | some x, some y =>
    if (∃ d, ea = .row d ∧ eb = .row d) ∧ Elem.WF P D ea then some ea
    else if (x ∪ y).Nonempty then some (.inst (x ∪ y)) else none
  | _, _ => none

/-- `Typer::instance_set`: the smallest set of definitions that an instance expression of the least
type `t` is typed at as `inst`. -/
noncomputable def instanceSet (P : Program) (D : Nat) : Ty → Option (Finset Nat)
  | .elem (.inst s) => some s
  | .elem (.row d) => if Elem.WF P D (.inst {d}) then some {d} else none
  | _ => none

/-- The factor of a unit is well formed: a measure of the program, an exponent that is not zero, and
an instance expression typed at instances that all have the unit. -/
def factorOk (P : Program) (D : Nat) (f : Expr × Nat × Nat × Int) (k : Ty) : Prop :=
  f.2.1 < P.measures.length ∧ f.2.2.2 ≠ 0 ∧
    ∃ s, instanceSet P D k = some s ∧
      ∀ d ∈ s, ((P.definitions[d]?).bind (·.size f.2.1 f.2.2.1)).isSome

/-- The type of a unit from the least types of the instance expressions of its factors. -/
noncomputable def unitTy (P : Program) (D : Nat) (fs : List (Expr × Nat × Nat × Int))
    (kids : List Ty) : Option Ty :=
  if fs ≠ [] ∧ fs.length = kids.length ∧ (∀ p ∈ fs.zip kids, factorOk P D p.1 p.2) ∧
      (∀ f ∈ fs, ∀ g ∈ fs, f.2.1 = g.2.1 → f.1 = g.1) ∧
      P.combDim (fs.map fun f => (f.2.1, f.2.2.2)) ≠ 0 ∧
      Ty.WF P D (.elem (.measure (.dimension (P.combDim (fs.map fun f => (f.2.1, f.2.2.2)))))) then
    some (.elem (.measure (.dimension (P.combDim (fs.map fun f => (f.2.1, f.2.2.2))))))
  else none

/-- The type of `append a b` from the least types of `a` and `b`. -/
noncomputable def appendTy (P : Program) (D : Nat) (ka kb : Ty) : Option Ty :=
  match listBase P D ka, listBase P D kb with
  | some ea, some eb =>
    match joinElems P D ea eb with
    | some e => if Elem.WF P D e then some (.list e) else none
    | none => none
  | _, _ => none

/-- The kind of the operands of a lookup: the keys have the types of the parts of the key. -/
def keysOk (P : Program) (D : Nat) (ps : List KeyPart) (kids : List Ty) : Prop :=
  kids.length = ps.length ∧ ∀ p ∈ kids.zip ps, check P D p.1 (.elem p.2.elem)

/-- The least type of an expression from the least types of its parts: `kids` are the least types of
`e.parts` in order in the scope `Γ`; of a list operator with a body they are the least type of the
operand and the least type of the body in the scope with the binder `elem (listBase of the operand)`. -/
noncomputable def comb (P : Program) (Γ : Scope) (e : Expr) (kids : List Ty) : Option Ty :=
  let D := Γ.definition
  match e, kids with
  | .boolean _, _ => some (.elem .boolean)
  | .number q, _ => if Fits q then some (.elem .number) else none
  | .text s, _ =>
    if s.length < 2 ^ bits ∧ ∀ x ∈ s, x < 0xD800 ∨ (0xDFFF < x ∧ x < 0x110000) then
      some (.elem .text) else none
  | .given l fb, kids =>
    match P.memberTy D l with
    | some T =>
      if Ty.WF P D T then
        match fb, kids with
        | none, _ => some T
        | some _, [k] => if check P D k T then some T else none
        | some _, _ => none
      else none
    | none => none
  | .self, _ =>
    if Ty.WF P D (.elem (.inst {D})) then some (.elem (.inst {D})) else none
  | .name l, _ =>
    match P.memberTy D l with
    | some T => if Ty.WF P D T then some T else none
    | none => none
  | .binder k, _ => Γ.binders[k]?
  | .project _ l s T, [k] =>
    if check P D k (.elem (.inst s)) ∧
        (∀ d ∈ s, ∃ T', P.memberTy d l = some T' ∧ Ty.Sub T'.callee T) ∧ Ty.WF P D T
    then some T else none
  | .apply f _ args, kids =>
    if args.length = kids.length ∧
        (∀ p ∈ args.zip kids, ∃ T, P.memberTy f p.1.1 = some T ∧
          (((P.definitions[f]?).bind (·.member p.1.1)).any (·.expr.IsGiven)) ∧ check P D p.2 T) ∧
        Ty.WF P D (.elem (.inst {f}))
    then some (.elem (.inst {f})) else none
  | .unit fs, kids => unitTy P D fs kids
  | .prim op es, kids =>
    match kids.mapM elemOf with
    | some ts =>
      match opType op (ts.zip (es.map Expr.lit?)) with
      | some E => if Ty.WF P D (.elem E) ∧ es.length = kids.length then some (.elem E) else none
      | none => none
    | none => none
  | .range _ _, [.elem a, .elem b] =>
    if a = b then
      match a with
      | .number => some (.elem (.range .number))
      | .measure m => some (.elem (.range (.measure m)))
      | _ => none
    else none
  | .lower _, [.elem (.range r)] => some (.elem r.elem)
  | .isVeto _, [_] => some (.elem .boolean)
  | .upper _, [.elem (.range r)] => some (.elem r.elem)
  | .member _ _, [.elem a, .elem (.range r)] => if a = r.elem then some (.elem .boolean) else none
  | .and _, kids => if ∀ k ∈ kids, k = .elem .boolean then some (.elem .boolean) else none
  | .or _, kids => if ∀ k ∈ kids, k = .elem .boolean then some (.elem .boolean) else none
  | .choose _ bs T, k0 :: kids =>
    if check P D k0 T ∧ kids.length = 2 * bs.length ∧
        (∀ i, i < bs.length → check P D (kids.getD (2 * i) T) (.elem .boolean) ∧
          check P D (kids.getD (2 * i + 1) T) T) ∧ Ty.WF P D T
    then some T else none
  | .violate _ es T, kids =>
    if es.length = kids.length ∧ (∀ k ∈ kids, ∃ E, k = .elem E ∧ E.IsArgument) ∧ Ty.WF P D T
    then some T else none
  | .list es E, kids =>
    if es.length = kids.length ∧ (∀ k ∈ kids, check P D k (.elem E)) ∧ Ty.WF P D (.list E)
    then some (.list E) else none
  | .append _ _, [ka, kb] => appendTy P D ka kb
  | .map _ _, [kl, kb] =>
    match listBase P D kl, kb with
    | some _, .elem E' => some (.list E')
    | _, _ => none
  | .filter _ _, [kl, kb] =>
    match listBase P D kl with
    | some e0 => if check P D kb (.elem .boolean) then some (.list e0) else none
    | none => none
  | .find _ _, [kl, kb] =>
    match listBase P D kl with
    | some e0 => if check P D kb (.elem .boolean) then some (.elem e0) else none
    | none => none
  | .any _ _, [kl, kb] =>
    match listBase P D kl with
    | some _ => if check P D kb (.elem .boolean) then some (.elem .boolean) else none
    | none => none
  | .all _ _, [kl, kb] =>
    match listBase P D kl with
    | some _ => if check P D kb (.elem .boolean) then some (.elem .boolean) else none
    | none => none
  | .sort _ _ _, [kl, kb] =>
    match listBase P D kl, kb with
    | some e0, .elem K => if K.Ordered then some (.list e0) else none
    | _, _ => none
  | .sum _ _ T, [kl, kb] =>
    match listBase P D kl with
    | some _ =>
      if (T = .number ∨ ∃ m, T = .measure m) ∧ check P D kb (.elem T) ∧ Ty.WF P D (.elem T)
      then some (.elem T) else none
    | none => none
  | .product _ _, [kl, kb] =>
    match listBase P D kl, kb with
    | some _, .elem E => if E = .number ∨ E = .measure .ratio then some (.elem E) else none
    | _, _ => none
  | .top _ _, [kl, kc] =>
    match listBase P D kl with
    | some e0 => if check P D kc (.elem .number) then some (.list e0) else none
    | none => none
  | .first _, [kl] => (listBase P D kl).map Ty.elem
  | .last _, [kl] => (listBase P D kl).map Ty.elem
  | .unique _, [kl] =>
    match listBase P D kl with
    | some e0 =>
      match e0.instDefs with
      | some s => if (keyParts P s).isSome then some (.elem .boolean) else none
      | none => none
    | none => none
  | .index _, [kl] =>
    match listBase P D kl with
    | some e0 =>
      match e0.instDefs with
      | some s =>
        match keyParts P s with
        | some ps => if Ty.WF P D (.keyed s ps) then some (.keyed s ps) else none
        | none => none
      | none => none
    | none => none
  | .lookup _ _, kt :: ks =>
    match kt with
    | .keyed s ps =>
      if keysOk P D ps ks ∧ Ty.WF P D (.elem (.inst s)) then some (.elem (.inst s)) else none
    | _ => none
  | _, _ => none

/-- `kids` are the least types of the parts of `e` in `Γ`: of an expression with no body the least
types of `e.parts`; of a list operator with a body (`l`, `b`) the least type of the operand and the
least type of the body in the scope with the binder of the `listBase` of the operand. -/
inductive KidTys (P : Program) (Γ : Scope) (e : Expr) : List Ty → Prop where
  | parts {kids : List Ty} (hn : e.bodyOp? = none)
      (h : List.Forall₂ (fun p k => Typed.Least P Γ p k) e.parts kids) : KidTys P Γ e kids
  | body {l b : Expr} {kl kb : Ty} {E0 : Elem} (hb : e.bodyOp? = some (l, b))
      (hl : Typed.Least P Γ l kl) (hE : listBase P Γ.definition kl = some E0)
      (hbody : Typed.Least P (Γ.push (.elem E0)) b kb) : KidTys P Γ e [kl, kb]

/-- The expression has no type. -/
def NoType (P : Program) (Γ : Scope) (e : Expr) : Prop := ∀ T, ¬ Typed P Γ e T

/-- `comb` is right (the argument of `forms.rs`, proven in `Proofs/Plan/TypingForms*.lean`): of the least
types of the parts, `comb` is the least type of the expression, and when it is none the expression
has no type. -/
def CombCorrect : Prop :=
  ∀ P Γ e kids, Γ.WF P → KidTys P Γ e kids →
    (∀ L, comb P Γ e kids = some L → Typed.Least P Γ e L) ∧
    (comb P Γ e kids = none → NoType P Γ e)

/-- An expression with a part that has no type has none, and neither has a list operator whose operand
is no list or whose body has none in the scope of its operand (`Proofs/Plan/TypingForms*.lean`). -/
def PartsFail : Prop :=
  ∀ P Γ e, Γ.WF P →
    (e.bodyOp? = none → ∀ p ∈ e.parts, NoType P Γ p → NoType P Γ e) ∧
    (∀ l b, e.bodyOp? = some (l, b) →
      (NoType P Γ l → NoType P Γ e) ∧
      (∀ kl, Typed.Least P Γ l kl → listBase P Γ.definition kl = none → NoType P Γ e) ∧
      (∀ kl E0, Typed.Least P Γ l kl → listBase P Γ.definition kl = some E0 →
        NoType P (Γ.push (.elem E0)) b → NoType P Γ e))

/-- Every typed expression has a least type: the theorem of the Lean that `least_type` and `typed_as`
rely on. It needs a program whose declared types are well formed, and a scope whose binders are
(`Program.DeclWF`, `Scope.WF`). -/
def PrincipalTypes : Prop :=
  ∀ P Γ e T, Γ.WF P → Typed P Γ e T → ∃ L, Typed.Least P Γ e L

/-- `Typed P Γ e T` from the least type: `T` is the least type, or is above it and well formed. -/
def TypedOfLeast : Prop :=
  ∀ P Γ e L T, Γ.WF P → Typed.Least P Γ e L → (Typed P Γ e T ↔ check P Γ.definition L T)

end Typing

end Lemma.Ir
