module
public import Proofs.Reasons.TypingBase
public import Specification.Link.ReasonsTyping
public import Proofs.Reasons.ReportOrder

/-! The walk of `Typed.NoTypeAt` as `plan::typing_reasons::no_type_paths` makes it, in the Lean:
an item is a sub-expression with the evidence it fits, its scope, and the bit `alive` (the walk of the
names, `Program.NameStep`, reaches it); the children of an item are the parts that have no type, in the
scope of the part (`Program.TypeStep`); a queue lists the items that the paths from the root lead to,
each once, and the items done are `next` of them. `WalkTheory` is what the proof of the Rust loop takes
of the Lean. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

open Classical

/-- A sub-expression that has no type, its evidence, its scope, and whether the walk of the names
reaches it. -/
structure TItem where
  e : Expr
  a : Ann
  Γ : Scope
  alive : Bool

/-- The scope of the part `i` of `e` in the scope `Γ` for the typing (`Program.TypeStep`). -/
noncomputable def childScope (P : Program) (Γ : Scope) (e : Expr) (i : Nat) : Option Scope :=
  match e.bodyOp? with
  | some (l, _) =>
    if i = 1 then
      (if h : ∃ E, Typed.LeastElem P Γ l E then some (Γ.push (.elem h.choose)) else none)
    else some Γ
  | none => some Γ

/-- The items that a step of the walk goes to from an item: the parts that have no type, each with
its index. A part has the bit of the item: the walk of the names takes the steps of the walk of the
typing (`Program.NameStep` is `Program.TypeStep`). -/
noncomputable def TItem.kids (P : Program) (it : TItem) : List (Nat × TItem) :=
  (List.range it.e.parts.length).filterMap fun i =>
    match it.e.parts[i]?, it.a.parts[i]?, childScope P it.Γ it.e i with
    | some p, some a', some Γ' =>
      if Typed.Has P Γ' p then none else some (i, ⟨p, a', Γ', it.alive⟩)
    | _, _, _ => none

/-- The items that a step goes to from an item with its path, each with its path. -/
noncomputable def TItem.kidItems (P : Program) (it : TItem × List Nat) : List (TItem × List Nat) :=
  (it.1.kids P).map fun k => (k.2, it.2 ++ [k.1])

/-- The flag of an item that has no part with no type: the walk of the names reaches it, and a fact
that the typing asks of the names does not hold there. -/
noncomputable def TItem.flag (P : Program) (it : TItem) : Bool :=
  decide (it.alive = true ∧ ¬ P.NameUsed it.Γ it.e)

/-- What the queue of the walk holds after `next` items are done: the root, and the items that the
done ones go to, each at its path, the paths distinct, and the evidence of the items that are not done
no larger than what the root has left. -/
structure TBInv (P : Program) (root : TItem) (L : List (TItem × List Nat)) (next : Nat) : Prop where
  eq : L = (root, []) :: (L.take next).flatMap (TItem.kidItems P)
  le : next ≤ L.length
  size : next + ((L.drop next).map fun x => x.1.a.size).sum ≤ root.a.size
  paths : L.Pairwise (fun a b => PathBefore a.2 b.2)

/-- The root of a walk: a scope with no binder that is well formed, an expression that its evidence
fits and has no type. -/
def TRootOk (P : Program) (root : TItem) : Prop :=
  Scope.WF P root.Γ ∧ root.Γ.binders = [] ∧ Ann.Fits root.a root.e ∧ ¬ Typed.Has P root.Γ root.e

/-- What every item of the queue is: a scope of the definition of the root with no more binders than
the path has steps, well formed, an expression with the evidence of its shape that has no type, and
the path and the evidence together no larger than the evidence of the root, and the evidence at the
path of the evidence of the root. -/
def TItemOk (P : Program) (root : TItem) (x : TItem × List Nat) : Prop :=
  Scope.WF P x.1.Γ ∧ x.1.Γ.definition = root.Γ.definition ∧ x.1.Γ.binders.length ≤ x.2.length ∧
    x.2.length + x.1.a.size ≤ root.a.size ∧ Ann.Fits x.1.a x.1.e ∧ ¬ Typed.Has P x.1.Γ x.1.e ∧
    SC.follow SC.annKids x.2 root.a = some x.1.a

/-- What the proof of the loop of `no_type_paths` takes of the Lean. -/
structure WalkTheory (P : Program) : Prop where
  init : ∀ root, TBInv P root [(root, [])] 0
  step : ∀ root L next it, TBInv P root L next → L[next]? = some it →
    TBInv P root (L ++ TItem.kidItems P it) (next + 1)
  room : ∀ root L next it, TBInv P root L next → L[next]? = some it →
    L.length + (TItem.kidItems P it).length ≤ root.a.size
  length : ∀ root L, TBInv P root L L.length → L.length ≤ root.a.size
  ok : ∀ root L next, TRootOk P root → TBInv P root L next → ∀ x ∈ L, TItemOk P root x
  kids : ∀ it : TItem, ((it.kids P).map (·.1)).Pairwise (· < ·)
  final : ∀ root L, TRootOk P root → root.alive = true → TBInv P root L L.length →
    (∀ x ∈ L, x.1.kids P = [] → Typed.NoTypeAt P root.Γ root.e x.2 ∧
      (x.1.flag P = true ↔ Typed.SecondaryAt P root.Γ root.e x.2)) ∧
    (∀ ns, Typed.NoTypeAt P root.Γ root.e ns → ∃ x ∈ L, x.2 = ns ∧ x.1.kids P = [])

end Lemma.Link
