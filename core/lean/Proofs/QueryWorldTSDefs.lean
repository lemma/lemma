module
public import Proofs.QueryDepth
public import Specification.Ir.QueryWorld
public import Specification.Ir.Soundness

/-! Part TS of the finite world (`sim_plan.md` section F), the definitions: the types of values in
the world (`ValTyW`, `ThunkTyW`, `InstTyW`, `FrameTyW`, `RowOfW`, `PlaceTyW`), the three statements
`TsOut`, `TsElem` and `TsRead` for `Ctx.wideningCh` and for `Ctx.acceptingCh`, and the premise
`Frame.PositionsPos` under which a frame typed by `FrameTy` is typed by `FrameTyW`.

The types are a copy of the draft `scratchpad/design/WorldCh.lean`; the world is that of
`Proofs/QueryDepthWDefs.lean` (namespace `QueryDepthW`), so that part R imports one world. Part W
moves both to `Specification/`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

/-! ## Types in the world

As `ValTy`, `ThunkTy`, `InstTy` and `FrameTy` (`Soundness.lean`), with three differences that the
world needs: a row may be at the position `0` (the row that a request may yet give); a binder at the
position `0` is bound to its list (the unknown element); and the parts of a key of a table are not
typed, as a key place may have any rigid value. A value that a place has out of nothing is rigid and
of no type, so the statements are about values that are not rigid. -/

/-- A place of the world is well typed: its frame is well typed for a scope in which its expression is
an occurrence. -/
def PlaceTyW (P : Program) (A : Annotations) (π : Place) (d : Nat) (Γ : Scope) (ns : List Nat)
    (a : Ann) : Prop :=
  Occ P A d Γ ns π.expr a ∧ FrameTyW P A π.frame Γ ns

/-! ## The statements of TS -/

/-- TS, outcomes: in the world of every `Ch`, a value that is not rigid of a well-typed place has
every type of its expression, within its length. -/
def TsOut (c : Ctx) (A : Annotations) (L : Limits) : Prop :=
  Setup c A L → ∀ (Ch : Place → Prop) (π : Place) (v : Value) (d : Nat) (Γ : Scope)
    (ns : List Nat) (a : Ann),
    MayOut (Ctx.wideningCh c A L Ch) π (.val v) → ¬ v.Rigid → PlaceTyW c.prog A π d Γ ns a →
    ∀ T, Typed c.prog Γ π.expr T → ValTyW c.prog A π.frame v T a.length

/-- TS, elements: an element that the lists of a well-typed place of a list type, or the rows of a
table with keys, may hold has the type of its elements. -/
def TsElem (c : Ctx) (A : Annotations) (L : Limits) : Prop :=
  Setup c A L → ∀ (Ch : Place → Prop) (π : Place) (t : Thunk) (d : Nat) (Γ : Scope)
    (ns : List Nat) (a : Ann),
    ElemFrom (Ctx.wideningCh c A L Ch) π t → PlaceTyW c.prog A π d Γ ns a →
    ∀ E, (Typed c.prog Γ π.expr (.list E) ∨
      ∃ S ps, Typed c.prog Γ π.expr (.keyed S ps) ∧ E = .inst S) →
    ThunkTyW c.prog A π.frame t (.elem E) 0

/-- TS, reads: a place that a well-typed place may read is well typed. -/
def TsRead (c : Ctx) (A : Annotations) (L : Limits) : Prop :=
  Setup c A L → ∀ (Ch : Place → Prop) (π ρ : Place) (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
    MayRead' (Ctx.wideningCh c A L Ch) π ρ → PlaceTyW c.prog A π d Γ ns a →
    (∀ m u, ρ.expr ≠ .sizeOf m u) → ∃ d' Γ' ns' a', PlaceTyW c.prog A ρ d' Γ' ns' a'

/-- `TsOut` for the world of the requests that a plan may accept. -/
def TsOutA (c : Ctx) (A : Annotations) (L : Limits) : Prop :=
  Setup c A L → ∀ (Ch : Place → Prop) (π : Place) (v : Value) (d : Nat) (Γ : Scope)
    (ns : List Nat) (a : Ann),
    MayOut (Ctx.acceptingCh c A L Ch) π (.val v) → ¬ v.Rigid → PlaceTyW c.prog A π d Γ ns a →
    ∀ T, Typed c.prog Γ π.expr T → ValTyW c.prog A π.frame v T a.length

/-- `TsElem` for the world of the requests that a plan may accept. -/
def TsElemA (c : Ctx) (A : Annotations) (L : Limits) : Prop :=
  Setup c A L → ∀ (Ch : Place → Prop) (π : Place) (t : Thunk) (d : Nat) (Γ : Scope)
    (ns : List Nat) (a : Ann),
    ElemFrom (Ctx.acceptingCh c A L Ch) π t → PlaceTyW c.prog A π d Γ ns a →
    ∀ E, (Typed c.prog Γ π.expr (.list E) ∨
      ∃ S ps, Typed c.prog Γ π.expr (.keyed S ps) ∧ E = .inst S) →
    ThunkTyW c.prog A π.frame t (.elem E) 0

/-- `TsRead` for the world of the requests that a plan may accept. -/
def TsReadA (c : Ctx) (A : Annotations) (L : Limits) : Prop :=
  Setup c A L → ∀ (Ch : Place → Prop) (π ρ : Place) (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
    MayRead' (Ctx.acceptingCh c A L Ch) π ρ → PlaceTyW c.prog A π d Γ ns a →
    (∀ m u, ρ.expr ≠ .sizeOf m u) → ∃ d' Γ' ns' a', PlaceTyW c.prog A ρ d' Γ' ns' a'

/-! ## Frames with every binder at a position of `1` or more -/

mutual

/-- Every frame inside a thunk binds its binders at positions of `1` or more. -/
inductive Thunk.PositionsPos : Thunk → Prop where
  | ready {v : Value} (h : Value.PositionsPos v) : Thunk.PositionsPos (.ready v)
  | pending {e : Expr} {Φ : Frame} (h : Frame.PositionsPos Φ) : Thunk.PositionsPos (.pending e Φ)

/-- Every frame inside a value, through its thunks and instances, binds its binders at positions of
`1` or more. -/
inductive Value.PositionsPos : Value → Prop where
  | bool {b : Bool} : Value.PositionsPos (.bool b)
  | num {q : ℚ} : Value.PositionsPos (.num q)
  | amt {q : ℚ} {m : Meas} : Value.PositionsPos (.amt q m)
  | text {s : List Nat} : Value.PositionsPos (.text s)
  | range {a b : Value} (ha : Value.PositionsPos a) (hb : Value.PositionsPos b) :
      Value.PositionsPos (.range a b)
  | list {ts : List Thunk} (h : ∀ t ∈ ts, Thunk.PositionsPos t) : Value.PositionsPos (.list ts)
  | inst {i : Instance} (h : Instance.PositionsPos i) : Value.PositionsPos (.inst i)
  | keyed {rows : List (Instance × List Value)}
      (hi : ∀ r ∈ rows, Instance.PositionsPos r.1) (hv : ∀ r ∈ rows, ∀ x ∈ r.2, Value.PositionsPos x) :
      Value.PositionsPos (.keyed rows)

/-- Every frame inside the arguments of an instance binds its binders at positions of `1` or
more. -/
inductive Instance.PositionsPos : Instance → Prop where
  | mk {d : Nat} {p : Key} {args : List (Nat × Thunk)} (h : ∀ a ∈ args, Thunk.PositionsPos a.2) :
      Instance.PositionsPos (.mk d p args)

/-- A frame binds every binder at a position of `1` or more, and so does every frame inside its
instance and its binders. -/
inductive Frame.PositionsPos : Frame → Prop where
  | mk {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
      (hp : ∀ b ∈ bs, 1 ≤ b.1.2) (hi : Instance.PositionsPos i)
      (hb : ∀ b ∈ bs, Thunk.PositionsPos b.1.1) : Frame.PositionsPos (.mk i bs ow)

end

/-- Every frame inside an outcome binds its binders at positions of `1` or more. -/
def Outcome.PositionsPos : Outcome → Prop
  | .val v => Value.PositionsPos v
  | .violation .. => True

end QueryDepthW

end Lemma.Ir
