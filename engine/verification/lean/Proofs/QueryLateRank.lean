module
public import Proofs.QueryLateAbs
public import Proofs.QueryRankDefs

/-! The order of the places of a world with late reads: `Rank.RankedWorld`, where a late read need not
be below its reader. A place that may change may have values with elements that are not below it, as
they may come from a late read; they are good all the same.

The instance at `rowPath` stands for the rows that a request may yet give, and its members are read
late. An expression whose type is a row of its own instance (`Elem.row`) has it as its value only at a
place that may change, and so for the elements of a list of such a type (`RowOk`); so no frame that a
step makes binds it as an element of such a list (`CleanF`). That is part of what a good place is in such
a world (`Late.GoodP`). An expression of another type may have it at any place (`self`). -/

@[expose] public section

namespace Lemma.Ir

namespace Late

open QueryDepthW.Rank

/-- `OccR` without the ranking: the scope of a body is that of an element of any list type of the
operand. -/
inductive OccT (P : Program) : Nat → Scope → List Expr → Option Nat → Expr → Prop where
  | member {d : Nat} {D : Definition} {m : MemberDecl} (hD : P.definitions[d]? = some D)
      (hm : m ∈ D.members) : OccT P d ⟨d, []⟩ [] (some m.label) m.expr
  | size {d : Nat} {D : Definition} {t : Table} {r : UnitRow} (hD : P.definitions[d]? = some D)
      (ht : t ∈ D.tables) (hr : r ∈ t.rows) : OccT P d ⟨d, []⟩ [] none r.size
  | sizeOf {d : Nat} {D : Definition} {t : Table} {r : UnitRow} (hD : P.definitions[d]? = some D)
      (ht : t ∈ D.tables) (hr : r ∈ t.rows) : OccT P d ⟨d, []⟩ [] none (.sizeOf t.measure r.name)
  | part {d : Nat} {Γ : Scope} {oe : List Expr} {ow : Option Nat} {e p : Expr}
      (ho : OccT P d Γ oe ow e) (hp : p ∈ e.parts) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) :
      OccT P d Γ oe ow p
  | operand {d : Nat} {Γ : Scope} {oe : List Expr} {ow : Option Nat} {e l b : Expr}
      (ho : OccT P d Γ oe ow e) (hb : e.bodyOp? = some (l, b)) : OccT P d Γ oe ow l
  | body {d : Nat} {Γ : Scope} {oe : List Expr} {ow : Option Nat} {e l b : Expr} {E : Elem}
      (ho : OccT P d Γ oe ow e) (hb : e.bodyOp? = some (l, b)) (hT : Typed P Γ l (.list E)) {T₀ : Ty}
      (hty : Typed P (Γ.push (.elem E)) b T₀) : OccT P d (Γ.push (.elem E)) (e :: oe) ow b
  | fallback {d : Nat} {Γ : Scope} {oe : List Expr} {ow : Option Nat} {l : Nat} {f : Expr}
      (ho : OccT P d Γ oe ow (.given l (some f))) : OccT P d Γ oe ow f

/-- `π` is an occurrence tied to its frame, in a scope in which its expression has the type `T`. -/
def TyAt (P : Program) (A : Annotations) (π : Place) (T : Ty) : Prop :=
  ∃ Γ : Scope, OccT P π.frame.instance.definition Γ π.frame.operators π.frame.owner π.expr ∧
    FrameTyW P A π.frame Γ ∧ Typed P Γ π.expr T

/-- What an element of a list of rows (`Elem.row`) is at a place that does not change: ready with no
instance at `rowPath`, or pending at an expression of the type of a row. -/
def RowT (P : Program) (A : Annotations) : Thunk → Prop
  | .ready v => ∀ i, v = .inst i → i.path ≠ rowPath
  | .pending e Ψ => ∃ dd, TyAt P A ⟨Ψ, e⟩ (.elem (.row dd))

/-- What a value of the place `π` is when it does not change: not the instance at `rowPath` where the
expression has the type of a row, and a list of elements that are `RowT` where it has the type of a list
of rows. -/
def RowOk (P : Program) (A : Annotations) (π : Place) (v : Value) : Prop :=
  (∀ dd, TyAt P A π (.elem (.row dd)) → ∀ i, v = .inst i → i.path ≠ rowPath) ∧
    ∀ dd, TyAt P A π (.list (.row dd)) → ∀ ts, v.asList? = some ts → ∀ t ∈ ts, RowT P A t

mutual

/-- Every binder of the frame that is bound to an element of a list of rows is bound to one that is
`RowT`, and so for the frames of its thunks. -/
inductive CleanF (P : Program) (A : Annotations) : Frame → Prop where
  | mk {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} (hi : CleanI P A i)
      (hb : ∀ b ∈ bs, CleanT P A b.1.1)
      (hr : ∀ (k : Nat) (t : Thunk) (j : Nat) (op l b : Expr), bs[k]? = some ((t, j), op) → j ≠ 0 →
        op.bodyOp? = some (l, b) → ∀ dd, TyAt P A ⟨outside i bs ow k, l⟩ (.list (.row dd)) →
        RowT P A t) :
      CleanF P A (.mk i bs ow)

/-- `CleanF`, for the arguments of an instance. -/
inductive CleanI (P : Program) (A : Annotations) : Instance → Prop where
  | mk {d : Nat} {p : Key} {args : List (Nat × Thunk)} (h : ∀ x ∈ args, CleanT P A x.2) :
      CleanI P A (.mk d p args)

/-- `CleanF`, for a thunk. -/
inductive CleanT (P : Program) (A : Annotations) : Thunk → Prop where
  | ready {v : Value} (h : CleanV P A v) : CleanT P A (.ready v)
  | pending {e : Expr} {Ψ : Frame} (h : CleanF P A Ψ) : CleanT P A (.pending e Ψ)

/-- `CleanF`, for the instance or the elements of a value. -/
inductive CleanV (P : Program) (A : Annotations) : Value → Prop where
  | mk {v : Value} (hi : ∀ i, v = .inst i → CleanI P A i)
      (hl : ∀ ts, v.asList? = some ts → ∀ t ∈ ts, CleanT P A t) : CleanV P A v

end

/-- A good place of a world with late reads: one whose frame is clean (`CleanF`). -/
def GoodP (w : World) (A : Annotations) (π : Place) : Prop :=
  Ir.GoodP w A π ∧ (w.cut → CleanF w.ctx.prog A π.frame)

theorem goodP_of_not_cut {w : World} {A : Annotations} {π : Place} (h : ¬ w.cut)
    (hg : Ir.GoodP w A π) : GoodP w A π := ⟨hg, fun hc => absurd hc h⟩

theorem goodP_whole {w : Ir.World} {A : Annotations} {π : Place} :
    GoodP w.whole A π ↔ Ir.GoodP w A π := ⟨fun h => h.1, fun h => goodP_of_not_cut (fun h => h) h⟩

/-- The values and elements of the place are below it: every place in a world with no late read, and
the places that do not change in one that has them. -/
def World.Tight (w : World) (π : Place) : Prop := w.cut → ¬ w.Changes π

/-- `Rank.RankedWorld`, for a world with late reads. -/
structure RankedWorld (w : World) (A : Annotations) : Prop where
  read : ∀ {π ρ : Place}, GoodP w A π → MayRead' w π ρ → GoodP w A ρ ∧ μ w A ρ < μ w A π
  step : ∀ {M : Memo} {π : Place} {rs : List Place} {o : Outcome}, GoodP w A π →
    AStep w M π rs o → (∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') →
    ∀ r ∈ rs, GoodP w A r ∧ μ w A r < μ w A π
  operand : ∀ {Φ : Frame} {e l : Expr}, GoodP w A ⟨Φ, e⟩ →
    (e.bodyOp?.map (·.1) = some l ∨ e.picksFrom? = some l ∨ e = .unique l ∨ e = .index l) →
    GoodP w A ⟨Φ, l⟩ ∧ μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, e⟩
  project : ∀ {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty},
    GoodP w A ⟨Φ, .project e l ds ty⟩ →
    GoodP w A ⟨Φ, e⟩ ∧ μ w A ⟨Φ, e⟩ < μ w A ⟨Φ, .project e l ds ty⟩
  body : ∀ {Φ : Frame} {e l b : Expr}, GoodP w A ⟨Φ, e⟩ → e.bodyOp? = some (l, b) →
    GoodP w A ⟨Φ.extend e (.pending l Φ) 0, b⟩ ∧ μ w A ⟨Φ.extend e (.pending l Φ) 0, b⟩ < μ w A ⟨Φ, e⟩
  element : ∀ {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr},
    GoodP w A ⟨Φ, .binder k⟩ → Φ.bound[k]? = some ((.pending l Ψ, 0), op) →
    GoodP w A ⟨Ψ, l⟩ ∧ μ w A ⟨Ψ, l⟩ < μ w A ⟨Φ, .binder k⟩
  elem : ∀ {π : Place} {e : Expr} {Ψ : Frame}, GoodP w A π → ElemFrom w π (.pending e Ψ) →
    GoodP w A ⟨Ψ, e⟩ ∧ (w.Tight π → μ w A ⟨Ψ, e⟩ ≤ μ w A π)
  out : ∀ {π : Place} {o : Outcome}, GoodP w A π → MayOut w π o → w.Tight π → OutRk w A π o
  loose : ∀ {π : Place} {v : Value}, GoodP w A π → MayOut w π (.val v) → ∃ κ, GoodV w A κ v
  row : ∀ {π : Place} {v : Value}, w.cut → GoodP w A π → MayOut w π (.val v) → w.Tight π →
    RowOk w.ctx.prog A π v
  clean : ∀ {π : Place} {v : Value}, w.cut → GoodP w A π → MayOut w π (.val v) →
    CleanV w.ctx.prog A v

theorem tight_of_not_cut {w : World} (h : ¬ w.cut) (π : Place) : w.Tight π := fun h' => absurd h' h

theorem ranked_whole {w : Ir.World} {A : Annotations} (H : QueryDepthW.Rank.RankedWorld w A) :
    RankedWorld w.whole A where
  read hg h := (H.read hg.1 ((mayRead_whole w).mp h)).imp_left goodP_whole.mpr
  step hg h hr r hm := (H.step hg.1 ((astep_whole w).mp h)
    (fun r hr' o' hm => (mayOut_whole w).mp (hr r hr' o' hm)) r hm).imp_left goodP_whole.mpr
  operand hg h := (H.operand hg.1 h).imp_left goodP_whole.mpr
  project hg := (H.project hg.1).imp_left goodP_whole.mpr
  body hg h := (H.body hg.1 h).imp_left goodP_whole.mpr
  element hg h := (H.element hg.1 h).imp_left goodP_whole.mpr
  elem hg h := (H.elem hg.1 ((elemFrom_whole w).mp h)).imp goodP_whole.mpr fun h _ => h
  out hg h _ := H.out hg.1 ((mayOut_whole w).mp h)
  loose hg h := ⟨_, H.out hg.1 ((mayOut_whole w).mp h) _ rfl⟩
  row h := h.elim
  clean h := h.elim

end Late

end Lemma.Ir
