module
public import Specification.Ir.QueryAbs

/-! Layer 9 of the room (route B), CNT: **the places whose records' families `compute` adds to the
families of a record** (`FamStep`), and the families of a relation of records (`FamsAt`).

The Rust (`World::compute`, world.rs) gives the record of a place its own place when its rep is
`Top`, and adds the families of the records of: the places it reads whose value it passes on
(`pass_elements`, filtered by `flows`, Lean `Place.Flows`); the member of every instance a projection
reads (`member_elements`); the pending elements a pick takes from a `Top` list (`picked_elements`);
the first and last elements of `first` and `last` (`end_elements`); the elements `find` may find
(`find_elements`); the fallback of a `given` no argument binds and the request does not supply
(`fallback_elements`). No other read adds a family: a read that is not `Place.Flows` (an operand of
an operator, a condition, a key, a list itself) passes no family on.

`FamsAt` says that of a relation of records at every place it relates: each family of a record of
`τ` is `τ`, or a family of the record of a place `τ` reaches by one `FamStep`, with one record chosen
per place. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir

/-- The element rules that leave the instance of the place: the member at an instance of the
operand of a projection, and the pending elements that a pick, `first`, `last` or `find` recalls. -/
inductive ElemFar (w : World) : Place → Place → Prop where
  | member {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
      {D : Definition} {m : MemberDecl} (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) :
      ElemFar w ⟨Φ, .project e l ds ty⟩ ⟨j.frame l, m.expr⟩
  | picked {Φ : Frame} {x l e : Expr} {Ψ : Frame} (hx : x.picksFrom? = some l)
      (hl : ElemFrom w ⟨Φ, l⟩ (.pending e Ψ)) : ElemFar w ⟨Φ, x⟩ ⟨Ψ, e⟩
  | head {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk}
      (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some (.pending e Ψ :: ts)) :
      ElemFar w ⟨Φ, .first l⟩ ⟨Ψ, e⟩
  | tail {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk}
      (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
      (hlt : ts.getLast? = some (.pending e Ψ)) : ElemFar w ⟨Φ, .last l⟩ ⟨Ψ, e⟩
  | found {Φ : Frame} {l c e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {k : Nat}
      (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
      (hk : ts[k]? = some (.pending e Ψ)) : ElemFar w ⟨Φ, .find l c⟩ ⟨Ψ, e⟩

/-- The places whose records' families `compute` adds to the families of the record of `τ` (`srcs`
of `QueryRecord`, world.rs `elements`, `given_rules`): a place it reads whose value it passes on
(`passSrc`: `MayReadOwn` and `Place.Flows`), the member of an instance of the operand of a projection
and the pending elements a pick, `first`, `last` or `find` recalls (`ElemFar`: `memberSrc`,
`pickedSrc`, `endSrc`, `foundSrc`), and the fallback of a `given` no argument binds and the request
does not supply (`fallbackSrc`). -/
inductive FamStep (w : World) : Place → Place → Prop where
  | pass {τ ρ : Place} (h : MayReadOwn w τ ρ) (hf : Place.Flows τ ρ) : FamStep w τ ρ
  | far {τ ρ : Place} (h : ElemFar w τ ρ) : FamStep w τ ρ
  | fallback {Φ : Frame} {l : Nat} {e : Expr} (hb : Φ.instance.argument l = none)
      (hr : w.ctx.req (Φ.keyOf l) = none) : FamStep w ⟨Φ, .given l (some e)⟩ ⟨Φ, e⟩

/-- **The families of a relation of records, at every place it relates**: a family of a record `a`
of `τ` is `τ`, or a family of the record `f ρ` (one per place) of a place `ρ` that `τ` reaches by
one `FamStep`. -/
def FamsAt (w : World) (rec : Place → ARec → Prop) : Prop :=
  ∀ τ a, rec τ a → ∃ f : Place → ARec, ∀ σ ∈ a.families,
    σ = τ ∨ ∃ ρ, FamStep w τ ρ ∧ rec ρ (f ρ) ∧ σ ∈ (f ρ).families

/-- The families of a record, as a set. -/
def FamS (a : ARec) : Set Place := {σ | σ ∈ a.families}

/-- The `FamStep`s from a place `⟨Φ, e⟩`: by its expression. -/
theorem famStep_cases {w : World} {Φ : Frame} {e : Expr} {ρ : Place} (h : FamStep w ⟨Φ, e⟩ ρ) :
    (MayReadOwn w ⟨Φ, e⟩ ρ ∧ Place.Flows ⟨Φ, e⟩ ρ) ∨ ElemFar w ⟨Φ, e⟩ ρ ∨
      ∃ l x, e = .given l (some x) ∧ ρ = ⟨Φ, x⟩ ∧ Φ.instance.argument l = none ∧
        w.ctx.req (Φ.keyOf l) = none := by
  cases h with
  | pass h hf => exact Or.inl ⟨h, hf⟩
  | far h => exact Or.inr (Or.inl h)
  | fallback hb hr => exact Or.inr (Or.inr ⟨_, _, rfl, rfl, hb, hr⟩)

/-- A place whose expression passes nothing on (no `Place.Flows`), is no projection, pick or
`given`, has no `FamStep`. -/
theorem famStep_none {w : World} {Φ : Frame} {e : Expr}
    (hf : ∀ ρ, ¬ Place.Flows ⟨Φ, e⟩ ρ) (hx : e.picksFrom? = none)
    (hp : ∀ x l ds ty, e ≠ .project x l ds ty) (hg : ∀ l fb, e ≠ .given l fb) (ρ : Place) :
    ¬ FamStep w ⟨Φ, e⟩ ρ := by
  intro h
  rcases famStep_cases h with ⟨-, h⟩ | h | ⟨l, x, rfl, -⟩
  · exact hf ρ h
  · cases h with
    | member => exact hp _ _ _ _ rfl
    | picked hx' => rw [hx] at hx'; cases hx'
    | head => simp [Expr.picksFrom?] at hx
    | tail => simp [Expr.picksFrom?] at hx
    | found => simp [Expr.picksFrom?] at hx
  · exact hg _ _ rfl

/-- A `FamStep` of a place that is no projection, pick or `given` is a read it passes on. -/
theorem famStep_flows {w : World} {Φ : Frame} {e : Expr} {ρ : Place} (hx : e.picksFrom? = none)
    (hp : ∀ x l ds ty, e ≠ .project x l ds ty) (hg : ∀ l fb, e ≠ .given l fb)
    (h : FamStep w ⟨Φ, e⟩ ρ) : MayReadOwn w ⟨Φ, e⟩ ρ ∧ Place.Flows ⟨Φ, e⟩ ρ := by
  rcases famStep_cases h with h | h | ⟨l, x, rfl, -⟩
  · exact h
  · cases h with
    | member => exact absurd rfl (hp _ _ _ _)
    | picked hx' => rw [hx] at hx'; cases hx'
    | head => simp [Expr.picksFrom?] at hx
    | tail => simp [Expr.picksFrom?] at hx
    | found => simp [Expr.picksFrom?] at hx
  · exact absurd rfl (hg _ _)

end Lemma.Link.RoomCount
