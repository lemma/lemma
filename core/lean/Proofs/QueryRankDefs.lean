module
public import Proofs.QueryWorldTSDefs
public import Proofs.RankOcc

/-! Part R of the finite world (`sim_plan.md` section F), the definitions and the statement: the
measure `μ` of the places of the world, the places that are good (`GoodP`: tied to their frame, with
frames, instances and values whose thunks are below what binds or holds them), and `RankedWorld`: every
place that a rule at a good place reads, or takes as a premise, is good and below it. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

/-- The values of an outcome of a place are below it. -/
def OutRk (w : World) (A : Annotations) (π : Place) (o : Outcome) : Prop :=
  ∀ v, o = .val v → GoodV w A π v

/-- Part R: every place that a rule at a good place reads, or takes as a premise, is good and below
it (`π` itself only for `free`, `split` and `ElemFrom.list`; the operand of a projection for
`ElemFrom.member`), and `w.Changes` is consulted only at
the list operand, below the place. -/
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
    GoodP w A ⟨Ψ, e⟩ ∧ μ w A ⟨Ψ, e⟩ ≤ μ w A π
  out : ∀ {π : Place} {o : Outcome}, GoodP w A π → MayOut w π o → OutRk w A π o

end Rank

end QueryDepthW

end Lemma.Ir
