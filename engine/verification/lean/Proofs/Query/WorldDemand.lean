module

public import Proofs.Query.WorldStep
public import Proofs.QueryRankStepGiven

/-! **The order of the demand** (`ν`): what a rule of a good place reads, or takes as a premise, is
good and below the place. A leaf (`LeafW`) reads nothing (`leaf_noRead`), so a place that reads is
above every leaf; every other read is below in the measure `μ` (`RankedWorld`). -/

@[expose] public section

namespace Lemma.Link.WorldEnsure

open Classical

open Lemma.Ir Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank

variable {w : Late.World} {A : Annotations}

/-! ## Leaves read nothing -/

/-- A supplied value of a type of a list of rows or instances reads nothing. -/
theorem readsSup_rows {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rr : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rr o)
    (hT : ∃ E, T = .list E ∧ ¬ E.NoInstance) : rr = [] := by
  cases h with
  | wrong => rfl
  | bool => rfl
  | num => rfl
  | text => rfl
  | amount => obtain ⟨E, hE, -⟩ := hT; cases hE
  | ratio => rfl
  | range => obtain ⟨E, hE, -⟩ := hT; cases hE
  | list hs =>
    obtain ⟨E, hE, hN⟩ := hT
    cases hE
    cases hs with
    | list he => exact absurd he hN
  | rowsInst => rfl
  | rowsRow => rfl

/-- A value of the shape of a `given` that is a leaf names no unit. -/
theorem leaf_names {Φ : Frame} {l : Nat} {fb : Option Expr} (hL : LeafW w ⟨Φ, .given l fb⟩)
    {D : Definition} {m : MemberDecl} {rv : ReqVal} {f : Key × Nat × Nat × Int}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hsh : Shape w.ctx Φ.instance.definition l m.ty rv) (hf : rv.Names f) : False := by
  obtain ⟨-, D', m', dd, hD', hm', hty, -⟩ := RKP.leaf_given hL
  rw [hD] at hD'
  cases hD'
  rw [hm] at hm'
  cases hm'
  have h2 := (RKP.shape_names hsh hf).2 dd
  rcases hty with h1 | h1
  · exact h2.1 h1
  · exact h2.2 h1

/-- A `given` that is a leaf reads nothing. -/
theorem leaf_given_noRead {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hL : LeafW w ⟨Φ, .given l fb⟩) {ρ : Place} (h : Late.MayRead' w ⟨Φ, .given l fb⟩ ρ) : False := by
  obtain ⟨hb, D, m, dd, hD, hm, hty, hrq⟩ := RKP.leaf_given hL
  cases h with
  | step hA _ hρ =>
    cases hA with
    | step hs _ _ =>
      cases hs with
      | givenBound hb' _ =>
        rw [hb] at hb'
        cases hb'
      | givenSupplied _ hD' hm' _ hRS =>
        rw [hD] at hD'
        cases hD'
        rw [hm] at hm'
        cases hm'
        have := readsSup_rows hRS (by
          rcases hty with h1 | h1
          · exact ⟨_, h1, fun h => h⟩
          · exact ⟨_, h1, fun h => h⟩)
        subst this
        simp at hρ
      | givenFallback _ hr _ =>
        rcases hrq with ⟨n, hn⟩ | hfb
        · rw [show Φ.keyOf l = Φ.instance.path ++ [.label l] from rfl, hr] at hn
          cases hn
        · cases hfb
      | givenPresent => simp at hρ
    | supplied => simp at hρ
    | openReads _ hD' hm' _ hsh hf _ => exact leaf_names hL hD' hm' hsh hf
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
  | listOf hb' => simp [Expr.bodyOp?] at hb'
  | body hb' => simp [Expr.bodyOp?] at hb'
  | pick hx => simp [Expr.picksFrom?] at hx
  | keyElem hx => rcases hx with hx | hx <;> cases hx
  | keyPlace hx => rcases hx with hx | hx <;> cases hx
  | supplied _ hD' hm' _ hsh hf _ _ => exact leaf_names hL hD' hm' hsh hf

/-- An application reads nothing. -/
theorem apply_noRead {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} {ρ : Place}
    (h : Late.MayRead' w ⟨Φ, .apply f n args⟩ ρ) : False := by
  cases h with
  | step hA _ hρ =>
    cases hA with
    | step hs _ _ =>
      cases hs with
      | apply => simp at hρ
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
  | listOf hb' => simp [Expr.bodyOp?] at hb'
  | body hb' => simp [Expr.bodyOp?] at hb'
  | pick hx => simp [Expr.picksFrom?] at hx
  | keyElem hx => rcases hx with hx | hx <;> cases hx
  | keyPlace hx => rcases hx with hx | hx <;> cases hx

/-- **A leaf reads nothing.** -/
theorem leaf_noRead {π ρ : Place} (hL : LeafW w π) (h : Late.MayRead' w π ρ) : False := by
  obtain ⟨Φ, e⟩ := π
  rcases id hL with ⟨f, n, args, he⟩ | ⟨l, fb, D, m, dd, he, -⟩
  · simp only at he
    subst he
    exact apply_noRead h
  · simp only at he
    subst he
    exact leaf_given_noRead hL h

/-! ## Below a place -/

theorem ν_lt_leaf {σ ρ : Place} (hl : LeafW w σ) (hnl : ¬ LeafW w ρ) : ν w A σ < ν w A ρ := by
  unfold ν
  simp [hl, hnl, Prod.Lex.toLex_lt_toLex]

theorem ν_lt_μ {σ ρ : Place} (hl : ¬ LeafW w σ) (hl' : ¬ LeafW w ρ) (hr : μ w A σ < μ w A ρ) :
    ν w A σ < ν w A ρ := by
  unfold ν
  simp [hl, hl', Prod.Lex.toLex_lt_toLex, hr]

/-- The place `ρ` is good and below `π` in the order of the demand, in a frame that satisfies every
check that the frame of `π` does. -/
def Below (w : Late.World) (A : Annotations) (π ρ : Place) : Prop :=
  Late.GoodP w A ρ ∧ ν w A ρ < ν w A π ∧ Late.Within w A π ρ

theorem below_of_mu {π ρ : Place} (hnl : ¬ LeafW w π) (h : Late.GoodP w A ρ ∧ μ w A ρ < μ w A π)
    (hW : Late.Within w A π ρ) : Below w A π ρ := by
  refine ⟨h.1, ?_, hW⟩
  by_cases hl : LeafW w ρ
  · exact ν_lt_leaf hl hnl
  · exact ν_lt_μ hl hnl h.2

/-- A place read is below the place. -/
theorem below_read (H : Late.RankedWorld w A) {π ρ : Place} (hg : Late.GoodP w A π) (h : Late.MayRead' w π ρ) :
    Below w A π ρ :=
  below_of_mu (fun hl => leaf_noRead hl h) (H.read hg h) (Late.within_read H hg h)

theorem not_leaf_of {π : Place} (h1 : ∀ f n args, π.expr ≠ .apply f n args)
    (h2 : ∀ l fb, π.expr ≠ .given l fb) : ¬ LeafW w π := by
  rintro (⟨f, n, args, h⟩ | ⟨l, fb, D, m, dd, h, -⟩)
  · exact h1 f n args h
  · exact h2 l fb h

/-- The list operand of a list operator is below it. -/
theorem below_operand (H : Late.RankedWorld w A) {Φ : Frame} {e l : Expr} (hg : Late.GoodP w A ⟨Φ, e⟩)
    (h : e.bodyOp?.map (·.1) = some l ∨ e.picksFrom? = some l ∨ e = .unique l ∨ e = .index l) :
    Below w A ⟨Φ, e⟩ ⟨Φ, l⟩ := by
  refine below_of_mu (not_leaf_of ?_ ?_) (H.operand hg h) .same <;> intros <;> rintro (rfl : e = _) <;>
    simp [Expr.bodyOp?, Expr.picksFrom?] at h

/-- The operand of a projection is below it. -/
theorem below_project (H : Late.RankedWorld w A) {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat}
    {ty : Ty} (hg : Late.GoodP w A ⟨Φ, .project e l ds ty⟩) :
    Below w A ⟨Φ, .project e l ds ty⟩ ⟨Φ, e⟩ :=
  below_of_mu (not_leaf_of (by simp) (by simp)) (H.project hg) .same

/-- The body at the unknown element is below the list operator. -/
theorem below_body (H : Late.RankedWorld w A) {Φ : Frame} {e l b : Expr} (hg : Late.GoodP w A ⟨Φ, e⟩)
    (h : e.bodyOp? = some (l, b)) (hp : Late.MayBePresent w ⟨Φ, l⟩) :
    Below w A ⟨Φ, e⟩ ⟨Φ.extend e (.pending l Φ) 0, b⟩ := by
  refine below_of_mu (not_leaf_of ?_ ?_) (H.body hg h) (Late.within_body hg h hp) <;> intros <;> rintro (rfl : e = _) <;>
    simp [Expr.bodyOp?] at h

/-- The list of an unknown element is below it. -/
theorem below_element (H : Late.RankedWorld w A) {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame}
    {op : Expr} (hg : Late.GoodP w A ⟨Φ, .binder k⟩)
    (h : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) : Below w A ⟨Φ, .binder k⟩ ⟨Ψ, l⟩ :=
  below_of_mu (not_leaf_of (by simp) (by simp)) (H.element hg h) (Late.within_element h)

/-- A leaf that a good place which is none needs is below it. -/
theorem below_leaf {π ρ : Place} (hnl : ¬ LeafW w π) (hg : Late.GoodP w A ρ) (hl : LeafW w ρ)
    (hW : Late.Within w A π ρ) : Below w A π ρ :=
  ⟨hg, ν_lt_leaf hl hnl, hW⟩

end Lemma.Link.WorldEnsure
