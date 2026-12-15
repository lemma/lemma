module
public import Proofs.QueryRankBase

/-! Part R of the finite world (`sim_plan.md` section F): the fields `operand`, `body` and `element`
of `RankedWorld`, which follow from the program alone: the list operand of a good place and its body
at the unknown element are good and below it, and so is the list that a binder at the position `0`
is bound to. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations} {L : Limits}

/-- The list operand of a tied list operator, in its frame, is tied below it. -/
theorem operand_lt (H : TS.Hyp w A L) {Φ : Frame} {e l b : Expr} (hb : e.bodyOp? = some (l, b))
    (hne : ∃ r l, TiedW w A ⟨Φ, e⟩ r l) (hnl : ¬ LeafW w ⟨Φ, e⟩) :
    (∃ r l', TiedW w A ⟨Φ, l⟩ r l') ∧ μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, e⟩ := by
  have hR := H.setup.planned.haccepted.hranked
  have hse := Expr.not_sizeOf_of_bodyOp hb
  have hpt : ∀ r l', TiedW w A ⟨Φ, e⟩ r l' → ∃ pa : Ann, TiedW w A ⟨Φ, l⟩ pa.rank pa.layer ∧
      (pa.rank < r ∨ (pa.rank = r ∧ pa.layer < l')) := by
    intro r l' h
    obtain ⟨d, Γ, ns, ops, a, hd, hocc, hF, h1, h2⟩ := tiedW_inv hse h
    have hr := hocc.ranked hR
    have hl := hr.length_eq
    rw [Expr.parts_of_bodyOp hb] at hl
    obtain ⟨al, ab, hp⟩ : ∃ al ab, a.parts = [al, ab] := by
      match hp : a.parts, hl with
      | [x, y], _ => exact ⟨x, y, rfl⟩
    refine ⟨al, tiedW_of (hocc.operand_not_sizeOf H.setup hb).1 hd (OccR.operand hocc hb hp) hF, ?_⟩
    subst h1 h2
    exact (hr.body_inv hb hp).1
  obtain ⟨r, l', h⟩ := hne
  obtain ⟨pa, hpa, -⟩ := hpt r l' h
  refine ⟨⟨_, _, hpa⟩, mu_lt ⟨r, l', h⟩ hnl fun r l' h => ?_⟩
  obtain ⟨pa, hpa, hb'⟩ := hpt r l' h
  refine ⟨_, _, hpa, ?_⟩
  rcases hb' with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inl ⟨h1, rfl, h2⟩))

/-- The body of a tied list operator, in its frame extended at the position `0` by its list, is tied
below it. -/
theorem body_lt (H : TS.Hyp w A L) {Φ : Frame} {e l b : Expr} (hb : e.bodyOp? = some (l, b))
    (hne : ∃ r l, TiedW w A ⟨Φ, e⟩ r l) (hnl : ¬ LeafW w ⟨Φ, e⟩) :
    (∃ r l', TiedW w A ⟨Φ.extend e (.pending l Φ) 0, b⟩ r l') ∧
      μ w A ⟨Φ.extend e (.pending l Φ) 0, b⟩ < μ w A ⟨Φ, e⟩ := by
  have hR := H.setup.planned.haccepted.hranked
  have hse := Expr.not_sizeOf_of_bodyOp hb
  have hpt : ∀ r l', TiedW w A ⟨Φ, e⟩ r l' → ∃ pa : Ann,
      TiedW w A ⟨Φ.extend e (.pending l Φ) 0, b⟩ pa.rank pa.layer ∧
      (pa.rank < r ∨ (pa.rank = r ∧ pa.layer < l')) := by
    intro r l' h
    obtain ⟨d, Γ, ns, ops, a, hd, hocc, hF, h1, h2⟩ := tiedW_inv hse h
    have hr := hocc.ranked hR
    have hl := hr.length_eq
    rw [Expr.parts_of_bodyOp hb] at hl
    obtain ⟨al, ab, hp⟩ : ∃ al ab, a.parts = [al, ab] := by
      match hp : a.parts, hl with
      | [x, y], _ => exact ⟨x, y, rfl⟩
    obtain ⟨-, hbb, E, T₀, hT, hty, hrb⟩ := hr.body_inv hb hp
    have hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a := ⟨hocc.toOcc, hF⟩
    have hF' : FrameTyW w.ctx.prog A (Φ.extend e (.pending l Φ) 0) (Γ.push (.elem E)) (0 :: ns) :=
      TS.frameW_extend_zero 0 hF (TS.operand_thunk H hP hb hT _ rfl) (TS.elem_wf H hP hT)
    have hocc' : OccR w.ctx.prog A d (Γ.push (.elem E)) (0 :: ns) ((al.rank, al.layer) :: ops)
        (Φ.extend e (.pending l Φ) 0).operators (Φ.extend e (.pending l Φ) 0).owner b ab := by
      have h1 : (Φ.extend e (.pending l Φ) 0).operators = e :: Φ.operators := by
        simp [Frame.extend, Frame.operators, Frame.bound]
      have h2 : (Φ.extend e (.pending l Φ) 0).owner = Φ.owner := by
        simp [Frame.extend, Frame.owner]
      rw [h1, h2]
      exact OccR.body hocc hb hp hT hty hrb
    refine ⟨ab, tiedW_of (hocc.operand_not_sizeOf H.setup hb).2 hd hocc' hF', ?_⟩
    subst h1 h2
    exact hbb
  obtain ⟨r, l', h⟩ := hne
  obtain ⟨pa, hpa, -⟩ := hpt r l' h
  refine ⟨⟨_, _, hpa⟩, mu_lt ⟨r, l', h⟩ hnl fun r l' h => ?_⟩
  obtain ⟨pa, hpa, hb'⟩ := hpt r l' h
  refine ⟨_, _, hpa, ?_⟩
  rcases hb' with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inl ⟨h1, rfl, h2⟩))

end Rank

end QueryDepthW

end Lemma.Ir
