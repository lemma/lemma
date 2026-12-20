module
public import Proofs.AnswerAssign
public import Proofs.TypeSound.Main5

/-! Theorem 2, the answer exists: the assembly from progress.

What is left of theorem 2 is a well-founded order on places for which the rule of
every framed place has a step, from a memo of typed outcomes below it, that reads only lower framed
places. Everything else is proven: the typed outcomes and the framing of what a step reads
(`stepSound`, `stepFramed`), the closure of the swept places (`swept_framed`), the assignment of
outcomes by recursion on the order (`weak_of_progress`), and the answer from the assignment, with its
length within the bound (`answer_of_weak`, `answerWithinBound`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- An outcome of a place that is typed by the types of its expression, and the place of a literal
number has that number: the invariant of the memo of an answer (`SoundIn`, `LitMemo`). -/
def OkO (c : Ctx) (A : Annotations) (π : Place) (o : Outcome) : Prop :=
  (∀ (d : Nat) (Γ : Scope) (a : Ann) (T : Ty),
    FrameTy c.prog A π.frame Γ → Occ c.prog A d Γ π.expr a → Typed c.prog Γ π.expr T →
    OutcomeTy c.prog A π.frame T o) ∧
  (∀ (Φ : Frame) (q : ℚ), π = ⟨Φ, .number q⟩ → o = .val (.num q)) ∧
  ∀ (Φ : Frame) (m u : Nat) (v : Value), π = ⟨Φ, .sizeOf m u⟩ → o = .val v →
    ∃ q, numOf v = some q ∧ 0 < q

theorem OkO.sound {c : Ctx} {A : Annotations} {M : Memo}
    (h : ∀ π o, M π = some o → OkO c A π o) : SoundIn c A M :=
  fun π o ho => (h π o ho).1

theorem OkO.lit {c : Ctx} {A : Annotations} {M : Memo}
    (h : ∀ π o, M π = some o → OkO c A π o) : LitMemo M :=
  fun Φ q o ho => (h _ o ho).2.1 Φ q rfl

/-- The outcome of a step is typed. -/
theorem okO_of_step {c : Ctx} {A : Annotations} {M : Memo} {π : Place}
    {rs : List Place} {o : Outcome} (hS : StructuralSetup c A) (hfr : FramedG c A π)
    (hmo : ∀ π' o', M π' = some o' → OkO c A π' o') (hs : Step c M π rs o) : OkO c A π o := by
  rcases π with ⟨Φ, e⟩
  rcases hfr with ⟨d, Γ, a, hF', hocc, T, ht⟩ | ⟨m, u, j, hp, hj, hsz⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro d' Γ' a' T' hF'' hocc' ht'
      exact stepSound (infra) (families) ⟨hS, hF'', OkO.sound hmo, OkO.lit hmo⟩ hocc' ht' hs
    · intro Φ' q hq
      cases hq
      cases hs
      rfl
    · intro Φ' m u v hq
      cases hq
      exact absurd trivial (Typed.not_sizeOf ht)
  · simp only [Place.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    refine ⟨?_, ?_, ?_⟩
    · intro d' Γ' a' T' hF'' hocc' ht'
      exact absurd trivial (Typed.not_sizeOf ht')
    · intro Φ' q hq
      simp at hq
    · intro Φ' m' u' v hq hov
      simp only [Place.mk.injEq, Expr.sizeOf.injEq] at hq
      obtain ⟨-, rfl, rfl⟩ := hq
      cases hs with
      | sizeOf hΦ hD he h ho =>
        subst hov
        obtain ⟨q, hq, hpos, -⟩ := sizeOut_val ho
        exact ⟨q, hq, hpos⟩

end Lemma.Ir
