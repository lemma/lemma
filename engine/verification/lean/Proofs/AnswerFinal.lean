module
public import Proofs.AnswerAssign
public import Proofs.TypeSound.Main5

/-! Theorem 2, the answer exists: the assembly from progress.

`ProgressExists` is what is left of theorem 2: a well-founded order on places for which the rule of
every framed place has a step, from a memo of typed outcomes below it, that reads only lower framed
places. Everything else is proven: the typed outcomes and the framing of what a step reads
(`stepSound`, `stepFramed`), the closure of the swept places (`swept_framed`), the assignment of
outcomes by recursion on the order (`weak_of_progress`), and the answer from the assignment, with its
length within the bound (`answer_of_weak`, `answerWithinBound`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem scaleFactor_of_sizeTy {mode : LengthMode} {P : Program} {A : Annotations} {Φ : Frame}
    {v : Value} {m k : Nat} {q : ℝ} (h : ValTyFor mode P A Φ v (P.sizeTy m) k)
    (mag : v.magnitude = some q) (pos : 0 < q) : ∃ x, scaleFactor v = some x := by
  unfold Program.sizeTy at h
  split at h <;> cases h with
  | scalar ht =>
    cases v <;> simp_all [Value.OfElem, Value.magnitude, Value.countMagnitude, scaleFactor]
    rw [← mag] at pos; exact_mod_cast pos

/-- An outcome of a place that is typed by the types of its expression, and the place of a literal
number has that number: the invariant of the memo of an answer (`SoundIn`, `LitMemo`). -/
def OkO (c : Ctx) (A : Annotations) (π : Place) (o : Outcome) : Prop :=
  (∀ (d : Nat) (Γ : Scope) (a : Ann) (ns : List Nat) (T : Ty),
    FrameTyFor .structural c.prog A π.frame Γ ns → Occ c.prog A d Γ ns π.expr a → Typed c.prog Γ π.expr T →
    OutcomeTyFor .structural c.prog A π.frame T a.length o) ∧
  (∀ (Φ : Frame) (q : ℚ), π = ⟨Φ, .number q⟩ → o = .val (.num q)) ∧
  ∀ (Φ : Frame) (m u : Nat) (v : Value), π = ⟨Φ, .sizeOf m u⟩ → o = .val v →
    ∃ x, scaleFactor v = some x

theorem OkO.sound {c : Ctx} {A : Annotations} {M : Memo}
    (h : ∀ π o, M π = some o → OkO c A π o) : SoundInFor .structural c A M :=
  fun π o ho => (h π o ho).1

theorem OkO.lit {c : Ctx} {A : Annotations} {M : Memo}
    (h : ∀ π o, M π = some o → OkO c A π o) : LitMemo M :=
  fun Φ q o ho => (h _ o ho).2.1 Φ q rfl

/-- The places swept in a memo of framed places with typed outcomes are framed. -/
theorem sweptFramed_okO {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    SweptFramed c (FramedGFor .structural c A) (OkO c A) := by
  intro M hM π hsw
  exact FramedG.of_typed (swept_framed (infraFor .structural) hS.structural.typed (OkO.sound fun π o ho => (hM π o ho).2) hsw)

/-- The outcome of a step is typed. -/
theorem okO_of_step {c : Ctx} {A : Annotations} {M : Memo} {π : Place}
    {rs : List Place} {o : Outcome} (hS : StructuralSetup c A) (hfr : FramedGFor .structural c A π)
    (hmo : ∀ π' o', M π' = some o' → OkO c A π' o') (hs : Step c M π rs o) : OkO c A π o := by
  rcases π with ⟨Φ, e⟩
  rcases hfr with ⟨d, Γ, a, ns, hF', hocc, T, ht⟩ | ⟨m, u, j, hp, hj, hsz⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro d' Γ' a' ns' T' hF'' hocc' ht'
      exact stepSound (L := ⟨0,0⟩) (infraFor .structural) (familiesFor .structural) ⟨hS, hF'', OkO.sound hmo, OkO.lit hmo⟩ hocc' ht' hs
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
    · intro d' Γ' a' ns' T' hF'' hocc' ht'
      exact absurd trivial (Typed.not_sizeOf ht')
    · intro Φ' q hq
      simp at hq
    · intro Φ' m' u' v hq hov
      simp only [Place.mk.injEq, Expr.sizeOf.injEq] at hq
      obtain ⟨-, rfl, rfl⟩ := hq
      cases hs with
      | sizeOf hΦ hD he h ho =>
        subst hov
        obtain ⟨q, hq, hpos, eq⟩ := sizeOut_val ho
        rw [eq] at h
        obtain ⟨t, r, ht, hr, -, -, rfl⟩ := Definition.size_spec he
        have typed := ((hS.typed.2.2 _ _ hD).2.2 t ht r hr).1
        have out := (hmo _ _ h).1 _ _ _ _ _ ((infraFor .structural).frameOfInstance _ _ _ hj).2
          (Occ.size hD ht hr) typed
        exact scaleFactor_of_sizeTy out hq hpos

/-- The reads of the rule of a framed place are framed and its outcome is typed, so that progress is
the existence of the step, with its reads below the place. -/
theorem progress_of_core {c : Ctx} {A : Annotations} (hS : StructuralSetup c A)
    {Lower : Place → Place → Prop}
    (hcore : ∀ π, FramedGFor .structural c A π → ∀ M : Memo, (∀ π', ¬ Lower π' π → M π' = none) →
      (∀ π' o, M π' = some o → FramedGFor .structural c A π' ∧ OkO c A π' o) →
      (∀ π', FramedGFor .structural c A π' → Lower π' π → ∃ o, M π' = some o) →
      (∀ π' o, M π' = some o → ∃ rs, Step c M π' rs o) →
      ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π) :
    Progress c (FramedGFor .structural c A) (OkO c A) Lower := by
  intro π hfr M h1 h3 h2 h4
  obtain ⟨rs, o, hs, hl⟩ := hcore π hfr M h1 h3 h2 h4
  have hmo : ∀ π' o', M π' = some o' → OkO c A π' o' := fun π' o' ho => (h3 π' o' ho).2
  refine ⟨rs, o, hs, okO_of_step hS hfr hmo hs, fun r hr => ⟨hl r hr, ?_⟩⟩
  rcases π with ⟨Φ, e⟩
  rcases hfr with ⟨d, Γ, a, ns, hF, hocc, T, ht⟩ | ⟨m, u, j, hp, hj, -⟩
  · exact stepFramed (L := ⟨0,0⟩) (framedFamiliesFor .structural) ⟨hS, hF, OkO.sound hmo, OkO.lit hmo⟩ hocc ht hs r hr
  · simp only [Place.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    cases hs with
    | sizeOf hΦ hD he h ho =>
      simp only [List.mem_singleton] at hr
      subst hr
      exact Or.inl (sizeRow_framed (L := ⟨0,0⟩) (infraFor .structural) hS hj hD he)

/-- What is left of theorem 2: for an accepted request there is a well-founded order on places for
which the rule of every framed place, from a memo of typed outcomes of framed places that is none
outside the places below it and has an outcome for every framed place below it, has a step that reads
only framed places below it, and whose outcome is typed (`Progress`). -/
def ProgressExists (c : Ctx) (A : Annotations) (L : Limits) : Prop :=
  Setup c A L → ∃ Lower : Place → Place → Prop, WellFounded Lower ∧ (∀ a b d, Lower a b → Lower b d → Lower a d) ∧
    Progress c (FramedGFor .structural c A) (OkO c A) Lower

/-- Theorem 2 from progress. -/
theorem answerExists_of_progress {c : Ctx} {A : Annotations} {L : Limits}
    (h : ProgressExists c A L) : AnswerExists c A L := by
  intro hS
  obtain ⟨Lower, hwf, htr, hp⟩ := h hS
  obtain ⟨G, hG, -, -⟩ := weak_of_progress hwf htr hp (sweptFramed_okO hS)
  exact answer_of_weak hS hG

/-- What is left of theorem 2, in its smallest form: a well-founded order on places for which the rule
of every framed place, from a memo of typed outcomes of framed places that is none outside the places
below it and has an outcome for every framed place below it, has a step that reads only places below
it. That the outcome of the step is typed and that the places it reads are framed are proven
(`progress_of_core`). -/
def CoreProgress (c : Ctx) (A : Annotations) (L : Limits) : Prop :=
  Setup c A L → ∃ Lower : Place → Place → Prop, WellFounded Lower ∧ (∀ a b d, Lower a b → Lower b d → Lower a d) ∧
    ∀ π, FramedGFor .structural c A π → ∀ M : Memo, (∀ π', ¬ Lower π' π → M π' = none) →
      (∀ π' o, M π' = some o → FramedGFor .structural c A π' ∧ OkO c A π' o) →
      (∀ π', FramedGFor .structural c A π' → Lower π' π → ∃ o, M π' = some o) →
      (∀ π' o, M π' = some o → ∃ rs, Step c M π' rs o) →
      ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π

/-- Theorem 2 from the smallest form of progress. -/
theorem answerExists_of_core {c : Ctx} {A : Annotations} {L : Limits}
    (h : CoreProgress c A L) : AnswerExists c A L :=
  answerExists_of_progress fun hS => by
    obtain ⟨Lower, hwf, htr, hc⟩ := h hS
    exact ⟨Lower, hwf, htr, progress_of_core hS.structural hc⟩

end Lemma.Ir
