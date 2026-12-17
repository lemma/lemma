module
public import Proofs.FiniteComplete

/-! Theorem 2, the answer exists: the assignment from progress.

A set of places `Fr` (the framed places), an invariant `Ok` of the outcomes of places, and a
well-founded order `Lower` give an assignment of outcomes (`WeakAssignment`) when
* (progress) a framed place whose lower framed places have outcomes that satisfy the invariant has a
  rule: a `Step` that reads only lower framed places and gives an outcome that satisfies the
  invariant, and
* (the memo obeys the rule: every outcome in it is given by a step from the memo; this holds for the
  assignment below when `Lower` is transitive), and
* (closure) a place swept in a memo that holds only framed places with outcomes that satisfy the
  invariant is framed.
The assignment is made by well-founded recursion on `Lower`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- What progress says of a place: the rule of a framed place reads lower framed places, from a memo that
holds, below the place, outcomes that satisfy the invariant. -/
def Progress (c : Ctx) (Fr : Place → Prop) (Ok : Place → Outcome → Prop)
    (Lower : Place → Place → Prop) : Prop :=
  ∀ π, Fr π → ∀ M : Memo, (∀ π', ¬ Lower π' π → M π' = none) →
    (∀ π' o, M π' = some o → Fr π' ∧ Ok π' o) →
    (∀ π', Fr π' → Lower π' π → ∃ o, M π' = some o) →
    (∀ π' o, M π' = some o → ∃ rs, Step c M π' rs o) →
    ∃ rs o, Step c M π rs o ∧ Ok π o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r

/-- What closure says: the places swept in a memo of framed places with outcomes that satisfy the
invariant are framed. -/
def SweptFramed (c : Ctx) (Fr : Place → Prop) (Ok : Place → Outcome → Prop) : Prop :=
  ∀ M : Memo, (∀ π o, M π = some o → Fr π ∧ Ok π o) → ∀ π, Swept c M π → Fr π

theorem weak_of_progress {c : Ctx} {Fr : Place → Prop} {Ok : Place → Outcome → Prop}
    {Lower : Place → Place → Prop} (hwf : WellFounded Lower) (htr : ∀ a b d, Lower a b → Lower b d → Lower a d)
    (hprog : Progress c Fr Ok Lower) (hclo : SweptFramed c Fr Ok) :
    ∃ G : Memo, WeakAssignment c Lower G ∧ (∀ π o, G π = some o → Fr π ∧ Ok π o) ∧
      ∀ π, Fr π → G π ≠ none := by
  -- the rule of a place, from the outcomes below it
  let rule : Place → (Place → Option Outcome) → Option Outcome := fun π rec =>
    if hf : Fr π then
      if hx : ∃ p : List Place × Outcome,
          Step c rec π p.1 p.2 ∧ Ok π p.2 ∧ ∀ r ∈ p.1, Lower r π ∧ Fr r then
        some (Classical.choose hx).2
      else none
    else none
  let G : Memo := hwf.fix (fun π rec => rule π (fun π' => if h : Lower π' π then rec π' h else none))
  have hG : ∀ π, G π = rule π (fun π' => if Lower π' π then G π' else none) := by
    intro π
    show hwf.fix _ π = _
    rw [hwf.fix_eq]
    congr 1
  have hFr : ∀ π o, G π = some o → Fr π := by
    intro π o ho
    by_cases hf : Fr π
    · exact hf
    · rw [hG π] at ho
      simp [rule, hf] at ho
  have main : ∀ π, Fr π → ∃ o, G π = some o ∧ Ok π o ∧
      ∃ rs, Step c G π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
    intro π
    induction π using hwf.induction with
    | _ π ih =>
      intro hf
      let M : Memo := fun π' => if Lower π' π then G π' else none
      have hM1 : ∀ π', ¬ Lower π' π → M π' = none := fun π' h => by simp [M, h]
      have hM2 : ∀ π', Fr π' → Lower π' π → ∃ o, M π' = some o := by
        intro π' hf' hl
        obtain ⟨o, ho, -⟩ := ih π' hl hf'
        exact ⟨o, by simp [M, hl, ho]⟩
      have hM3 : ∀ π' o, M π' = some o → Fr π' ∧ Ok π' o := by
        intro π' o ho
        by_cases hl : Lower π' π
        · have hg : G π' = some o := by simpa [M, hl] using ho
          have hf' : Fr π' := hFr π' o hg
          obtain ⟨o', ho', hok, -⟩ := ih π' hl hf'
          rw [hg] at ho'
          cases ho'
          exact ⟨hf', hok⟩
        · simp [M, hl] at ho
      have hM4 : ∀ π' o, M π' = some o → ∃ rs, Step c M π' rs o := by
        intro π' o ho
        by_cases hl : Lower π' π
        · have hg : G π' = some o := by simpa [M, hl] using ho
          have hf' : Fr π' := hFr π' o hg
          obtain ⟨o', ho', -, rs, hs, hr⟩ := ih π' hl hf'
          rw [hg] at ho'
          cases ho'
          refine ⟨rs, Step.congr hs ?_⟩
          intro r hrr
          have := htr _ _ _ (hr r hrr).1 hl
          simp [M, this]
        · simp [M, hl] at ho
      obtain ⟨rs0, o0, hs0, hok0, hr0⟩ := hprog π hf M hM1 hM3 hM2 hM4
      have hx : ∃ p : List Place × Outcome,
          Step c (fun π' => if Lower π' π then G π' else none) π p.1 p.2 ∧ Ok π p.2 ∧
            ∀ r ∈ p.1, Lower r π ∧ Fr r := ⟨(rs0, o0), hs0, hok0, hr0⟩
      have hG' : G π = some (Classical.choose hx).2 := by
        rw [hG π]
        simp only [rule, hf, hx, dite_true]
      obtain ⟨hs, hok, hr⟩ := Classical.choose_spec hx
      refine ⟨_, hG', hok, (Classical.choose hx).1, ?_, hr⟩
      refine Step.congr hs ?_
      intro r hrr
      have hl := (hr r hrr).1
      simp [hl]
  have hall : ∀ π o, G π = some o → Fr π ∧ Ok π o := by
    intro π o ho
    by_cases hf : Fr π
    · obtain ⟨o', ho', hok, -⟩ := main π hf
      rw [ho] at ho'
      cases ho'
      exact ⟨hf, hok⟩
    · rw [hG π] at ho
      simp [rule, hf] at ho
  refine ⟨G, ⟨hwf, ?_, ?_⟩, hall, fun π hf => ?_⟩
  · intro π o ho
    obtain ⟨hf, -⟩ := hall π o ho
    obtain ⟨o', ho', -, rs, hs, hr⟩ := main π hf
    rw [ho] at ho'
    cases ho'
    refine ⟨rs, hs, fun r hrr => ⟨(hr r hrr).1, ?_⟩⟩
    obtain ⟨o'', ho'', -⟩ := main r (hr r hrr).2
    rw [ho'']; simp
  · intro π hsw
    have hf := hclo G hall π hsw
    obtain ⟨o, ho, -⟩ := main π hf
    rw [ho]; simp
  · obtain ⟨o, ho, -⟩ := main π hf
    rw [ho]; simp

end Lemma.Ir
