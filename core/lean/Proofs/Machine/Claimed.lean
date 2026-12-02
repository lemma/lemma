module
public import Proofs.Machine.SweepPlace

/-! Package M (the machine): every entry of the answer is for a place of a kind, or read by a later
one (the last conjunct of `EvalLaw` and of `SweepLaw`), kept by the runs from a place. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- Every entry is for a place of the kind `S`, or read by a later entry. -/
def Claimed (S : Place → Prop) (es : List Entry) : Prop :=
  ∀ (i : Nat) (e : Entry), es[i]? = some e → S e.place ∨ ReadLater es i

/-- Every entry is for a swept place (of the memo of the entries), or read by a later entry. -/
def ClaimedSwept (c : Ctx) (es : List Entry) : Prop :=
  ∀ (i : Nat) (e : Entry), es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i

theorem claimed_extend {S : Place → Prop} {c : Ctx} {E es0 es : List Entry} {π0 : Place}
    (hS : S π0) (h : Claimed S es0) (hdone : RunDone c E es0 es π0) : Claimed S es := by
  obtain ⟨new, hnew⟩ := hdone.2.1
  intro i e he
  by_cases hi : i < es0.length
  · have he0 : es0[i]? = some e := by
      rw [hnew, List.getElem?_append_left hi] at he; exact he
    rcases h i e he0 with h1 | h1
    · exact Or.inl h1
    · right
      rw [hnew]
      exact h1.append new
  · rcases hdone.2.2.2.2 i e he (by omega) with h1 | h1
    · exact Or.inl (h1 ▸ hS)
    · exact Or.inr h1

theorem claimedSwept_extend {c : Ctx} {E es0 es : List Entry} {π0 : Place}
    (hS : Swept c (Memo.ofEntries es0) π0) (h : ClaimedSwept c es0)
    (hdone : RunDone c E es0 es π0) : ClaimedSwept c es := by
  obtain ⟨new, hnew⟩ := hdone.2.1
  have hle : Memo.Le (Memo.ofEntries es0) (Memo.ofEntries es) := by
    rw [hnew]; exact ofEntries_le_append es0 new
  intro i e he
  by_cases hi : i < es0.length
  · have he0 : es0[i]? = some e := by
      rw [hnew, List.getElem?_append_left hi] at he; exact he
    rcases h i e he0 with h1 | h1
    · exact Or.inl (Swept.mono hle h1)
    · right
      rw [hnew]
      exact h1.append new
  · rcases hdone.2.2.2.2 i e he (by omega) with h1 | h1
    · exact Or.inl (h1 ▸ Swept.mono hle hS)
    · exact Or.inr h1

end Lemma.Machine
