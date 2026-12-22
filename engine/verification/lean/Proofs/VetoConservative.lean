module
public import Proofs.Machine.TypedFacts
public import Proofs.PlacedLaw
public import Proofs.FinalIsFinal
public import Proofs.ExecutionSchedule

/-! A program with no inspection among its annotated occurrences cannot
reach the inspection rule, including through an instance, binder or unit. -/

@[expose] public section

namespace Lemma.Ir

def Program.WithoutInspection (P : Program) : Prop :=
  ∀ x, ¬ P.HasExpr (.isVeto x)

variable {c : Ctx} {A : Annotations} {es : List Entry}

/-- This covers root evaluation, sweeping and the total answer. An implicit
unit size is the only other source of places outside the expression tree. -/
theorem Program.WithoutInspection.entries (plain : c.prog.WithoutInspection)
    (setup : Setup c A) (answer : EvalLaw c es ∨ SweepLaw c es ∨ TotalLaw c es) :
    ∀ e ∈ es, ∀ x, e.place.expr ≠ .isVeto x := by
  have cover : IsAnswer c es ∧
      ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i := by
    rcases answer with h | h | h
    · exact ⟨h.1, fun i e he => (h.2.2 i e he).imp_left PlacedIn.root⟩
    · exact ⟨h.1, h.placedIn⟩
    · exact ⟨h.1, h.placedIn⟩
  intro e he x hx
  rcases Lemma.Machine.placesInProgram_answer setup cover.1 cover.2 e he with h | ⟨m,u,h⟩
  · exact plain x (hx ▸ h)
  · rw [hx] at h
    cases h

/-- Only the absorbing Boolean operations can discard a read source.
This holds for every source, including pending and final causes. -/
theorem Program.WithoutInspection.propagation (plain : c.prog.WithoutInspection)
    (setup : Setup c A) (answer : EvalLaw c es ∨ SweepLaw c es ∨ TotalLaw c es)
    {i : Nat} {e : Entry} (atEntry : es[i]? = some e) {s : Source}
    (read : (Memo.ofEntries (es.take i)).Reads e.reads s) :
    s ∈ e.outcome.sources ∨ ∃ b, e.place.expr.Absorbing = some b ∧
      (∃ r ∈ e.reads, Memo.ofEntries (es.take i) r = some (.val (.bool b))) ∧
      e.outcome = .val (.bool b) := by
  have direct := plain.entries setup answer e (List.mem_of_getElem? atEntry)
  have law : IsAnswer c es := by rcases answer with h | h | h <;> exact h.1
  exact (law.2 i e atEntry).keeps read direct

/-- Every work allowance and machine width satisfies inspection storage
for a program without this operation. -/
theorem Program.WithoutInspection.layout (plain : c.prog.WithoutInspection)
    (setup : Setup c A) (answer : EvalLaw c es ∨ SweepLaw c es ∨ TotalLaw c es)
    (bits work : Nat) : Execution.InspectionLayout bits es work :=
  fun e he x hx => (plain.entries setup answer e he x hx).elim

end Lemma.Ir
