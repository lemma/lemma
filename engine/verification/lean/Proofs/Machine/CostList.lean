module
public import Proofs.TypeSound.Main4
public import Proofs.Explains
public import Proofs.ProvenanceTheorem
public import Proofs.Determinism
public import Specification.Link.Steps

/-! The rule of an entry of an answer is a rule on the memo of the whole answer, and the size of a
unit is no list. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem ofEntries_exists {es : List Entry} {x : Place} {v : Outcome}
    (h : Memo.ofEntries es x = some v) : ∃ e ∈ es, e.place = x ∧ e.outcome = v := by
  unfold Memo.ofEntries at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, List.mem_of_find?_eq_some ha, by simpa using List.find?_some ha, rfl⟩

/-- The rule of an entry of an answer is a rule from the memo of the whole answer. -/
theorem step_of_answer {c : Ctx} {E : List Entry} (hE : IsAnswer c E) {i : Nat} {e : Entry}
    (hi : E[i]? = some e) : Step c (Memo.ofEntries E) e.place e.reads e.outcome := by
  refine Step.congr (hE.2 i e hi) ?_
  intro r hr
  obtain ⟨x, hx⟩ := Step.defd (hE.2 i e hi) r hr
  rw [hx, Memo.ofEntries_prefix hx]

end Lemma.Ir

namespace Lemma.Machine

open Lemma.Ir Classical

/-- The evidence of a part of an annotation is one of its parts. -/
theorem listLen_sizeOut {c : Ctx} {Φ : Frame} {m u : Nat} {oe o : Outcome}
    (h : sizeOut c Φ m u oe = some o) : o.listLen = 0 := by
  cases oe with
  | violation S hS =>
    simp only [sizeOut, Option.some.injEq] at h
    subst h
    rfl
  | val v =>
    simp only [sizeOut] at h
    cases hn : numOf v with
    | none => simp [hn] at h
    | some q =>
      rw [hn] at h
      simp only at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        unfold Ctx.raise
        rfl
      · simp only [Option.some.injEq] at h
        subst h
        cases v <;> simp_all [numOf, Outcome.listLen]

theorem listLen_sizeOf {c : Ctx} {E : List Entry} (hE : IsAnswer c E) {e : Entry} (he : e ∈ E)
    {m u : Nat} (hu : e.place.expr = .sizeOf m u) : e.outcome.listLen = 0 := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hstep := hE.2 i e hi
  generalize Memo.ofEntries (E.take i) = M at hstep
  rcases hp : e.place with ⟨Φ, ex⟩
  rw [hp] at hu hstep
  simp only at hu
  subst hu
  generalize e.reads = rs at hstep
  generalize e.outcome = o at hstep ⊢
  cases hstep with
  | sizeOf hΦ hD hsz h ho => exact listLen_sizeOut ho

end Lemma.Machine
