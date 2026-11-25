import Proofs.DeterminismRules

/-! Theorem 3 of `CORE.md` 12: two answers for one program and one request agree on every place
that they share, however they number their frames. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Determinism

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification Proofs Stability

section

variable {p : Program} {request : Request} {A A' : Answer}

/-- Entries at the same place have the same outcome. -/
theorem entries_agree (hp : Premises p) (h : Good p request A)
    (h' : Good p request A') {i : Nat} {e e' : Entry} (hi : A.entries.val[i]? = some e)
    (he' : e' ∈ A'.entries.val) (hs : SamePlace A.frames.val A'.frames.val e.place e'.place) :
    SameOut A.frames.val A'.frames.val (out e.outcome) (out e'.outcome) ∧
      ∃ reads reads' : List Place,
        readPlaces A.entries.val e.reads.val = reads.map some ∧
        readPlaces A'.entries.val e'.reads.val = reads'.map some ∧
        SameReads A.frames.val A'.frames.val reads reads' := by
  induction i using Nat.strong_induction_on generalizing e e' with
  | _ i ih =>
    obtain ⟨node, f, hn, hf, hscope, reads, hreads, hrule⟩ :=
      h.isAnswer.ruled e (List.mem_of_getElem? hi)
    obtain ⟨node', f', hn', hf', -, reads', hreads', hrule'⟩ := h'.isAnswer.ruled e' he'
    rw [← hs.1, hn] at hn'
    obtain rfl := Option.some.inj hn'
    obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp he'
    have hr : SameRule A.frames.val A'.frames.val (out e.outcome, reads)
        (out e'.outcome, reads') := by
      refine rule_agree hp h h' hs hn hf hf' hscope hrule hrule' ?_
      intro x hxr x' hxr' hsame
      obtain ⟨j, e₁, hj, he₁, hpl⟩ := read_before h.isAnswer hi hreads hxr
      obtain ⟨_, e₁', -, he₁', hpl'⟩ := read_before h'.isAnswer hi' hreads' hxr'
      rw [← hpl, ← hpl'] at hsame ⊢
      rw [Explanation.analysisAt_entry h.isAnswer.once (List.mem_of_getElem? he₁),
        Explanation.analysisAt_entry h'.isAnswer.once (List.mem_of_getElem? he₁')]
      exact (ih j hj he₁ (List.mem_of_getElem? he₁') hsame).1
    exact ⟨hr.1, reads, reads', hreads, hreads', hr.2⟩

end

/-- Theorem 3 of 12: one program and one request have one answer, but for the numbers of its
frames. Entries at the same place have the same outcome, and read the same places in the same order. -/
theorem determinism (p : Program) (request : Request) (A A' : Answer)
    (hp : Premises p) (h : Good p request A) (h' : Good p request A') :
    ∀ e ∈ A.entries.val, ∀ e' ∈ A'.entries.val,
      SamePlace A.frames.val A'.frames.val e.place e'.place →
      SameOut A.frames.val A'.frames.val (out e.outcome) (out e'.outcome) ∧
      ∃ reads reads' : List Place,
        readPlaces A.entries.val e.reads.val = reads.map some ∧
        readPlaces A'.entries.val e'.reads.val = reads'.map some ∧
        List.Forall₂ (SamePlace A.frames.val A'.frames.val) reads reads' := by
  intro e he e' he' hs
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  exact entries_agree hp h h' hi he' hs

end Lemma.Determinism
