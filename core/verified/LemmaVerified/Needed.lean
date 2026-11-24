import LemmaVerified.Answers

/-! Nothing is evaluated that is not needed (`CORE.md` 10.1, 10.2). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables evaluation Rules

variable {p : Program} {limits : Limits} {request : Request} {answer : Answer}

/-- Every entry of an answer is of a result, or is read by a later entry. -/
theorem EvalAnswer.needed (h : EvalAnswer p limits request answer) {i : Nat}
    (hi : i < answer.entries.val.length) :
    (∃ n ∈ answer.outlets.val, n.val = i) ∨ ∃ (j : Nat) (e : Entry), i < j ∧
      answer.entries.val[j]? = some e ∧ ∃ r ∈ e.reads.val, r.entry.val = i := by
  obtain ⟨plan, h1, h2, h3⟩ := h.by_eval
  obtain ⟨-, -, owners, hs⟩ := accepted_setting h1 h2
  have := eval_table hs
  rw [h3] at this
  simp only [spec_ok] at this
  obtain ⟨a, definition, -, ha, rfl⟩ := this
  exact ha.needed i hi

/-- An entry reaches another by what entries read. -/
inductive ReadFrom (answer : Answer) : Nat → Nat → Prop
  | self {i} : ReadFrom answer i i
  | read {j k i : Nat} {e : Entry} {r : Read} : answer.entries.val[j]? = some e →
      r ∈ e.reads.val → r.entry.val = k → ReadFrom answer k i → ReadFrom answer j i

theorem ReadFrom.one {i j : Nat} {e : Entry} {r : Read} (he : answer.entries.val[j]? = some e)
    (hr : r ∈ e.reads.val) (hi : r.entry.val = i) : ReadFrom answer j i :=
  .read he hr hi .self

theorem ReadFrom.trans {i j k : Nat} (h : ReadFrom answer k j) (h' : ReadFrom answer j i) :
    ReadFrom answer k i := by
  induction h with
  | self => exact h'
  | read he hr hk _ ih => exact .read he hr hk (ih h')

/-- 7.13: every entry of an answer is reached from a result. -/
theorem EvalAnswer.reached (h : EvalAnswer p limits request answer) {i : Nat}
    (hi : i < answer.entries.val.length) :
    ∃ n ∈ answer.outlets.val, ReadFrom answer n.val i := by
  rcases h.needed hi with ⟨n, hn, rfl⟩ | ⟨j, e, hij, he, r, hr, hri⟩
  · exact ⟨n, hn, .self⟩
  · have hj := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨n, hn, hreach⟩ := h.reached hj
    exact ⟨n, hn, hreach.trans (.one he hr hri)⟩
termination_by answer.entries.val.length - i

end Lemma.Proofs
