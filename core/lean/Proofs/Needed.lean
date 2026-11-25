import Specification.Answers
import Proofs.Answers

/-! Nothing is evaluated that is not needed (`CORE.md` 10.1, 10.2). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table evaluation evaluation.steps evaluation.rules evaluation.parameters evaluation.elements evaluation.quantities evaluation.machine Specification

variable {p : Program} {rk : Ranking} {limits : Limits} {request : Request} {answer : Answer}

/-- Every entry of an answer is of a result, or is read by a later entry. -/
theorem eval_needed {plan : Plan} {sent : Request} (h1 : planning.plan p rk limits = ok (.Accepted plan))
    (h2 : evaluation.intake.intake plan sent = ok (.Accepted ⟨plan, request⟩)) (h3 : eval ⟨plan, request⟩ = ok answer) {i : Nat}
    (hi : i < answer.entries.val.length) :
    (∃ n ∈ answer.outlets.val, n.val = i) ∨ ReadLater answer.entries.val i := by
  obtain ⟨-, -, owners, hs⟩ := accepted_setting h1 h2
  have := eval_table hs
  rw [h3] at this
  simp only [spec_ok] at this
  obtain ⟨a, definition, -, ha, rfl⟩ := this
  exact ha.needed i hi

theorem _root_.Lemma.Specification.ReadFrom.one {i j : Nat} {e : Entry} {r : Usize} (he : answer.entries.val[j]? = some e)
    (hr : r ∈ e.reads.val) (hi : r.val = i) : ReadFrom answer j i :=
  .read he hr hi .self

theorem _root_.Lemma.Specification.ReadFrom.trans {i j k : Nat} (h : ReadFrom answer k j) (h' : ReadFrom answer j i) :
    ReadFrom answer k i := by
  induction h with
  | self => exact h'
  | read he hr hk _ ih => exact .read he hr hk (ih h')

/-- 7.13: when every entry is of a result or read by a later one, every entry is reached from a
result. -/
theorem reached_of_needed
    (h : ∀ i < answer.entries.val.length,
      (∃ n ∈ answer.outlets.val, n.val = i) ∨ ReadLater answer.entries.val i)
    {i : Nat} (hi : i < answer.entries.val.length) :
    ∃ n ∈ answer.outlets.val, ReadFrom answer n.val i := by
  rcases h i hi with ⟨n, hn, rfl⟩ | ⟨j, e, hij, he, r, hr, hri⟩
  · exact ⟨n, hn, .self⟩
  · have hj := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨n, hn, hreach⟩ := reached_of_needed h hj
    exact ⟨n, hn, hreach.trans (.one he hr hri)⟩
termination_by answer.entries.val.length - i

/-- 7.13: every entry of an answer of `eval` is reached from a result. -/
theorem eval_reached {plan : Plan} {sent : Request} (h1 : planning.plan p rk limits = ok (.Accepted plan))
    (h2 : evaluation.intake.intake plan sent = ok (.Accepted ⟨plan, request⟩)) (h3 : eval ⟨plan, request⟩ = ok answer) {i : Nat}
    (hi : i < answer.entries.val.length) : ∃ n ∈ answer.outlets.val, ReadFrom answer n.val i :=
  reached_of_needed (fun _ hi => eval_needed h1 h2 h3 hi) hi

/-- Every entry of a sweep is reached from a swept place. -/
theorem sweep_reached (h : IsSweep p request answer) {i : Nat}
    (hi : i < answer.entries.val.length) : ∃ n ∈ answer.outlets.val, ReadFrom answer n.val i :=
  reached_of_needed h.2.needed hi

end Lemma.Proofs
