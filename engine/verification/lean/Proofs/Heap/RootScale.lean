module
public import Proofs.Heap.UnitScale
public import Proofs.Heap.ExactRead

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Lemma.Link.ExactHeap

/-- A positive root in the size memo is forwarded at the same index, with
exactly its defining expression as dependency and no change to the heap. -/
theorem root_scale_step {ctx : eval.context.Ctx} {h : eval.heap.Heap}
    {memo : eval.outcome.Memo} {place : eval.outcome.Place}
    {m u i d e v : Usize} {id : eval.exact.StoredQuadratic} {dim : eval.heap.Span}
    {q : ℚ}
    (frame : eval.units.is_size_frame h place.frame = ok true)
    (instanceAt : eval.cells.frame_instance h place.frame = ok i)
    (definitionAt : eval.cells.instance_definition h i = ok d)
    (row : eval.context.Ctx.size_row ctx d m u = ok (some e))
    (hit : eval.reads.get memo { place with expr := e } = ok (some (.Val v)))
    (slot : atSlot h v (.Radical id dim))
    (slots : Stored ctx.program.exprs.nodes.val h id (Ir.Quadratic.root q))
    (positive : 0 < q) :
    ∃ deps, eval.steps.step_size_of ctx h memo place m u = ok (.Done deps (.Val v),h) ∧
      deps.val = [{ place with expr := e }] := by
  obtain ⟨x,read,rep⟩ := read_stored slots
  exact size_step frame instanceAt definitionAt row hit
    (size_positive slot read (Quadratic.root_scale_decision rep positive))

/-- For an arbitrary stored quadratic the mathematical sign determines the
size check whenever the comparison fits. If it does not fit, the violation
identifies the exact operand that exhausted the comparison budget. -/
theorem stored_scale_step {ctx : eval.context.Ctx} {h : eval.heap.Heap}
    {memo : eval.outcome.Memo} {place : eval.outcome.Place}
    {m u i d e v : Usize} {id : eval.exact.StoredQuadratic} {dim : eval.heap.Span}
    {q : ℚ} {a : Ir.Quadratic q}
    (frame : eval.units.is_size_frame h place.frame = ok true)
    (instanceAt : eval.cells.frame_instance h place.frame = ok i)
    (definitionAt : eval.cells.instance_definition h i = ok d)
    (row : eval.context.Ctx.size_row ctx d m u = ok (some e))
    (hit : eval.reads.get memo { place with expr := e } = ok (some (.Val v)))
    (slot : atSlot h v (.Radical id dim))
    (slots : Stored ctx.program.exprs.nodes.val h id a)
    (invalid : Quadratic.compareBudget a (.rational 0) → a.value ≤ 0 → ∃ o w,
      eval.outcomes.raise ctx h place.frame (.ExactScalePositive m u v) = ok (o,w))
    (limit : ¬Quadratic.compareBudget a (.rational 0) → ∀ ids : alloc.vec.Vec Usize,
      ids.val = [v] → ∃ o w,
      eval.outcomes.raise ctx h place.frame (.PrecisionEnough .Gt ids) = ok (o,w)) :
    ∃ deps o w, eval.steps.step_size_of ctx h memo place m u = ok (.Done deps o,w) ∧
      deps.val = [{ place with expr := e }] ∧
      (Quadratic.compareBudget a (.rational 0) → 0 < a.value → o = .Val v ∧ w = h) ∧
      (Quadratic.compareBudget a (.rational 0) → a.value ≤ 0 →
        eval.outcomes.raise ctx h place.frame (.ExactScalePositive m u v) = ok (o,w)) ∧
      (¬Quadratic.compareBudget a (.rational 0) → ∃ ids : alloc.vec.Vec Usize,
        ids.val = [v] ∧ eval.outcomes.raise ctx h place.frame (.PrecisionEnough .Gt ids) = ok (o,w)) := by
  obtain ⟨x,read,rep⟩ := read_stored slots
  have decision := Quadratic.scale_decision rep
  by_cases room : Quadratic.compareBudget a (.rational 0)
  · by_cases nonpos : a.value ≤ 0
    · simp [Quadratic.decision, room, nonpos] at decision
      obtain ⟨o,w,raised⟩ := invalid room nonpos
      obtain ⟨deps,step,reads⟩ := size_step frame instanceAt definitionAt row hit
        (size_nonpositive slot read decision raised)
      exact ⟨deps,o,w,step,reads,fun _ hp => absurd hp (not_lt.mpr nonpos),
        fun _ _ => raised, fun hn => absurd room hn⟩
    · simp [Quadratic.decision, room, nonpos] at decision
      obtain ⟨deps,step,reads⟩ := size_step frame instanceAt definitionAt row hit
        (size_positive slot read decision)
      exact ⟨deps,_,_,step,reads,fun _ _ => ⟨rfl,rfl⟩,
        fun _ hl => absurd hl nonpos, fun hn => absurd room hn⟩
  · simp [Quadratic.decision, room] at decision
    obtain ⟨ids,copy,contents⟩ := Lemma.Proofs.spec_imp_exists (s1_one_id v)
    obtain ⟨o,w,raised⟩ := limit room ids contents
    obtain ⟨deps,step,reads⟩ := size_step frame instanceAt definitionAt row hit
      (size_undecided slot read decision copy raised)
    exact ⟨deps,o,w,step,reads,fun hr => absurd hr room,fun hr => absurd hr room,
      fun _ => ⟨ids,contents,raised⟩⟩

end Lemma.Link.ExactHeap
