import Proofs.Explanation
import Proofs.Laws
import Proofs.Machine
import Proofs.StabilityFrames
import Proofs.Provenance
import Proofs.Stability

/-! What holds of the answers of `eval`, and of those of the segments of `change_points`
(`CORE.md` 12). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table evaluation evaluation.steps evaluation.rules evaluation.parameters evaluation.elements evaluation.quantities evaluation.machine Specification

/-- An answer, for an accepted program and an accepted request, with the outlets of the results of
the root: what the answers of `eval` and of `change_points` have in common. -/
structure AnswerOf (p : Program) (limits : Limits) (request : Request) (answer : Answer) :
    Prop where
  /-- The frames and the entries are those of a table without pending places. -/
  table : ∃ plan owners t, plan.program = p ∧ plan.limits = limits ∧
    Setting plan request owners ∧ TableIs plan request [] t ∧ answer.frames = t.frames ∧
    answer.entries = t.entries
  isAnswer : IsAnswer p request answer
  born : Born p request answer.frames.val answer.entries.val

variable {p : Program} {rk : Ranking} {limits : Limits} {request : Request} {answer : Answer}

/-- The answers of `eval`. -/
theorem eval_answer {plan : Plan} (h : planning.plan p rk limits = ok (.Accepted plan))
    (hi : evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩)) (ha : eval ⟨plan, request⟩ = ok answer) :
    AnswerOf p limits request answer := by
  obtain ⟨rfl, rfl, owners, hs⟩ := accepted_setting h hi
  have ht := eval_table hs
  rw [ha, spec_ok] at ht
  obtain ⟨a, definition, -, hok, rfl⟩ := ht
  have hl := eval_spec hs
  rw [ha, spec_ok] at hl
  exact ⟨⟨plan, owners, a.table, rfl, rfl, hs, hok.table, rfl, rfl⟩, hl.1, hok.table.born⟩

theorem AnswerOf.premises (h : AnswerOf p limits request answer) :
    Premises p := by
  obtain ⟨plan, owners, t, rfl, -, hs, -⟩ := h.table
  exact hs.premises

theorem AnswerOf.framesOk (h : AnswerOf p limits request answer) :
    FramesOk p request answer.frames.val := by
  obtain ⟨plan, owners, t, rfl, -, -, hok, hf, -⟩ := h.table
  rw [hf]
  exact hok.made

/-- 12, theorem 1: every frame is well typed for a scope. Its instance is one of the scope's
definition; it has a binding of the declared type for every implicit parameter, and for every
variable of the scope one of the variable's type. -/
theorem AnswerOf.frames_typed (h : AnswerOf p limits request answer) {i : Nat} {frame : Frame}
    (hf : answer.frames.val[i]? = some frame) :
    ∃ scope, FrameOk p answer.frames.val i frame scope := h.framesOk.each i frame hf

/-- 12, theorem 1: the frame of every entry is well typed for the scope in which its term is
typed. -/
theorem AnswerOf.place_valid (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) : ∃ frame node scope,
    answer.frames.val[e.place.frame.val]? = some frame ∧
    p.terms.val[e.place.term.val]? = some node ∧ frame.scope = node.scope ∧
    FrameOk p answer.frames.val e.place.frame.val frame scope ∧
    Scoped p e.place.term node ∧ Typed p node := by
  obtain ⟨node, frame, hn, hf, hs, -⟩ := h.isAnswer.ruled e he
  obtain ⟨scope, hfo⟩ := h.frames_typed hf
  obtain ⟨hsc, -, -, hty⟩ := premises_term h.premises hn
  exact ⟨frame, node, scope, hf, hn, hs, hfo, hsc, hty⟩

/-- The frames of an answer are each made in one way, for a place that has an entry. -/
theorem AnswerOf.good (h : AnswerOf p limits request answer) : Good p request answer := by
  refine ⟨h.isAnswer, h.framesOk.tree, fun i f pl hf ho => ?_, h.framesOk.formed⟩
  obtain ⟨plan, owners, t, rfl, -, -, hok, e1, e2⟩ := h.table
  rw [e1] at hf
  rw [e2]
  rcases hok.origins i f pl hf ho with he | hp
  · exact he
  · simp at hp

/-- 12, theorem 1: every outcome has the type of its term. -/
theorem AnswerOf.typed (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) : WellTyped p answer.frames.val e.place e.analysis.outcome := by
  obtain ⟨plan, owners, t, rfl, -, -, hok, e1, e2⟩ := h.table
  rw [e2] at he
  rw [e1]
  exact hok.typed e he

/-- A veto for missing data names some. -/
theorem AnswerOf.named (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) : (reading e.analysis).outcome ≠ .veto (.missing ∅) := by
  obtain ⟨plan, owners, t, rfl, -, -, hok, -, e2⟩ := h.table
  rw [e2] at he
  intro ho
  have hw := (hok.wf e he).outcome
  cases hx : e.analysis.outcome with
  | Value v => simp [reading, out, hx] at ho
  | Veto r =>
    cases r with
    | Missing ks =>
      simp only [reading, out, why, hx, Out.veto.injEq, Why.missing.injEq] at ho
      have := (hw ks hx).2
      rw [keys_eq_empty] at ho
      exact this (List.length_eq_zero_iff.mp ho)
    | Computation m => simp [reading, out, why, hx] at ho
    | InvalidData k m => simp [reading, out, why, hx] at ho
    | User m => simp [reading, out, why, hx] at ho

/-- 12, theorem 5: the explanation of an entry gives its outcome, and what it demands. -/
theorem AnswerOf.explained (h : AnswerOf p limits request answer) {β : Analyses} {i : Nat}
    {e : Entry} (he : answer.entries.val[i]? = some e)
    (hβ : Explanation.Explains p request answer β i) :
    (β e.place).outcome = out e.analysis.outcome ∧
    ∀ node reads, p.terms.val[e.place.term.val]? = some node →
      Rule p request answer.frames.val β e.place (β e.place) reads node.term →
      (readPlaces answer.entries.val e.reads.val).filter (·.2) =
        (reads.filter (·.2)).map fun r => (some r.1, r.2) :=
  Explanation.explanation_faithful h.isAnswer h.good.tree.once he hβ

/-- 12, theorem 4: the keys of a veto for missing data are those of demanded places of request
values that are not given. -/
theorem AnswerOf.missing (h : AnswerOf p limits request answer) {i : Nat} {e : Entry}
    (he : answer.entries.val[i]? = some e) {K : Set Place}
    (hK : (reading e.analysis).outcome = .veto (.missing K)) :
    K.Nonempty ∧ ∃ S : List Nat, S ≠ [] ∧
      (∀ j ∈ S, Provenance.Demands answer i j ∧
        ∃ key, Provenance.IsMissingSite p request answer j key) ∧
      K = {k | ∃ j ∈ S, Provenance.IsMissingSite p request answer j k} :=
  Provenance.missing_source_of_nonempty h.isAnswer (fun _ he => h.named he) he hK

/-- 12, theorem 7: more data changes no settled outcome, and turns no veto that asks for nothing
into a value. -/
theorem AnswerOf.stable {request' : Request} {answer' : Answer} {owners owners' φ}
    (h : AnswerOf p limits request answer) (h' : AnswerOf p limits request' answer')
    (ho : OwnersOk p limits.rows.val request owners)
    (ho' : OwnersOk p limits.rows.val request' owners') (hx : Extends p owners' φ request request')
    {e e' : Entry} (he : e ∈ answer.entries.val) (he' : e' ∈ answer'.entries.val)
    (hp : SamePlace answer.frames.val answer'.frames.val e.place e'.place) :
    ((reading e.analysis).openKeys = ∅ → SameOut answer.frames.val answer'.frames.val
      (out e.analysis.outcome) (out e'.analysis.outcome) ∧
        (reading e'.analysis).openKeys = ∅) ∧
    ((∃ r, out e.analysis.outcome = .veto r) → (reading e.analysis).askedKeys = ∅ →
      ∃ r, out e'.analysis.outcome = .veto r) := by
  exact Stability.stability p limits request request' owners owners' φ answer answer' h.premises ho
    ho' hx h.good h'.good e he e' he' hp

end Lemma.Proofs
