import Proofs.Explanation
import Proofs.Laws
import Proofs.Machine
import Proofs.StabilityFrames
import Proofs.Provenance
import Proofs.Stability

/-! What holds of the answers of `eval` and of `sweep` (`CORE.md` 12). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table evaluation evaluation.steps evaluation.rules evaluation.parameters evaluation.elements evaluation.quantities evaluation.machine Specification

/-- An answer, for an accepted program and an accepted request, with the outlets of the results of
the root: what the answers of `eval` and of `sweep` have in common. -/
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
theorem eval_answer {plan : Plan} {sent : Request} (h : planning.plan p rk limits = ok (.Accepted plan))
    (hi : evaluation.intake.intake plan sent = ok (.Accepted ⟨plan, request⟩)) (ha : eval ⟨plan, request⟩ = ok answer) :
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
    (he : e ∈ answer.entries.val) : WellTyped p answer.frames.val e.place e.outcome := by
  obtain ⟨plan, owners, t, rfl, -, -, hok, e1, e2⟩ := h.table
  rw [e2] at he
  rw [e1]
  exact hok.typed e he

/-- What is waited for is some keys. -/
theorem AnswerOf.named (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {N : Needs} (hN : out e.outcome = .waits N) : N.Nonempty := by
  obtain ⟨plan, owners, t, rfl, -, -, hok, -, e2⟩ := h.table
  rw [e2] at he
  exact wf_waits (hok.wf e he) hN

/-- 12, theorem 5: the explanation of an entry gives its outcome, and what it reads. -/
theorem AnswerOf.explained (h : AnswerOf p limits request answer) {β : Analyses} {i : Nat}
    {e : Entry} (he : answer.entries.val[i]? = some e)
    (hβ : Explanation.Explains p request answer β i) :
    β e.place = out e.outcome ∧
    ∀ node reads, p.terms.val[e.place.term.val]? = some node →
      Rule p request answer.frames.val β e.place (β e.place) reads node.term →
      readPlaces answer.entries.val e.reads.val = reads.map some :=
  Explanation.explanation_faithful h.isAnswer h.good.tree.once he hβ

/-- No place that the frames of an answer bind, and no element of its lists, is of a request value. -/
theorem AnswerOf.variables_noGiven (h : AnswerOf p limits request answer) {i : Nat} {f : Frame}
    {k : Nat} {pl : Place} (hi : answer.frames.val[i]? = some f)
    (hk : f.variables.val[k]? = some (.Place pl)) : NotGiven p pl := by
  obtain ⟨scope, hf⟩ := h.frames_typed hi
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  rw [hf.bounds.count] at hlt
  cases hf.bounds.bound k _ _ _ hk (List.getElem?_eq_getElem hlt)
    (List.getElem?_eq_getElem (lt_of_lt_of_le hlt hf.bounds.covered)) with
  | place _ hp => exact hp.read

theorem AnswerOf.elements_noGiven (h : AnswerOf p limits request answer) {pl q : Place}
    {es : List Thunk} (ho : analysisAt answer.entries.val pl = .value (.list es))
    (hq : .place q ∈ es) : NotGiven p q := by
  unfold analysisAt at ho
  split at ho
  · rename_i e he
    have hm := List.mem_of_find?_eq_some he
    have ht := h.typed hm
    obtain ⟨node, frame, hn, -⟩ := h.isAnswer.ruled e hm
    cases hx : e.outcome with
    | Veto r => simp [hx, out] at ho
    | Waits ns => simp [hx, out] at ho
    | Value v =>
      cases v with
      | Item i => cases i <;> simp [hx, out, val, item, measureVal] at ho
      | List l =>
        simp only [hx, out, val, Out.value.injEq, Val.list.injEq] at ho
        rw [← ho, List.mem_map] at hq
        obtain ⟨x, hxl, hxq⟩ := hq
        cases x with
        | Ready i => simp [element] at hxq
        | Place q' =>
          obtain rfl : q' = q := by simpa [element] using hxq
          cases ht node hn _ hx with
          | list _ _ hes =>
            cases hes _ hxl with
            | place hp => exact hp.read
  · simp at ho

theorem AnswerOf.holds (h : AnswerOf p limits request answer) :
    HoldsNoGiven p answer.frames.val (analysisAt answer.entries.val) where
  bindings _ _ _ _ hi hg := h.good.bindings_noGiven h.premises hi hg
  bounds _ _ _ _ hi hk := h.variables_noGiven hi hk
  elements _ _ _ ho hq := h.elements_noGiven ho hq

/-- 12, theorem 7: more data never changes what is determined. -/
theorem AnswerOf.stable {request' : Request} {answer' : Answer}
    (h : AnswerOf p limits request answer) (h' : AnswerOf p limits request' answer')
    (hm : More p request request' answer answer')
    {e e' : Entry} (he : e ∈ answer.entries.val) (he' : e' ∈ answer'.entries.val)
    (hp : SamePlace answer.frames.val answer'.frames.val e.place e'.place)
    (hat : SameAt p request request' answer answer' e.place e'.place) :
    Stays answer.frames.val answer'.frames.val (out e.outcome) (out e'.outcome) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  exact Stability.entries_stay h.premises h.holds hm h.good h'.good hi he' hp hat

end Lemma.Proofs
