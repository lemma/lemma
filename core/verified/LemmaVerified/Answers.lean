import LemmaVerified.Explanation
import LemmaVerified.Laws
import LemmaVerified.Provenance
import LemmaVerified.Stability

/-! What holds of the answers of `eval` (`CORE.md` 12). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables evaluation Rules

/-- An answer that `eval` gives an accepted request. -/
structure EvalAnswer (p : Program) (limits : Limits) (request : Request) (answer : Answer) : Prop where
  by_eval : ∃ plan, planning.plan p limits = ok (.Accepted plan) ∧
    intake.intake plan request = ok .Accepted ∧ eval plan request = ok answer

variable {p : Program} {limits : Limits} {request : Request} {answer : Answer}

/-- The table of an answer. -/
theorem EvalAnswer.table (h : EvalAnswer p limits request answer) : ∃ plan owners t outlets,
    plan.program = p ∧ plan.limits = limits ∧ Setting plan request owners ∧
    TableIs plan request [] t ∧ answer = ⟨t.frames, t.entries, outlets⟩ := by
  obtain ⟨plan, h1, h2, h3⟩ := h.by_eval
  obtain ⟨e1, e2, owners, hs⟩ := accepted_setting h1 h2
  have := eval_table hs
  rw [h3] at this
  simp only [spec_ok] at this
  obtain ⟨a, definition, -, ha, rfl⟩ := this
  exact ⟨plan, owners, a.table, a.outlets, e1, e2, hs, ha.table, rfl⟩

theorem EvalAnswer.isAnswer (h : EvalAnswer p limits request answer) : IsAnswer p request answer := by
  obtain ⟨plan, h1, h2, h3⟩ := h.by_eval
  obtain ⟨a, ha, hi, -⟩ := eval_law p limits plan request h1 h2
  rw [h3] at ha
  simp only [ok.injEq] at ha
  exact ha ▸ hi

/-- The frames of an answer are each made in one way, for a place that has an entry. -/
theorem EvalAnswer.good (h : EvalAnswer p limits request answer) : Good p request answer := by
  have ha := h.isAnswer
  obtain ⟨plan, owners, t, outlets, rfl, -, -, hok, rfl⟩ := h.table
  refine ⟨ha, hok.made.tree, fun i f pl hf ho => ?_, hok.made.formed⟩
  rcases hok.origins i f pl hf ho with he | hp
  · exact he
  · simp at hp

/-- 12, theorem 1: every outcome has the type of its term. -/
theorem EvalAnswer.typed (h : EvalAnswer p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) : WellTyped p answer.frames.val e.place e.analysis.outcome := by
  obtain ⟨plan, owners, t, outlets, rfl, -, -, hok, rfl⟩ := h.table
  exact hok.typed e he

/-- A veto for missing data names some. -/
theorem EvalAnswer.named (h : EvalAnswer p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) : (reading e.analysis).outcome ≠ .veto (.missing ∅) := by
  obtain ⟨plan, owners, t, outlets, rfl, -, -, hok, rfl⟩ := h.table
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
theorem EvalAnswer.explained (h : EvalAnswer p limits request answer) {β : Analyses} {i : Nat}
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
theorem EvalAnswer.missing (h : EvalAnswer p limits request answer) {i : Nat} {e : Entry}
    (he : answer.entries.val[i]? = some e) {K : Set Place}
    (hK : (reading e.analysis).outcome = .veto (.missing K)) :
    K.Nonempty ∧ ∃ S : List Nat, S ≠ [] ∧
      (∀ j ∈ S, Provenance.Demands answer i j ∧
        ∃ key, Provenance.IsMissingSite p request answer j key) ∧
      K = {k | ∃ j ∈ S, Provenance.IsMissingSite p request answer j k} :=
  Provenance.missing_source_of_nonempty h.isAnswer (fun _ he => h.named he) he hK

/-- 12, theorem 7: more data changes no settled outcome, and turns no veto that asks for nothing
into a value. -/
theorem EvalAnswer.stable {request' : Request} {answer' : Answer} {owners owners' φ}
    (h : EvalAnswer p limits request answer) (h' : EvalAnswer p limits request' answer')
    (ho : OwnersOk p limits.rows.val request owners)
    (ho' : OwnersOk p limits.rows.val request' owners') (hx : Extends p owners' φ request request')
    {e e' : Entry} (he : e ∈ answer.entries.val) (he' : e' ∈ answer'.entries.val)
    (hp : SamePlace answer.frames.val answer'.frames.val e.place e'.place) :
    ((reading e.analysis).openKeys = ∅ → SameOut answer.frames.val answer'.frames.val
      (out e.analysis.outcome) (out e'.analysis.outcome) ∧
        (reading e'.analysis).openKeys = ∅) ∧
    ((∃ r, out e.analysis.outcome = .veto r) → (reading e.analysis).askedKeys = ∅ →
      ∃ r, out e'.analysis.outcome = .veto r) := by
  have hprem : ∀ site, failing p site = none := by
    obtain ⟨plan, owners, t, outlets, rfl, -, hs, -, -⟩ := h.table
    exact hs.premises
  exact Stability.stability p limits request request' owners owners' φ answer answer' hprem ho ho'
    hx h.good h'.good e he e' he' hp

end Lemma.Proofs
