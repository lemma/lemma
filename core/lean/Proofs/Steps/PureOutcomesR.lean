module
public import Proofs.Steps.PureOutcomes
public import Proofs.Steps.KeyedRaiseAllR

/-! Package K2: `strict` and `needed` of `core/src/eval/outcomes.rs` for a heap that is not known to
have the room of `HeapRoom` (`PureEnvR`): they read the heap and do not grow it. The proofs are those of
`pure_strict` and `pure_needed`, which use no more of the environment than `PureEnvR` has. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem pure_sourcesNeeded_r (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (vs : Slice Usize) (ss : List Source)
    (h : List.Forall₂ (SourceRep nodes heap.cells.val) (vs.val.map (·.val)) ss) :
    ∃ out, eval.outcomes.sources_needed heap vs = .ok out ∧
      List.Forall₂ (SourceRep nodes heap.cells.val) (ids out) (Sources.needed ss) := by
  have hs := s1_sources_by_finality heap vs (s1_srcs_of h) true
  obtain ⟨out, hout, hp⟩ := s1_spec_exists hs
  refine ⟨out, ?_, ?_⟩
  · unfold eval.outcomes.sources_needed
    exact hout
  · have := s1_srcs_ids hp
    simpa [Sources.needed, ids] using this

theorem pure_needed_r (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (os : Slice eval.outcome.Outcome) (os' : List Outcome) (henv : PureEnvR ctx heap c)
    (h : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val os') :
    ∃ r, eval.outcomes.needed heap os = .ok r ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap.cells.val r (Outcome.needed os') := by
  obtain ⟨_, _, hwf, _⟩ := henv
  obtain ⟨all, hall, hsr⟩ := s1_spec_exists (s1_all_sources hwf os h)
  obtain ⟨out, hout, hids⟩ := pure_sourcesNeeded_r heap (alloc.vec.Vec.deref all) _
    (by rw [s1_deref_val]; exact s1_srcs_ids hsr)
  have hv := s1_violation_of (nodes := ctx.program.exprs.nodes.val) (cells := heap.cells.val) out
    (ss := Sources.needed (Sources.dedup (os'.flatMap Outcome.sources)))
    (s1_srcs_of (by simpa [ids] using hids))
  obtain ⟨r, hr, hrr⟩ := s1_spec_exists hv
  refine ⟨r, ?_, hrr⟩
  unfold eval.outcomes.needed
  simp only [hall, hout, bind_ok]
  exact hr

theorem pure_strict_r (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (os : Slice eval.outcome.Outcome) (os' : List Outcome) (henv : PureEnvR ctx heap c)
    (h : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val os') :
    ∃ r, eval.outcomes.strict heap os = .ok r ∧
      match r with
      | .Values vs => ∃ xs, os'.mapM Outcome.value? = some xs ∧
          List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val) (ids vs) xs
      | .Violation o => ¬ os'.all Outcome.IsVal ∧
          OptOutcomeRep ctx.program.exprs.nodes.val heap.cells.val (some o) (Outcome.needed os') := by
  have henv' := henv
  obtain ⟨_, _, hwf, _⟩ := henv
  unfold eval.outcomes.strict
  obtain ⟨b, hbk, hb⟩ := s1_spec_exists (s1_all_val os)
  rw [hbk]
  simp only [bind_ok]
  by_cases hbb : b = true
  · have hall : ∀ o ∈ os.val, S1IsVal o = true := hb.mp hbb
    simp only [hbb, ↓reduceIte]
    obtain ⟨values, hv, hvl⟩ := s1_spec_exists (s1_strict_loop os (alloc.vec.Vec.new Usize) 0#usize
      (by simp) (by simp [alloc.vec.Vec.new]) (by simpa using hall))
    refine ⟨.Values values, by rw [hv]; simp only [bind_ok], ?_⟩
    obtain ⟨xs, hxs, hrep⟩ := s1_vals_rep h hall
    refine ⟨xs, hxs, ?_⟩
    have : ids values = (os.val.filterMap S1ValOf).map (·.val) := by
      simp [ids, hvl, alloc.vec.Vec.new]
    rw [this]
    exact hrep
  · have hnot : ¬ (∀ o ∈ os.val, S1IsVal o = true) := fun h' => hbb (hb.mpr h')
    have hnot' : ¬ os'.all Outcome.IsVal = true := fun h' => hnot ((s1_isval_rep h).mpr h')
    have hex : ∃ o ∈ os', ¬ Outcome.IsVal o = true := by
      by_contra hcon
      apply hnot'
      simpa using hcon
    obtain ⟨o, ho⟩ := s1_needed_some os' hex
    obtain ⟨r, hr, hrr⟩ := pure_needed_r ctx heap c os os' henv' h
    simp only [hbb, Bool.false_eq_true, ↓reduceIte]
    rw [hr]
    cases r with
    | none => simp [OptOutcomeRep, ho] at hrr
    | some o1 =>
      simp only [bind_ok]
      refine ⟨.Violation o1, rfl, hnot', hrr⟩

end Lemma.Link
