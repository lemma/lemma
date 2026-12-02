module
public import Proofs.Steps.KeyedRaiseAll

/-! Package K2: `raise_all` against `Ctx.raiseAll` for a heap that is not known to have the room of
`HeapRoom`. The rule of `unique` and `index` makes cells (the values of the instances of the rows of
its table) before it raises the violation of its keys, and the room of the heap is used once, where
the rule starts: the heap that `raise_all` starts from has the room that the sources need
(`hroom`), not the 2^45 cells of `HeapRoom`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir

/-- `PureEnv` without the room of the heap. -/
def PureEnvR (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) : Prop :=
  ProgramRep ctx.program c.prog ∧ WfProgram ctx.program ∧
    WfHeap ctx.program.exprs.nodes.val heap.cells.val ∧ c.δ = δRust ∧ CellsSmall heap

theorem PureEnv.noRoom {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (h : PureEnv ctx heap c) : PureEnvR ctx heap c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

theorem PureEnvR.grew {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap} {c : Ctx} {k : Nat}
    (h : PureEnvR ctx heap c) (hg : Grew ctx.program.exprs.nodes.val heap heap' k) :
    PureEnvR ctx heap' c :=
  ⟨h.1, h.2.1, hg.2.1, h.2.2.2.1, hg.2.2.2 h.2.2.2.2⟩

/-- `KdRaiseAllD` for a heap without the room of `HeapRoom`. -/
def KdRaiseAllR : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (reqs : Slice eval.heap.Req) (rs : List Requirement), PureEnvR ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ →
    List.Forall₂ (ReqRep ctx.program.exprs.nodes.val heap.cells.val) reqs.val rs →
    heap.cells.val.length + 1 +
      (Sources.dedup (rs.map fun r => (⟨c.subject Φ, r⟩ : Source))).length < Usize.max →
    ∃ o heap', eval.outcomes.raise_all ctx heap frame reqs = .ok (o, heap') ∧
      Grew ctx.program.exprs.nodes.val heap heap'
        (1 + (Sources.dedup (rs.map fun r => (⟨c.subject Φ, r⟩ : Source))).length) ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap'.cells.val o (c.raiseAll Φ rs)

theorem kdRaiseAllR_proof : KdRaiseAllR := by
  intro ctx heap c frame Φ reqs rs hpe hΦ hr hroom
  obtain ⟨hP, hWP, hwf, hδ, hsm⟩ := hpe
  have hKD : KrD c Φ rs rs.length = (Sources.dedup (KrSources c Φ rs)).length := by
    unfold KrD; rw [List.take_of_length_le (le_refl _)]
  obtain ⟨⟨heap1, srcs⟩, hl, hg, hS⟩ := s1_spec_exists
    (kr_raise_all_loop hP rfl hwf hWP hsm hΦ reqs rs hr (by rw [hKD]; exact hroom))
  obtain ⟨v, hv, hvp⟩ := s1_spec_exists (s1_dedup_spec (alloc.vec.Vec.deref srcs))
  have hS' : S1Srcs ctx.program.exprs.nodes.val heap1.cells.val v.val
      (Sources.dedup (KrSources c Φ rs)) := by
    have := s1_dedup_rep (s1_wf_source_inj hg.2.1) hS (accU := []) (accS := []) .nil
    rw [s1_dedup_fold_eq]
    rw [hvp, s1_deref_val]
    exact this
  obtain ⟨o, ho, hop⟩ := s1_spec_exists (s1_violation_of v hS')
  have key : (do
      let v ← eval.outcomes.dedup srcs.deref
      let o ← eval.outcomes.violation_of v
      ok (o, heap1) : Result _) = ok (o, heap1) := by
    rw [hv]
    simp only [bind_ok]
    rw [ho]
    simp only [bind_ok]
  refine ⟨o, heap1, ?_, by rw [hKD] at hg; exact hg, hop⟩
  unfold eval.outcomes.raise_all
  rw [hl]
  simp only [bind_ok]
  exact key

end Lemma.Proofs
