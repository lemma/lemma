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
    WfHeap ctx.program.exprs.nodes.val heap ∧ c.δ = δRust ∧ CellsSmall heap ∧
    TablesRep ctx.program ctx.annotations ctx.tables

theorem PureEnv.noRoom {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (h : PureEnv ctx heap c) : PureEnvR ctx heap c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem PureEnvR.grew {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap} {c : Ctx} {k : Nat}
    (h : PureEnvR ctx heap c) (hg : Grew ctx.program.exprs.nodes.val heap heap' k) :
    PureEnvR ctx heap' c :=
  ⟨h.1, h.2.1, hg.2.1, h.2.2.2.1, hg.2.2.2 h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- `KdRaiseAllD` for a heap without the room of `HeapRoom`. -/
def KdRaiseAllR : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (reqs : Slice eval.heap.Requirement) (rs : List Requirement), PureEnvR ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap frame.val Φ →
    List.Forall₂ (Lists.RequirementRep ctx.program.exprs.nodes.val heap) reqs.val rs →
    (∀ q ∈ rs, HeapSpec.ReqSmall q) →
    heap.cells.val.length + 2 +
      (Sources.dedup (rs.map fun r => (⟨c.subject Φ, r⟩ : Source))).length < Usize.max →
    ∃ o heap', eval.outcomes.raise_all ctx heap frame reqs = .ok (o, heap') ∧
      Grew ctx.program.exprs.nodes.val heap heap'
        (2 + (Sources.dedup (rs.map fun r => (⟨c.subject Φ, r⟩ : Source))).length) ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap' o (c.raiseAll Φ rs)

theorem kdRaiseAllR_proof : KdRaiseAllR := by
  intro ctx heap c frame Φ reqs rs hpe hΦ hr hrs hroom
  obtain ⟨hP, hWP, hwf, hδ, hsm, hT⟩ := hpe
  have hKD : KrD c Φ rs rs.length = (Sources.dedup (KrSources c Φ rs)).length := by
    unfold KrD; rw [List.take_of_length_le (le_refl _)]
  obtain ⟨⟨heap1, srcs⟩, hl, hg, hS⟩ := s1_spec_exists
    (kr_raise_all_loop hP hT rfl hwf hWP.1 hsm hΦ reqs rs hr hrs (by rw [hKD]; exact hroom))
  have hsrc : ∀ x ∈ (alloc.vec.Vec.deref srcs).val, x.val < heap1.cells.val.length := by
    intro x hx
    rw [s1_deref_val] at hx
    obtain ⟨s, hs⟩ := s1_forall₂_mem hS hx
    exact Lists.source_lt hs
  have hN : heap1.cells.val.length + 2 ≤ Usize.max := by
    have h2 : heap.cells.val.length + 2 + (Sources.dedup (KrSources c Φ rs)).length <
        Usize.max := hroom
    have := hg.2.2.1; rw [hKD] at this; simp only at this; omega
  obtain ⟨v, hv, hvp⟩ := s1_spec_exists
    (s1_dedup_spec (alloc.vec.Vec.deref srcs) heap1.cells.val.length hN hsrc)
  have hS' : S1Srcs ctx.program.exprs.nodes.val heap1 v.val
      (Sources.dedup (KrSources c Φ rs)) := by
    have := s1_dedup_rep (s1_wf_source_inj hg.2.1) hS (accU := []) (accS := []) .nil
    rw [s1_dedup_fold_eq]
    rw [hvp, s1_deref_val]
    exact this
  rw [hKD] at hg
  have hroom' : heap.cells.val.length + 2 + (Sources.dedup (KrSources c Φ rs)).length <
      Usize.max := hroom
  have hg1 : Grew ctx.program.exprs.nodes.val heap heap1
      (1 + (Sources.dedup (KrSources c Φ rs)).length) := hg
  obtain ⟨o, heap2, ho, hg2, hop⟩ := s1_spec_exists_pair
    (s1_violation_of hg1.2.1 (by have := hg1.2.2.1; omega) (alloc.vec.Vec.deref v)
      (by rw [s1_deref_val]; exact hS')
      (by rw [s1_deref_val, hvp]
          exact (s1_foldl_keep (fun _ => True) _ [] List.nodup_nil (by simp) (by simp)).1))
  refine ⟨o, heap2, ?_, (hg1.trans hg2).mono
    (by show _ ≤ 2 + (Sources.dedup (KrSources c Φ rs)).length; omega), hop⟩
  unfold eval.outcomes.raise_all
  rw [hl]
  simpa [hv] using ho

end Lemma.Proofs
