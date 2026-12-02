module
public import Proofs.F1.PrimOut
public import Specification.Link.Dimensions
public import Proofs.Steps.ListsBFold
public import Proofs.Steps.GivenReadsPure

/-! Package F1: `Pure.primOut` for bounded values, and the step of a fold (`Lists.LbPrimOut`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1

theorem Pure.primOutBounded_proof : Pure.primOutBounded := by
  intro ctx heap c frame Φ op vs xs henv hfr hvs hxb hrb
  obtain ⟨hp, hW, hwf, hδ, hroom, hsm⟩ := henv
  unfold HeapRoom at hroom
  have h2 : 2 * nameLimit < Usize.max := by unfold nameLimit; omega
  obtain ⟨⟨r, heap'⟩, hr, hg, hrep⟩ := s1_spec_exists
    (prim_out_spec hp hW hwf hδ hsm (by omega) h2 hfr op vs xs hvs hxb hrb)
  exact ⟨r, heap', hr, hg.1, hg.2.1, hrep⟩

/-- `Lists.LbPrimOut` for bounded values: the step of a fold. It needs the machine word to hold
`2^45` (a 64-bit word), bounded operands, and a bounded result. -/
def LbPrimOutBounded : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (op : ir.syntax.Op) (vs : Slice Usize) (xs : List Value), Lists.PurePre ctx heap c →
    heap.cells.val.length + 16 < Usize.max → 2 ^ 45 ≤ Usize.max →
    FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ →
    ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs →
    (∀ x ∈ xs, x.DimBounded) →
    (∀ v, primOut c Φ (opIr op) xs = some (.val v) → v.DimBounded) →
    ∃ r heap', eval.outcomes.prim_out ctx heap frame op vs = .ok (r, heap') ∧
      Lists.Grew ctx.program.exprs.nodes.val heap heap' 3 ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap'.cells.val r (primOut c Φ (opIr op) xs)

theorem lbPrimOutBounded_proof : LbPrimOutBounded := by
  intro ctx heap c frame Φ op vs xs hpre hroom h45 hfr hvs hxb hrb
  obtain ⟨hp, hW, hwf, hδ, hsm⟩ := hpre
  have h2 : 2 * nameLimit < Usize.max := by unfold nameLimit; omega
  obtain ⟨⟨r, heap'⟩, hr, hg, hrep⟩ := s1_spec_exists
    (prim_out_spec hp hW hwf hδ hsm (by omega) h2 hfr op vs xs hvs hxb hrb)
  exact ⟨r, heap', hr, hg, hrep⟩

/-- `GvPrimOutS` for operands and a result of bounded dimensions (`GvPrimOutS` is false for operands
of exponents near 2^62: the Rust has `Undefined` where the sum of two exponents leaves an `i64`, the
Lean a value). The values of a request and of the amounts of a ratio have no dimension. -/
def GvPrimOutSBounded : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (op : ir.syntax.Op) (vs : Slice Usize) (xs : List Value), GvPure ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ →
    ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs →
    heap.cells.val.length + 8 < Usize.max → 2 ^ 45 ≤ Usize.max →
    (∀ x ∈ xs, x.DimBounded) →
    (∀ v, primOut c Φ (opIr op) xs = some (.val v) → v.DimBounded) →
    GvGives ctx heap (eval.outcomes.prim_out ctx heap frame op vs) (Ir.primOut c Φ (opIr op) xs) 8

theorem gvPrimOutSBounded_proof : GvPrimOutSBounded := by
  intro ctx heap c frame Φ op vs xs hpure hfr hvs hroom h45 hxb hrb
  obtain ⟨hp, hW, hwf, hδ, hsm⟩ := hpure
  have h2 : 2 * nameLimit < Usize.max := by unfold nameLimit; omega
  obtain ⟨⟨r, heap'⟩, hr, hg, hrep⟩ := s1_spec_exists
    (prim_out_spec hp hW hwf hδ hsm (by omega) h2 hfr op vs xs hvs hxb hrb)
  simp only at hg hrep
  exact ⟨r, heap', hr, hg.1, by have := hg.2.2.1; omega, hg.2.2.2 hsm, hg.2.1, hrep⟩

end Lemma.Link
