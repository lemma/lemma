module
public import Proofs.Machine.Bytes
public import Proofs.Query.RoomLedger

/-! Layer 9 of the room (route B), the field `base` of `UnivFits`: the heap that `query` and `must`
start with, the heap that `total` returns, has at most `H0` cells.

`total_run_cells` bounds it by `2^40 + 2^32 + 1 + (2^29 + 2^27 + 2^22 + 28) |es| + supSum + 3 |E| +
2 |E|^2`, with `es` the entries of the answer, within the answer of reference `E` (`entries_le`),
whose length is at most the bound (`TotalLaw`), and `supSum ≤ 2^40` (`supSum_le`,
`supSum_le_of_ref`). `H0` is `2^41 + 2^32 + 1 + kHeap * bound + 2 * bound^2` with
`kHeap = 2^30 + 2^26 + 31`, at least `2^29 + 2^27 + 2^22 + 28 + 3`. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.RoomCount

open Lemma.Ir Lemma.Ir.Room Lemma.Link Lemma.Machine

/-- **The heap that `total` returns has at most `H0` cells** (`UnivFits.base` for the heap that
`query` and `must` start with), under the hypotheses of `QueryRefines` and `MustRefines`. -/
theorem total_heap_le_H0 (hSR : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap heap1 : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} (hr : CtxRep ctx heap c) (hw : WfCtx ctx heap)
    (hi : InitialHeap heap) (hc : c.Representable) (hδ : c.δ = δRust) (hS : Setup c c.ann L)
    (htot : eval.total ctx heap = .ok (memo, heap1)) :
    heap1.cells.val.length ≤ H0 c.prog c.ann L.rows := by
  obtain ⟨E, m2, h2, es, ⟨hEl, -⟩, hev, -, hgrow, henv, hsub, -, -⟩ :=
    total_run_cells hSR hC hdet hr hw hi hc hδ hS
  rw [hev] at htot
  obtain ⟨-, rfl⟩ : m2 = memo ∧ h2 = heap1 := by simpa using htot
  have hes := entries_le hEl.1 henv.2.2.2.2.2.2.1 hsub
  have hE : E.length ≤ c.prog.bound c.ann L.rows := hEl.2.2.1
  have hSes := supSum_le_of_ref henv.2.2.2.2.2.2.1 hsub (supSum_le hS hc hEl.1 hEl.placedIn)
  unfold H0
  set B := c.prog.bound c.ann L.rows
  have h1 : (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length + 3 * E.length ≤ kHeap * B := by
    have := Nat.mul_le_mul_left (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) (hes.trans hE)
    unfold kHeap
    omega
  have h2 : E.length * E.length ≤ B * B := Nat.mul_le_mul hE hE
  omega

end Lemma.Link.RoomCount
