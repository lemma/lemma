module
public import Proofs.Machine.Run
public import Proofs.Machine.ScanAbsorb

/-! Package M (the machine): the stacks fit in bytes. A stack keeps at most as many items as its
bound (`StackOk`, `IdStackOk`: `push` reuses the items below the top and pushes only above them), so
its `Vec` fits when the bound does (`StackOk.bytes`, `IdStackOk.bytes`). The stack of the loop of
`run_place` is bounded by the entries of the answer of reference (`StackInv`), at most `longest`
(`runInv_stack_bytes`); the stack of a scan by the cells of the heap (`SeenOk`), at most `2^58`
(`seenOk_work_bytes`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

/-- A stack of places of at most `2^57` items fits in bytes. -/
theorem StackOk.bytes {s : eval.stacks.PlaceStack} {B : Nat} (h : StackOk s B)
    (hB : B ≤ 2 ^ 57) : VecFits s.items.val.length pendingBytes := by
  have := h.2
  unfold VecFits pendingBytes isizeMax
  omega

/-- A stack of ids of at most `2^58` items fits in bytes. -/
theorem IdStackOk.bytes {s : eval.stacks.IdStack} {B : Nat} (h : IdStackOk s B)
    (hB : B ≤ 2 ^ 58) : VecFits s.items.val.length slotBytes := by
  have := h.2
  unfold VecFits slotBytes isizeMax
  omega

/-- Every state of the loop of `run_place` has a stack that fits in bytes, for an answer of
reference within `longest`. -/
theorem runInv_stack_bytes {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E : List Entry}
    {heap0 : eval.heap.Heap} {es0 : List Entry} {π0 : Place} {keep : Bool}
    {kept0 : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      eval.stacks.PlaceStack}
    (h : RunInv ctx c L E heap0 es0 π0 keep kept0 st) (hE : E.length ≤ longest) :
    VecFits st.2.2.2.items.val.length pendingBytes := by
  obtain ⟨es, ps, is, hext, hgrow, henv, hA, hsi, hkept⟩ := h
  refine hsi.1.bytes ?_
  unfold longest at hE
  omega

/-- The stack of a scan whose values are below `2^58` fits in bytes. -/
theorem seenOk_work_bytes {scan : eval.machine.Scan} {N : Nat} {S : List Usize}
    (h : SeenOk scan N S) (hN : N ≤ 2 ^ 58) : VecFits scan.work.items.val.length slotBytes :=
  h.2.2.2.1.bytes hN

end Lemma.Machine
