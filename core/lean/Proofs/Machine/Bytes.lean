module
public import Proofs.Machine.Explain

/-! Package M (the machine): the heap and the memo that `eval`, `sweep` and `total` return fit in the
bytes of a Rust `Vec` (`HeapBytes`). The cells that the machine adds are bounded by the entries of
the answer, at most `longest`, each by at most `2^29 + 2^27 + 2^22 + 28` and together by the
supplied values they read, at most `2^40` (`total_run_cells`, `sweep_run_cells`, `supSum_le`); every
other vector of the heap that its
invariants bound has at most as many items as the heap has cells (`ChunksFew`, `LookupsAgree`), and
no item of these is larger than a `KeyedIndex`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

/-- A shorter `Vec` of smaller items fits when a longer one of larger items does. -/
theorem VecFits.mono {n m b b' : Nat} (h : VecFits m b') (hn : n ≤ m) (hb : b ≤ b') :
    VecFits n b := by
  unfold VecFits at *
  have : (2 * n + 4) * b ≤ (2 * m + 4) * b' := Nat.mul_le_mul (by omega) hb
  omega

/-- A `Vec` that fits in bytes has fewer items than `Usize.max`: the room of the Aeneas model
follows from that of the bytes. -/
theorem VecFits.lt_usizeMax {n b : Nat} (h : VecFits n b) (hb : 1 ≤ b)
    (hmax : Usize.max = 2 ^ 64 - 1) : n < Usize.max := by
  unfold VecFits isizeMax at h
  have : 2 * n + 4 ≤ (2 * n + 4) * b := Nat.le_mul_of_pos_right _ hb
  omega

/-- The vectors of a well-formed heap fit in bytes when its cells do at the bytes of a
`KeyedIndex`, the largest item that the heap holds per cell. -/
theorem heapBytes_of_cells {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (h : VecFits heap.cells.val.length keyedIndexBytes) :
    HeapBytes heap := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hch, -, hlk⟩ := hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hch
  obtain ⟨-, ⟨h8, h9, -⟩, -⟩ := hlk
  have hc : cellBytes ≤ keyedIndexBytes := by unfold cellBytes keyedIndexBytes; omega
  have hk : chunkBytes ≤ keyedIndexBytes := by unfold chunkBytes keyedIndexBytes; omega
  have ht : tyBytes ≤ keyedIndexBytes := by unfold tyBytes keyedIndexBytes; omega
  have he : keyEntryBytes ≤ keyedIndexBytes := by unfold keyEntryBytes keyedIndexBytes; omega
  exact ⟨VecFits.mono h le_rfl hc, VecFits.mono h h1 hk, VecFits.mono h h2 hk,
    VecFits.mono h h3 hk, VecFits.mono h h4 hk, VecFits.mono h h5 hk, VecFits.mono h h6 hk,
    VecFits.mono h h7 ht, VecFits.mono h h8 le_rfl, VecFits.mono h h9 he⟩

/-- The cells of the heap that `total` returns, for an answer of reference within `longest`, fit
at the bytes of a `KeyedIndex`: with `L = longest = 2^25 - 1` the bound is
`2^40 + 2^32 + 1 + (2^29 + 2^27 + 2^22 + 28) * L + 2^40 + 3L + 2L^2 = 24912738987802596`, and
`VecFits` needs at most `(2^63 - 1) / 336 = 27450512014448737`. -/
theorem vecFits_of_machine {E es n : Nat} (hE : E ≤ longest) (hes : es ≤ E)
    (h : n ≤ 2 ^ 40 + 2 ^ 32 + 1 + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es + 2 ^ 40 + 3 * E +
      2 * (E * E)) :
    VecFits n keyedIndexBytes := by
  have hEE : E * E ≤ longest * longest := Nat.mul_le_mul hE hE
  unfold longest at hE hEE
  unfold VecFits keyedIndexBytes isizeMax
  omega

/-- The entries of a memo that stands for an answer within `longest` fit in bytes. -/
theorem memoBytes {c : Ctx} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {m : eval.outcome.Memo} {es : List Entry} (hm : MemoRep c nodes heap m es)
    (hl : es.length ≤ longest) : VecFits m.entries.val.length entryBytes := by
  rw [hm.1.length_eq]
  unfold longest at hl
  unfold VecFits entryBytes isizeMax
  omega

theorem total_bytes (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    TotalBytes := by
  intro ctx heap c L hrep hwf hinit hrepr hδ hset
  obtain ⟨E, m2, h2, es, ⟨hEl, -⟩, hev, -, hgrow, henv, hsub, -, -⟩ :=
    total_run_cells hS hC hdet hrep hwf hinit hrepr hδ hset
  have hwfr : WfHeap ctx.program.exprs.nodes.val h2 := henv.2.1.2.2.1
  have hes := entries_le hEl.1 henv.2.2.2.2.2.2.1 hsub
  have hE : E.length ≤ longest := le_trans hEl.2.2.1 hset.planned.hlimit
  have hSes := supSum_le_of_ref henv.2.2.2.2.2.2.1 hsub
    (supSum_le hset hrepr hEl.1 hEl.placedIn)
  exact ⟨m2, h2, hev, heapBytes_of_cells hwfr (vecFits_of_machine hE hes (by omega)),
    memoBytes henv.2.2.2.2.2.1 (by omega)⟩

theorem sweep_bytes (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    SweepBytes := by
  intro ctx heap c L hrep hwf hinit hrepr hδ hset
  obtain ⟨E, m2, h2, es, ⟨hEl, -⟩, hev, -, hgrow, henv, hsub, -, -⟩ :=
    sweep_run_cells hS hC hdet hrep hwf hinit hrepr hδ hset
  have hwfr : WfHeap ctx.program.exprs.nodes.val h2 := henv.2.1.2.2.1
  have hes := entries_le hEl.1 henv.2.2.2.2.2.2.1 hsub
  have hE : E.length ≤ longest := le_trans hEl.2.2.1 hset.planned.hlimit
  have hSes := supSum_le_of_ref henv.2.2.2.2.2.2.1 hsub
    (supSum_le hset hrepr hEl.1 hEl.placedIn)
  exact ⟨m2, h2, hev, heapBytes_of_cells hwfr (vecFits_of_machine hE hes (by omega)),
    memoBytes henv.2.2.2.2.2.1 (by omega)⟩

theorem eval_bytes (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    EvalBytes := by
  intro ctx heap c L hrep hwf hinit hrepr hδ hset
  obtain ⟨E, hEl, hE30, hDB, hNum, hCost, hHas, hPC⟩ := reference (hdet c) hrepr hset
  have hSh := shapeCostOk_answer hset hEl.1 hEl.placedIn
  have hSupE := supSum_le hset hrepr hEl.1 hEl.placedIn
  have hmax := usizeMax_of hrepr
  obtain ⟨roots, heap1, psR, hrp, hext, hwf1, hcs1, hlen1, hpsR, hF, hiff⟩ :=
    start_roots hrep hwf hinit hrepr hset
  obtain ⟨m0, hm0, hm0e, hm0x⟩ := spec_imp_exists MemoSpec.new_spec
  have henv0 := start_env hrep hwf hrepr hδ hset hext hwf1 hcs1 hlen1 hm0e hm0x
  have hrun := run_eval_spec hS hC (hdet c) hEl.1 hEl.placedIn hDB hNum hCost hHas hPC hSh hSupE
    (by omega) henv0 (by omega) (roots := alloc.vec.Vec.deref roots) (psR := psR)
    (by simpa [alloc.vec.Vec.deref] using hF) (fun π h => (hiff π).mpr h)
    (fun π h => hasEntry_idx (hEl.2.1 π (Swept.root ((hiff π).mpr h))))
  obtain ⟨⟨h2, m2⟩, hr, es, -, hgrow, henv, hsub, -, -⟩ := spec_imp_exists hrun
  have hg : h2.cells.val.length ≤ heap1.cells.val.length +
      (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length + supSum c es := hgrow
  have hev : eval.eval ctx heap = ok (m2, h2) := by
    unfold eval.eval
    rw [hrp]
    simp [hm0, hr]
  have hwfr : WfHeap ctx.program.exprs.nodes.val h2 := henv.2.1.2.2.1
  have hes := entries_le hEl.1 henv.2.2.2.2.2.2.1 hsub
  have hE : E.length ≤ longest := le_trans hEl.2.2.1 hset.planned.hlimit
  have hSes := supSum_le_of_ref henv.2.2.2.2.2.2.1 hsub hSupE
  exact ⟨m2, h2, hev, heapBytes_of_cells hwfr (vecFits_of_machine hE hes (by omega)),
    memoBytes henv.2.2.2.2.2.1 (by omega)⟩

/-- The machine returns heaps and memos that fit in bytes when the rule of every place meets its
law. -/
theorem bytes_of_step (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    EvalBytes ∧ SweepBytes ∧ TotalBytes :=
  ⟨eval_bytes hS hC hdet, sweep_bytes hS hC hdet, total_bytes hS hC hdet⟩

end Lemma.Machine
