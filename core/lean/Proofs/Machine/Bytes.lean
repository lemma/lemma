module
public import Proofs.Machine.Explain
public import Proofs.Bytes.KeyedSize

/-! Package M (the machine): the heap and the memo that `eval`, `sweep` and `total` return fit in the
bytes of a Rust `Vec` (`HeapBytes`). The cells that the machine adds are bounded by the entries of
the answer, at most `longest`, each by at most `2^29 + 2^27 + 2^22 + 28` and together by the
supplied values they read, at most `2^40` (`total_run_cells`, `sweep_run_cells`, `supSum_le`); every
other vector of the heap that its
invariants bound has at most as many items as the heap has cells (`ChunksFew`, `LookupsAgree`), and
no item of these is larger than a `KeyedIndex`. The memo has at most `longest` entries, and its
index at most four times as many slots, or 16 (`MemoDoubled`, kept by `AnswerEnv`). -/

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

/-- A large number of a valid rational has at most 2048 limbs: 1024 for the numerator and as many
for the denominator, which are below `2^32768` (`InLimit`). -/
theorem large_len_le {heap : eval.heap.Heap} {neg : Bool} {s : eval.heap.Span} {n : Usize}
    {r : math.rationals.Rational} (h : NumberRep heap (.Large neg s n) r)
    (hv : Rational.Valid r) : s.len.val ≤ 2048 := by
  obtain ⟨p, rfl, -, hsp, hn, hnum, hden⟩ := h
  have hop : Operand (.Large p) := hv
  have hw : Rational.Wf (.Large p) := hop.wf
  have hf := (hw.fits_iff).mp hop.fits
  have hpw : Parts.Wf p := hw.1
  have hlim : limit = base ^ 1024 := by
    unfold limit limitBits base
    rw [show (4294967296 : ℕ) = 2 ^ 32 by norm_num, ← pow_mul]
  have h1 : p.numerator.limbs.val.length ≤ 1024 :=
    (Natural.length_iff hpw.numerator).mpr (by rw [← hlim]; exact hf.1)
  have h2 : p.denominator.limbs.val.length ≤ 1024 :=
    (Natural.length_iff hpw.denominator).mpr (by rw [← hlim]; exact hf.2)
  rw [hnum, List.length_take] at h1
  rw [hden, List.length_drop] at h2
  have hl := HeapSpec.spanOf_length hsp
  omega

theorem numberWordLens_le {heap : eval.heap.Heap} {x : eval.heap.Number}
    {r : math.rationals.Rational} (h : NumberRep heap x r) (hv : Rational.Valid r) :
    ∀ k ∈ numberWordLens x, k ≤ 2048 := by
  cases x with
  | Small _ => simp [numberWordLens]
  | Large neg s n =>
    simp only [numberWordLens, List.mem_singleton, forall_eq]
    exact large_len_le h hv

/-- Every range that a cell of a well-formed heap with small cells holds has at most
`2 ^ 51 + n` items, for `n` cells: lists, tables and texts below `2 ^ 51`, limbs at most 2048
(`CellValid`), and the enclosings of a subject and the sources of a violation at most `n`. -/
theorem lens_le {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    (hs : CellsSmall heap) {c : eval.heap.Cell} (hc : c ∈ heap.cells.val) :
    (∀ k ∈ idLens c, k ≤ 2 ^ 51 + heap.cells.val.length) ∧
    (∀ k ∈ wordLens c, k ≤ 2 ^ 51 + heap.cells.val.length) ∧
    (∀ k ∈ dimLens c, k ≤ 2 ^ 51 + heap.cells.val.length) ∧
    (∀ k ∈ rowLens c, k ≤ 2 ^ 51 + heap.cells.val.length) ∧
    (∀ k ∈ argLens c, k ≤ 2 ^ 51 + heap.cells.val.length) ∧
    (∀ k ∈ enclosingLens c, k ≤ 2 ^ 51 + heap.cells.val.length) := by
  have hsm := hs c hc
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
  have hv := hw.2.2.2.2.2.2.2.2.2.2.1 i c hi
  have hnl : nameLimit ≤ 2 ^ 51 := by unfold nameLimit; norm_num
  cases c with
  | List s =>
    simp only [CellSmall] at hsm
    simp [idLens, wordLens, dimLens, rowLens, argLens, enclosingLens]
    omega
  | Keyed r v =>
    simp only [CellSmall] at hsm
    simp [idLens, wordLens, dimLens, rowLens, argLens, enclosingLens]
    omega
  | Violation s =>
    simp only [CellSmall] at hsm
    simp [idLens, wordLens, dimLens, rowLens, argLens, enclosingLens]
    omega
  | Text s =>
    simp only [CellSmall] at hsm
    simp [idLens, wordLens, dimLens, rowLens, argLens, enclosingLens]
    omega
  | Instance _ _ s =>
    simp only [CellSmall] at hsm
    simp [idLens, wordLens, dimLens, rowLens, argLens, enclosingLens]
    omega
  | Subject _ _ s =>
    simp only [CellSmall] at hsm
    simp [idLens, wordLens, dimLens, rowLens, argLens, enclosingLens]
    omega
  | Num x =>
    obtain ⟨r, hr, hrv⟩ := hv
    have := numberWordLens_le hr hrv
    simp only [idLens, wordLens, dimLens, rowLens, argLens, enclosingLens, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true, true_and]
    intro k hk
    have := this k hk
    omega
  | Amount x m =>
    obtain ⟨r, hr, hrv⟩ := hv
    have := numberWordLens_le hr hrv
    refine ⟨by simp [idLens], fun k hk => by have := this k hk; omega, ?_, by simp [rowLens],
      by simp [argLens], by simp [enclosingLens]⟩
    cases m with
    | Ratio => simp [dimLens, measDimLens]
    | Dimension s =>
      simp only [CellSmall] at hsm
      simp only [dimLens, measDimLens, List.mem_singleton, forall_eq]
      omega
  | Source j q =>
    simp only [CellSmall] at hsm
    refine ⟨fun k hk => by have := hsm k hk; omega, ?_, by simp [dimLens], by simp [rowLens],
      by simp [argLens], by simp [enclosingLens]⟩
    cases q with
    | ScalePositive _ _ x =>
      obtain ⟨r, hr, hrv⟩ := hv
      intro k hk
      have := numberWordLens_le hr hrv k hk
      omega
    | _ => simp [wordLens, reqWordLens]
  | _ => simp [idLens, wordLens, dimLens, rowLens, argLens, enclosingLens]

/-- The chunks of an array fit in bytes when every range of a cell is at most `B` items and a
`Vec` of `max 65536 B` items fits (`ChunksSized`). -/
theorem chunksFit_of {α : Type} {chunks : List (alloc.vec.Vec α)} {cells : List eval.heap.Cell}
    {lens : eval.heap.Cell → List Nat} {b B : Nat} (hs : ChunksSized chunks cells lens)
    (hl : ∀ c ∈ cells, ∀ k ∈ lens c, k ≤ B) (hB : VecFits (max 65536 B) b) : ChunksFit chunks b := by
  intro w hw
  rcases hs w hw with h | ⟨c, hc, k, hk, h⟩
  · exact VecFits.mono hB (le_trans h (le_max_left _ _)) le_rfl
  · exact VecFits.mono hB (le_trans h (le_trans (hl c hc k hk) (le_max_right _ _))) le_rfl

/-- The vectors of a well-formed heap with small cells fit in bytes when its cells do at the bytes
of a `KeyedIndex`, the largest item that the heap holds per cell; the slots of its indexes are at
most four times the cells, or 16 (`HeapSized`), each of `slotBytes`, every chunk of an array
has at most `65536` items or a range of a cell, at most `2 ^ 51` and the cells (`lens_le`), and every
vector of every index of a table with keys at most the rows of its table, at most `2 ^ 30`
(`LookupsSized`, `KeyedIndexSized.fits`). -/
theorem heapBytes_of_cells {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (hsm : CellsSmall heap)
    (h : VecFits heap.cells.val.length keyedIndexBytes) :
    HeapBytes heap := by
  have hL := fun c hc => lens_le hw hsm (c := c) hc
  have hKI : ∀ L ∈ heap.lookups.val, KeyedIndexFits L := by
    intro L hL
    obtain ⟨i, r, v, hi, hs⟩ := hw.sized.2.2.1 L hL
    have hc := hsm _ (List.mem_of_getElem? hi)
    simp only [CellSmall] at hc
    exact hs.fits hc.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hch, -, hlk, hsz⟩ := hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hch
  obtain ⟨-, ⟨h8, h9, -⟩, -⟩ := hlk
  obtain ⟨hs1, hs2, -, hci, hcw, hcd, hcr, hca, hce⟩ := hsz
  have hsl : ∀ {s n : Nat}, s ≤ max 16 (4 * n) → n ≤ heap.cells.val.length →
      VecFits s slotBytes := by
    intro s n hs hn
    unfold VecFits keyedIndexBytes at h
    unfold VecFits slotBytes
    omega
  have hB : ∀ b, b ≤ 24 → VecFits (max 65536 (2 ^ 51 + heap.cells.val.length)) b := by
    intro b hb
    unfold VecFits keyedIndexBytes isizeMax at h
    unfold VecFits isizeMax
    have : (2 * max 65536 (2 ^ 51 + heap.cells.val.length) + 4) * b ≤
        (2 * max 65536 (2 ^ 51 + heap.cells.val.length) + 4) * 24 := Nat.mul_le_mul_left _ hb
    omega
  have hc : cellBytes ≤ keyedIndexBytes := by unfold cellBytes keyedIndexBytes; omega
  have hk : chunkBytes ≤ keyedIndexBytes := by unfold chunkBytes keyedIndexBytes; omega
  have ht : tyBytes ≤ keyedIndexBytes := by unfold tyBytes keyedIndexBytes; omega
  have he : keyEntryBytes ≤ keyedIndexBytes := by unfold keyEntryBytes keyedIndexBytes; omega
  exact ⟨VecFits.mono h le_rfl hc, VecFits.mono h h1 hk, VecFits.mono h h2 hk,
    VecFits.mono h h3 hk, VecFits.mono h h4 hk, VecFits.mono h h5 hk, VecFits.mono h h6 hk,
    VecFits.mono h h7 ht, VecFits.mono h h8 le_rfl, VecFits.mono h h9 he, hsl hs1 le_rfl,
    hsl hs2 h9,
    chunksFit_of hci (fun c hc => (hL c hc).1) (hB idBytes (by unfold idBytes; omega)),
    chunksFit_of hcw (fun c hc => (hL c hc).2.1) (hB wordBytes (by unfold wordBytes; omega)),
    chunksFit_of hcd (fun c hc => (hL c hc).2.2.1) (hB dimBytes (by unfold dimBytes; omega)),
    chunksFit_of hcr (fun c hc => (hL c hc).2.2.2.1) (hB rowBytes (by unfold rowBytes; omega)),
    chunksFit_of hca (fun c hc => (hL c hc).2.2.2.2.1) (hB argBytes (by unfold argBytes; omega)),
    chunksFit_of hce (fun c hc => (hL c hc).2.2.2.2.2) (hB enclosingBytes
      (by unfold enclosingBytes; omega)), hKI⟩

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

/-- The entries and the slots of the memo of an answer within `longest` fit in bytes: its index is
`MemoDoubled`, so it has at most four times as many slots as entries, or 16. -/
theorem memoBytes_env {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {m : eval.outcome.Memo} {es : List Entry} (henv : AnswerEnv ctx heap c L m es)
    (hl : es.length ≤ longest) :
    VecFits m.entries.val.length entryBytes ∧ VecFits m.slots.val.length slotBytes := by
  refine ⟨memoBytes henv.2.2.2.2.2.1 hl, henv.doubled.bytes ?_⟩
  rw [henv.2.2.2.2.2.1.1.length_eq]
  unfold longest at hl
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
  exact ⟨m2, h2, hev,
    heapBytes_of_cells hwfr henv.2.2.2.2.2.2.2.2.1 (vecFits_of_machine hE hes (by omega)),
    memoBytes_env henv (by omega)⟩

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
  exact ⟨m2, h2, hev,
    heapBytes_of_cells hwfr henv.2.2.2.2.2.2.2.2.1 (vecFits_of_machine hE hes (by omega)),
    memoBytes_env henv (by omega)⟩

theorem eval_bytes (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    EvalBytes := by
  intro ctx heap c L hrep hwf hinit hrepr hδ hset
  obtain ⟨E, hEl, hE30, hDB, hNum, hCost, hHas, hPC⟩ := reference (hdet c) hrepr hset
  have hSh := shapeCostOk_answer hset hEl.1 hEl.placedIn
  have hSupE := supSum_le hset hrepr hEl.1 hEl.placedIn
  have hmax := usizeMax_of hrepr
  obtain ⟨roots, heap1, psR, hrp, hext, hwf1, hcs1, hlen1, hpsR, hF, hiff⟩ :=
    start_roots hrep hwf hinit hrepr hset
  obtain ⟨m0, hm0, hm0e, hm0x, hm0s⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
  have henv0 := start_env hrep hwf hrepr hδ hset hext hwf1 hcs1 hlen1 hm0e hm0x hm0s
  have hrun := run_eval_spec hS hC (hdet c) hEl.1 hEl.placedIn hDB hNum hCost hHas hPC hSh hSupE
    (by omega) henv0 (by omega) (roots := alloc.vec.Vec.deref roots) (psR := psR)
    (by simpa [alloc.vec.Vec.deref] using hF) (fun π h => (hiff π).mpr h)
    (fun π h => hasEntry_idx (hEl.2.1 π (Swept.root ((hiff π).mpr h))))
  obtain ⟨⟨h2, m2⟩, hr, es, -, hgrow, henv, hsub, -, -⟩ := spec_imp_exists hrun
  have hg : h2.cells.val.length ≤ heap1.cells.val.length +
      (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length + supSum c es := hgrow
  have hev : eval.eval ctx heap = ok (m2, h2) := by
    unfold eval.eval eval.eval_with_roots
    rw [hrp]
    simp [MemoSpec.memo_capacity_eq, hm0, hr]
  have hwfr : WfHeap ctx.program.exprs.nodes.val h2 := henv.2.1.2.2.1
  have hes := entries_le hEl.1 henv.2.2.2.2.2.2.1 hsub
  have hE : E.length ≤ longest := le_trans hEl.2.2.1 hset.planned.hlimit
  have hSes := supSum_le_of_ref henv.2.2.2.2.2.2.1 hsub hSupE
  exact ⟨m2, h2, hev,
    heapBytes_of_cells hwfr henv.2.2.2.2.2.2.2.2.1 (vecFits_of_machine hE hes (by omega)),
    memoBytes_env henv (by omega)⟩

/-- The machine returns heaps and memos (entries and slots) that fit in bytes when the rule of every
place meets its law. -/
theorem bytes_of_step (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    EvalBytes ∧ SweepBytes ∧ TotalBytes :=
  ⟨eval_bytes hS hC hdet, sweep_bytes hS hC hdet, total_bytes hS hC hdet⟩

end Lemma.Machine
