module
public import Proofs.Machine.RunLoop1
public import Proofs.Machine.RunPlaced
public import Proofs.Machine.ScanAbsorb

/-! Package M (the machine): the table of the processed places of the loops over the queue
(`run` with the sweep, `run_total`) fits in bytes. It holds one entry for each processed place,
which is a place of the answer of reference (`places_le`), and its index has at most 16 slots or
four times its entries (kept by `Loop1Inv` and `PlacedInv` from `SlotsAdd` of every insert). The
tables of a scan (`seen`, `instance_index`) hold distinct ids of cells, each with the same bound of
its slots (`SeenOk`, `InstsOk`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

/-- A table of at most `2^56` entries, whose slots are at most 16 or four times its entries, fits
in bytes. -/
theorem table_bytes_of {t : eval.table.KeyTable}
    (hs : t.slots.val.length ≤ max 16 (4 * t.entries.val.length))
    (hn : t.entries.val.length ≤ 2 ^ 56) :
    VecFits t.entries.val.length keyEntryBytes ∧ VecFits t.slots.val.length slotBytes := by
  unfold VecFits keyEntryBytes slotBytes isizeMax
  omega

/-- Every state of the loop of `run` over the queue has a table of processed places that fits in
bytes, for an answer of reference within `longest`. -/
theorem loop1Inv_processed_bytes {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E : List Entry}
    {heap0 : eval.heap.Heap} {psR : List Place}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec eval.outcome.Place ×
      eval.table.KeyTable × Usize}
    (hdet : Determinism c) (hE : IsAnswer c E)
    (hEL : ∀ π, Swept c (Memo.ofEntries E) π → HasEntry E π) (hEl : E.length ≤ longest)
    (h : Loop1Inv ctx c L E heap0 psR st) :
    VecFits st.2.2.2.1.entries.val.length keyEntryBytes ∧
      VecFits st.2.2.2.1.slots.val.length slotBytes := by
  obtain ⟨-, es, qL, pL, -, -, henv, hsub, -, -, hp, hpnd, hsw, hpE, -, -, -, -, hslP⟩ := h
  have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
  have hpL : st.2.2.2.1.entries.val.length = pL.length := placesHeld_length hp
  have hlesE := ofEntries_le_ref hdet hA hE hsub
  have hpl_le : pL.length ≤ E.length :=
    places_le hE hpnd (fun π hπ => hEL π (Swept.mono hlesE (hsw π (hpE π hπ).2)))
  unfold longest at hEl
  exact table_bytes_of hslP (by omega)

/-- Every state of the loop of `run_total` over the queue has a table of processed places that fits
in bytes, for an answer of reference within `longest`. -/
theorem placedInv_processed_bytes {ctx : eval.context.Ctx} {c : Ctx} {L : Limits}
    {E : List Entry} {heap0 : eval.heap.Heap} {psR : List Place}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      alloc.vec.Vec eval.outcome.Place × eval.table.KeyTable × Usize}
    (hE : IsAnswer c E) (hEl : E.length ≤ longest) (h : PlacedInv ctx c L E heap0 psR st) :
    VecFits st.2.2.2.2.1.entries.val.length keyEntryBytes ∧
      VecFits st.2.2.2.2.1.slots.val.length slotBytes := by
  obtain ⟨-, es, qL, pL, eL, -, -, -, -, -, -, -, hsub, -, -, hp, hpnd, -, hpE, -, -, -, -,
    hslP⟩ := h
  have hpL : st.2.2.2.2.1.entries.val.length = pL.length := placesHeld_length hp
  have hpl_le : pL.length ≤ E.length := by
    refine places_le hE hpnd (fun π hπ => ?_)
    obtain ⟨e, he, hep⟩ := (hpE π hπ).1
    obtain ⟨e', he', hp'⟩ := hsub e he
    exact ⟨e', he', hp'.trans hep⟩
  unfold longest at hEl
  exact table_bytes_of hslP (by omega)

/-- Every state of the loop of `run` over the queue has a queue that fits in bytes: at most the
roots and, for each processed place, the places that its value finds (`E` at most), for an answer of
reference within `longest` and at most `2^32` roots. -/
theorem loop1Inv_queue_bytes {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E : List Entry}
    {heap0 : eval.heap.Heap} {psR : List Place}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec eval.outcome.Place ×
      eval.table.KeyTable × Usize}
    (hdet : Determinism c) (hE : IsAnswer c E)
    (hEL : ∀ π, Swept c (Memo.ofEntries E) π → HasEntry E π) (hEl : E.length ≤ longest)
    (hpsR : psR.length ≤ 2 ^ 32) (h : Loop1Inv ctx c L E heap0 psR st) :
    VecFits st.2.2.1.val.length placeBytes := by
  obtain ⟨-, es, qL, pL, -, -, henv, hsub, -, -, -, hpnd, hsw, hpE, -, -, -, hq, -⟩ := h
  have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
  have hlesE := ofEntries_le_ref hdet hA hE hsub
  have hpl_le : pL.length ≤ E.length :=
    places_le hE hpnd (fun π hπ => hEL π (Swept.mono hlesE (hsw π (hpE π hπ).2)))
  have hm : pL.length * E.length ≤ longest * longest :=
    Nat.mul_le_mul (le_trans hpl_le hEl) hEl
  unfold longest at hm
  unfold VecFits placeBytes isizeMax
  omega

/-- Every state of the loop of `run_total` over the queue has a queue that fits in bytes, and the
reads it keeps are one list for each entry (`KeptRep`), for an answer of reference within
`longest` and at most `2^32` roots. -/
theorem placedInv_queue_bytes {ctx : eval.context.Ctx} {c : Ctx} {L : Limits}
    {E : List Entry} {heap0 : eval.heap.Heap} {psR : List Place}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      alloc.vec.Vec eval.outcome.Place × eval.table.KeyTable × Usize}
    (hE : IsAnswer c E) (hEl : E.length ≤ longest)
    (hpsR : psR.length ≤ 2 ^ 32) (h : PlacedInv ctx c L E heap0 psR st) :
    VecFits st.2.2.2.1.val.length placeBytes ∧ VecFits st.2.2.1.val.length chunkBytes := by
  obtain ⟨-, es, qL, pL, eL, -, -, -, -, -, henv, hkept, hsub, -, -, -, hpnd, -, hpE, -, -, -,
    hq, -⟩ := h
  have hpl_le : pL.length ≤ E.length := by
    refine places_le hE hpnd (fun π hπ => ?_)
    obtain ⟨e, he, hep⟩ := (hpE π hπ).1
    obtain ⟨e', he', hp'⟩ := hsub e he
    exact ⟨e', he', hp'.trans hep⟩
  have hm : pL.length * E.length ≤ longest * longest :=
    Nat.mul_le_mul (le_trans hpl_le hEl) hEl
  have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
  have hes := entries_le hE hA hsub
  have hk : st.2.2.1.val.length = es.length := hkept.length_eq
  unfold longest at hm hEl
  unfold VecFits placeBytes chunkBytes isizeMax
  omega

/-- The table of the values that a scan has reached fits in bytes, for a heap of at most `2^56`
cells. -/
theorem seenOk_seen_bytes {scan : eval.machine.Scan} {N : Nat} {S : List Usize}
    (h : SeenOk scan N S) (hN : N ≤ 2 ^ 56) :
    VecFits scan.seen.entries.val.length keyEntryBytes ∧
      VecFits scan.seen.slots.val.length slotBytes := by
  have hl : scan.seen.entries.val.length = S.length := by
    rw [tableHolds_length h.1, List.length_map]
  have hS := scan_nodup_length_le S N h.2.1 h.2.2.1
  exact table_bytes_of h.2.2.2.2.2 (by omega)

/-- The table of the instances that a scan has reached fits in bytes, for a heap of at most `2^56`
cells. -/
theorem instsOk_index_bytes {scan : eval.machine.Scan} {N : Nat} (h : InstsOk scan N)
    (hN : N ≤ 2 ^ 56) :
    VecFits scan.instance_index.entries.val.length keyEntryBytes ∧
      VecFits scan.instance_index.slots.val.length slotBytes := by
  have hl : scan.instance_index.entries.val.length = scan.instances.val.length := by
    rw [tableHolds_length h.1, List.length_map]
  have hS := scan_nodup_length_le scan.instances.val N h.2.1 h.2.2.1
  exact table_bytes_of h.2.2.2 (by omega)

end Lemma.Machine
