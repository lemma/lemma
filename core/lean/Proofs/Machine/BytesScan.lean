module
public import Proofs.Machine.ScanValue
public import Proofs.Machine.ExplainWalk

/-! Package M (the machine): the set of places of a scan and the memo `seen` of `explain_place` fit
in bytes. The places of the scan of a value are the places of its pending elements, distinct, so
at most one per pending cell of the heap (`scan_places_length_le`); a set of places has at most 16
slots or four times its places (`PlaceSetRep`). The memo `seen` of the walk of an explanation holds
distinct entries of the memo, and only pushes, so its index is `Doubled` (`Walk`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

/-- The places of the pending elements of a value, each once, are at most the cells of the heap:
each is the place of a pending cell, and no two places are that of one cell. -/
theorem scan_places_length_le {nodes : List ir.program.Node} {heap : eval.heap.Heap} {x : Usize}
    {w : Value} (hx : ValueRep nodes heap x.val w) {ps : List Place} (hnd : ps.Nodup)
    (hmem : ∀ π, π ∈ ps ↔ ∃ (ts : List Thunk) (t : Thunk) (e : Expr) (Φ : Frame),
      w = .list ts ∧ t ∈ ts ∧ t = .pending e Φ ∧ π = ⟨Φ, e⟩) :
    ps.length ≤ heap.cells.val.length := by
  obtain ⟨cell, hcell, -⟩ := scan_valueRep_cell hx
  obtain ⟨pl, hpl, hplmem⟩ := parts_places_rep hx hcell
  exact pending_places_length_le hpl ps hnd fun π hπ => (hplmem π).mpr ((hmem π).mp hπ)

/-- The set of places that `scan_value` gives fits in bytes, for a heap of at most `2 ^ 56` cells:
its places, the entries of its table and the slots of its index. -/
theorem scan_places_bytes {nodes : List ir.program.Node} {heap : eval.heap.Heap} {x : Usize}
    {w : Value} (hx : ValueRep nodes heap x.val w) {s : eval.machine.PlaceSet} {ps : List Place}
    (hps : PlaceSetRep nodes heap s ps) (hnd : ps.Nodup)
    (hmem : ∀ π, π ∈ ps ↔ ∃ (ts : List Thunk) (t : Thunk) (e : Expr) (Φ : Frame),
      w = .list ts ∧ t ∈ ts ∧ t = .pending e Φ ∧ π = ⟨Φ, e⟩)
    (hN : heap.cells.val.length ≤ 2 ^ 56) :
    VecFits s.places.val.length placeBytes ∧ VecFits s.index.entries.val.length keyEntryBytes ∧
      VecFits s.index.slots.val.length slotBytes :=
  hps.bytes (le_trans (scan_places_length_le hx hnd hmem) hN)

/-- The memo `seen` of the walk of an explanation fits in bytes, for a memo of at most `2 ^ 56`
entries: it holds distinct indices below them, and its index is `Doubled`. -/
theorem walk_seen_bytes {v : List eval.outcome.Entry} {n : Nat} {seen : eval.outcome.Memo}
    {stack : eval.stacks.PlaceStack} {D S : List Nat} (hW : Walk v n seen stack D S)
    (hn : n ≤ 2 ^ 56) :
    VecFits seen.entries.val.length entryBytes ∧ VecFits seen.slots.val.length slotBytes := by
  have hl := seenRep_length hW.1 hW.2.2.2.1
  have hX := nodup_length_le hW.2.2.2.1 hW.2.2.2.2.1
  refine ⟨?_, hW.2.2.2.2.2.bytes (by omega)⟩
  unfold VecFits entryBytes isizeMax
  omega

/-- In every state of the walk of an explanation of an answer within `longest`, the memo `seen`
fits in bytes. -/
theorem walkInv_seen_bytes {ctx : eval.context.Ctx} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} {h0 : eval.heap.Heap} {π : Place}
    {q : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec eval.outcome.Place ×
      alloc.vec.Vec Usize × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      eval.stacks.PlaceStack}
    (h : WalkInv ctx c memo es h0 π q) (hl : es.length ≤ longest) :
    VecFits q.2.1.entries.val.length entryBytes ∧ VecFits q.2.1.slots.val.length slotBytes := by
  obtain ⟨D, S, hW, -⟩ := h
  exact walk_seen_bytes hW (by unfold longest at hl; omega)

end Lemma.Machine
