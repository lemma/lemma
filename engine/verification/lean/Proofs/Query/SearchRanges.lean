module
public import Proofs.Bytes.CellRanges
public import Proofs.Query.RustSearchHyp
public import Proofs.Steps.Replay

/-! Storage for the ranges of cells created during a search. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room

namespace Lemma.Link.QuerySearch

open HeapSpec

def NewRanges (h h' : eval.heap.Heap) : Prop :=
  ∀ i c, h.cells.val.length ≤ i → h'.cells.val[i]? = some c → CellRanges c

theorem NewRanges.refl (h : eval.heap.Heap) : NewRanges h h := by
  intro i c lo get
  exact False.elim (Nat.not_lt_of_ge lo (List.getElem?_eq_some_iff.mp get).1)

theorem NewRanges.trans {a b c : eval.heap.Heap} (ab : NewRanges a b) (bc : NewRanges b c)
    (ext : HeapExtends b c) : NewRanges a c := by
  intro i x lo get
  by_cases mid : b.cells.val.length ≤ i
  · exact bc i x mid get
  obtain ⟨suffix, eq⟩ := ext.1
  rw [← eq, List.getElem?_append_left (Nat.lt_of_not_ge mid)] at get
  exact ab i x lo get

theorem HeapRanges.extend {a b : eval.heap.Heap} (prior : HeapRanges a)
    (ext : HeapExtends a b) (growth : NewRanges a b) : HeapRanges b := by
  intro c hc
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp hc
  by_cases lo : a.cells.val.length ≤ i
  · exact growth i c lo get
  obtain ⟨suffix,eq⟩ := ext.1
  rw [← eq, List.getElem?_append_left (Nat.lt_of_not_ge lo)] at get
  exact prior c (List.mem_of_getElem? get)

theorem HeapRanges.stepRoomAt {nodes : List ir.program.Node} {h : eval.heap.Heap}
    (ranges : HeapRanges h) (used : h.cells.val.length * bCell ≤ AddressWidth.w32.roomLimit)
    (wf : WfHeap nodes h) :
    HeapStepRoom h := by
  obtain ⟨ids, _, dims, rows, _⟩ := wf.sized.2.2.2
  exact requestHeapStepAt used
    (chunk_fits (by decide) ids (fun c hc => (ranges c hc).1))
    (chunk_fits (by decide) rows (fun c hc => (ranges c hc).2.1))
    (chunk_fits (by decide) dims (fun c hc => (ranges c hc).2.2))

theorem HeapRanges.stepRoom {P : Program} {A : Annotations} {N cells base : Nat}
    {nodes : List ir.program.Node} {h : eval.heap.Heap} (ranges : HeapRanges h)
    (admit : P.queryRoom A N cells base ≤ AddressWidth.w32.roomLimit)
    (used : h.cells.val.length ≤ base + Hq P A N cells) (wf : WfHeap nodes h) :
    HeapStepRoom h :=
  ranges.stepRoomAt ((Nat.mul_le_mul_right _ used).trans (requestHeapCharge admit)) wf

def DraftRanges : eval.heap.Draft → Prop
  | .List v => v.val.length * idBytes ≤ AddressWidth.w32.roomLimit
  | .Keyed r v => r.val.length * rowBytes ≤ AddressWidth.w32.roomLimit ∧
      v.val.length * idBytes ≤ AddressWidth.w32.roomLimit
  | .Amount _ (.Dimension d) => d.val.length * dimBytes ≤ AddressWidth.w32.roomLimit
  | .Radical _ d | .Pair _ d => d.val.length * dimBytes ≤ AddressWidth.w32.roomLimit
  | .Source _ r => ∀ n ∈ reqDraftIdLens r, n * idBytes ≤ AddressWidth.w32.roomLimit
  | .Violation v => v.val.length * idBytes ≤ AddressWidth.w32.roomLimit
  | _ => True

private theorem req_lengths {h : eval.heap.Heap} {r q} (hq : ReqDraftOf h r q) :
    reqIdLens r = reqDraftIdLens q := by
  cases r <;> cases q <;> simp only [ReqDraftOf] at hq <;>
    simp only [reqIdLens, reqDraftIdLens]
  case InsideDomain.InsideDomain => rw [hq.2.2, spanOf_length hq.2.1]
  case PrecisionEnough.PrecisionEnough => rw [hq.2.2, spanOf_length hq.2.1]
  case Stated.Stated => rw [hq.2.2, spanOf_length hq.2.1]
  case Match.Match => rw [hq.2, spanOf_length hq.1]
  case KeysDistinct.KeysDistinct => rw [hq.2, spanOf_length hq.1]

theorem DraftRanges.cell {h : eval.heap.Heap} {c d}
    (room : DraftRanges d) (view : eval.heap.view h c = ok d) : CellRanges c := by
  have hc := (view_eq_ok_iff ..).mp view
  cases c <;> cases d <;> simp only [CellDraft] at hc <;>
    simp only [CellRanges, idLens, rowLens, dimLens, List.mem_singleton, List.not_mem_nil,
      false_imp_iff, implies_true, and_true, true_and, forall_eq]
  case List.List => rw [← spanOf_length hc.1, ← hc.2]; exact room
  case Violation.Violation => rw [← spanOf_length hc.1, ← hc.2]; exact room
  case Keyed.Keyed =>
    rw [← spanOf_length hc.1, ← hc.2.1, ← spanOf_length hc.2.2.1, ← hc.2.2.2]
    exact ⟨room.2, room.1⟩
  case Source.Source => rw [req_lengths hc.2]; exact room
  case Radical.Radical => rw [← spanOf_length hc.2.1, ← hc.2.2]; exact room
  case Pair.Pair => rw [← spanOf_length hc.2.1, ← hc.2.2]; exact room
  case Amount.Amount x m y md =>
    have hm := hc.2
    cases m <;> cases md <;> simp only [MeasDraftOf] at hm
    · simp [measDimLens]
    · simpa only [measDimLens, List.mem_singleton, forall_eq, DraftRanges, hm.2, spanOf_length hm.1]
        using room

theorem NewRanges.intern {h h' : eval.heap.Heap} {d i}
    (before : Replay.LightInv h) (call : h.intern d = ok (i, h'))
    (capacity : h'.cells.val.length < Usize.max) (room : DraftRanges d) :
    NewRanges h h' := by
  rcases (Replay.intern_ok_light before call capacity).2.2.2.2.2.1 with same | ⟨c,add,-,view,-⟩
  · change h' = h at same
    subst h'
    exact .refl h
  change h'.cells.val = h.cells.val ++ [c] at add
  intro j x lo get
  rw [add, List.getElem?_append_right lo] at get
  have eq := List.mem_of_getElem? get
  cases List.mem_singleton.mp eq
  exact room.cell view

end Lemma.Link.QuerySearch
