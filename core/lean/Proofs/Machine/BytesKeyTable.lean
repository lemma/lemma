module
public import Proofs.Machine.BytesKeyIndex

/-! The inherited lookup registry is not a fresh KeyTable. Its old slot
bound comes from HeapSized. The actual insert pays for a displaced index. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.keyed Lemma.eval.heap Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

def Registration (h : Heap) (rows : Slice Row) (vs : Slice Usize) (table : Usize) (hv : Heap) :=
  ∃ index slot, KeyIndexPath h rows vs index ∧ h.lookups.push index = ok hv.lookups ∧
    GraphRoom h.lookups.val.length keyedIndexBytes ∧ GraphRoom hv.lookups.val.length keyedIndexBytes ∧
    hv.lookups.len - 1#usize = ok slot ∧ slot.val = h.lookups.val.length ∧
    h.lookup_of.insert (table,0#usize,0#usize) slot = ok (true,hv.lookup_of) ∧
    GraphIndex h.lookup_of ∧ GraphIndex hv.lookup_of ∧
    Bytes.SlotsAdd h.lookup_of.entries.val.length h.lookup_of.slots.val.length
      hv.lookup_of.slots.val.length ∧
    (h.lookup_of.slots.val.length ≠ hv.lookup_of.slots.val.length →
      VecFits h.lookup_of.slots.val.length slotBytes ∧ VecFits hv.lookup_of.slots.val.length slotBytes)

def TablePath (h : Heap) (rows : Slice Row) (vs : Slice Usize) (table : Usize) (hv : Heap) :=
  intern_table h rows vs = ok (table,hv) ∧ ∃ mid, DraftCall h (.Keyed rows vs) table mid ∧
    ((h.find (.Keyed rows vs) = ok (some table) ∧ table ≠ h.cells.len ∧ hv = h) ∨
     (h.find (.Keyed rows vs) = ok none ∧ table = h.cells.len ∧
       mid.lookups = h.lookups ∧ mid.lookup_of = h.lookup_of ∧ Registration mid rows vs table hv))

theorem registryRoom {nodes h} (wf : WfHeap nodes h) (cap : h.cells.val.length ≤ 2^55) :
    GraphIndex h.lookup_of := by
  have room := indexRoom_of_count (t := h.lookup_of)
    (wf.lookups.2.1.2.1.trans (cap.trans (by decide)))
  exact ⟨room,graphRoom room.1 (by decide),
    graphRoom (VecFits.mono room.2 wf.sized.2.1 le_rfl) (by decide)⟩

theorem tablePath {nodes h rows vs rl table hv} (word : Usize.max = 2^64-1)
    (rep : RowsRep nodes h ((vs : Slice Usize).val.map (·.val)) (rows : Slice Row).val rl)
    (limit : vs.val.length ≤ 2^51) (len : rows.val.length ≤ 2^30)
    (last : ∀ r ∈ rl, KeyRangeLast r.2) (initial : WfHeap nodes h)
    (wf : WfHeap nodes hv) (bytes : HeapBytes hv) (cap : hv.cells.val.length ≤ 2^55)
    (call : intern_table h rows vs = ok (table,hv)) : TablePath h rows vs table hv := by
  refine ⟨call,?_⟩
  unfold intern_table at call
  obtain ⟨⟨id,m⟩,put,call⟩ := (bind_eq_ok ..).mp call
  simp only [Std.uncurry_apply_pair] at call
  split at call
  case isFalse =>
    rename_i old
    cases Result.ok_injective call
    have paid := draftCall put (storePrefix (heapExtends_refl _) bytes)
    rcases paid.2.1 with hit | ⟨-,grow,-⟩
    · exact ⟨hv,paid,.inl ⟨hit.1,old,hit.2⟩⟩
    have light := Replay.intern_ok_light (Replay.lightInv_of_wf initial) put (Replay.wf_room wf)
    rcases light.2.2.2.2.2.1 with same | ⟨c,-,pos,-⟩
    · change hv = h at same
      rw [same] at grow
      omega
    exact False.elim (old (by scalar_tac))
  rename_i made
  obtain ⟨index,build,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨v,push,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨j,sub,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨b,t⟩,ins,call⟩ := (bind_eq_ok ..).mp call
  cases b <;> simp [uncurry,massert] at call
  obtain ⟨rfl,rfl⟩ := call
  have endRoom := Replay.wf_room wf
  have light := Replay.intern_ok_light (Replay.lightInv_of_wf initial) put endRoom
  obtain ⟨ext,-,-,-,⟨cell,pos,-⟩,-,same,lookup⟩ := light
  have paid := draftCall put (storePrefix (heapExtends_lookups m v t) bytes)
  have miss : h.find (.Keyed rows vs) = ok none := by
    rcases paid.2.1 with ⟨-,rfl⟩ | ⟨miss,-⟩
    · simp [made] at pos
    exact miss
  have preCap := ext.cells.length_le.trans cap
  have before := registryRoom initial preCap
  have after := registryRoom wf cap
  obtain ⟨-,-,-,-,-,-,-,-,outer,-,-,-,-,-,-,-,-,-,each⟩ := bytes
  have fit : KeyedIndexFits index := each index (by dsimp only; simp [Replay.vec_push_ok_val push])
  have n : v.val.length = m.lookups.val.length + 1 := by simp [Replay.vec_push_ok_val push]
  have atSlot : j.val = m.lookups.val.length := by simpa [n] using (usize_sub_eq_ok.mp sub).2
  have valid : WfKeyTable m.lookup_of := by rw [lookup]; exact initial.lookups.1
  have room : m.lookup_of.entries.val.length + 1 ≤ Usize.max := by
    rw [lookup]
    have := initial.lookups.2.1.2.1
    omega
  have change := (spec_at (Bytes.insert_slots_spec m.lookup_of _ j valid (fun _ => room)) ins).2.2 rfl
  exact ⟨m,paid,.inr ⟨miss,made,same,lookup,index,j,
    keyIndexPath word (rowsRep_mono (nodesMono_refl _) ext rep) limit len last fit build,push,
    graphRoomWide (VecFits.mono outer (by dsimp only; omega) le_rfl) (by decide),
    graphRoomWide outer (by decide),sub,atSlot,ins,by rw [lookup]; exact before,after,
    change,after.room.insert valid (fun _ => room) ins⟩⟩

end Lemma.Machine.GlobalBytes
