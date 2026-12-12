module
public import Proofs.Steps.KeyedIndex

/-! The sizes of the index that `keyed_index` makes of `n` rows (`KeyedIndexSized`): every vector of
it has at most one item per row, and the indexes of its two tables at most 16 slots or four times
their entries (`KdIdx.sized`, from the invariants of `kd_keyed_index_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs

namespace Lemma.Bytes

open Lemma.Link Lemma.Ir

/-- The index of `keyed_index` of `n` rows is sized by the rows: its groups partition the kept
rows below `n` (`KdIdxInv.perm`), each group non-empty, the chains have a link per group, the
first groups of the keys at most one entry per group (`KdChainOk.room`), and the places of the
ranges at most one per row (`KdPlacesOk`). -/
theorem _root_.Lemma.Proofs.KdIdx.sized {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {n : Nat} {rl : List (Instance × List Value)} {L : eval.keyed.KeyedIndex}
    (h : KdIdx nodes heap n rl L) : KeyedIndexSized L n := by
  obtain ⟨ks, H, -, HP⟩ := h
  have hK := kd_keptUpto_length rl n
  have hGl : (kdGs L.groups.val).length = L.groups.val.length := by simp [kdGs]
  have hgle := kd_groups_le H.ne H.perm
  have hnl : L.next.val.length = L.groups.val.length := by
    have := H.chain.len_next
    simp only [List.length_map] at this
    rw [this, hGl]
  have hfr := H.chain.room
  have hpl : L.places.val.length ≤ n := by
    have := HP.len
    simpa using this
  refine ⟨by omega, fun g hg => ?_, by omega, hpl, by omega, H.chain.slots, HP.room, HP.slots⟩
  have hm : g.val.map (·.val) ∈ kdGs L.groups.val := List.mem_map_of_mem hg
  have hsub := (List.sublist_flatten_of_mem hm).length_le
  rw [H.perm.length_eq, List.length_map] at hsub
  omega

/-- An index sized by at most `2 ^ 30` rows fits in bytes. -/
theorem _root_.Lemma.Link.KeyedIndexSized.fits {L : eval.keyed.KeyedIndex} {n : Nat}
    (h : KeyedIndexSized L n) (hn : n ≤ 2 ^ 30) : KeyedIndexFits L := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hv : ∀ {m b : Nat}, m ≤ 2 ^ 32 → b ≤ 32 → VecFits m b := by
    intro m b hm hb
    unfold VecFits isizeMax
    have : (2 * m + 4) * b ≤ (2 * 2 ^ 32 + 4) * 32 := Nat.mul_le_mul (by omega) hb
    omega
  refine ⟨hv (by omega) (by unfold chunkBytes; omega), fun w hw => hv (by have := h2 w hw; omega)
      (by unfold idBytes; omega), hv (by omega) (by unfold optUsizeBytes; omega),
    hv (by omega) (by unfold pairBytes; omega), hv (by omega) (by unfold keyEntryBytes; omega),
    hv (by omega) (by unfold slotBytes; omega), hv (by omega) (by unfold keyEntryBytes; omega),
    hv (by omega) (by unfold slotBytes; omega)⟩

end Lemma.Bytes
