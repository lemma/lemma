module
public import Proofs.Query.RoomLedger

/-! The ledger of hash-consed keys (route B, layer 1): the cells that `path_of`, `zero_to_one` and
`swap_path` add (`NewPrefixes`) are one per key, each a prefix of the key made that no cell of the
heap had. So a key made twice adds its cells once, and the cells added are counted by distinct new
objects of the ledger (`LedgerInv.obj`, `objNodup`), whatever the number of calls. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Link.QueryCanon

open Classical
open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec

/-- **The new cells of keys are new keys**: in a well formed extension `h'` of `h` whose new cells
are cells of prefixes of `k`, the new cells are as many as a list of distinct prefixes of `k`, none
of which has a cell in `h` and each of which has a cell in `h'`. -/
theorem newPrefixes_count {nodes : List ir.program.Node} {h h' : eval.heap.Heap} {k : Key}
    (hw' : WfHeap nodes h') (he : HeapExtends h h') (hn : NewPrefixes h h' k) :
    ∃ ks : List Key, ks.Nodup ∧
      (∀ k' ∈ ks, k' <+: k ∧ (∀ i, ¬ PathRep h i k') ∧ ∃ q, PathRep h' q k') ∧
      h'.cells.val.length = h.cells.val.length + ks.length := by
  have hl := he.1.length_le
  have hex : ∀ q ∈ List.range' h.cells.val.length (h'.cells.val.length - h.cells.val.length),
      ∃ k', k' <+: k ∧ PathRep h' q k' := by
    intro q hq
    rw [List.mem_range'_1] at hq
    exact hn q _ hq.1 (List.getElem?_eq_getElem (by omega))
  let f : Nat → Key := fun q => if hq : ∃ k', k' <+: k ∧ PathRep h' q k' then hq.choose else []
  have hf : ∀ q ∈ List.range' h.cells.val.length (h'.cells.val.length - h.cells.val.length),
      f q <+: k ∧ PathRep h' q (f q) := by
    intro q hq
    have e := hex q hq
    simp only [f, e, ↓reduceDIte]
    exact e.choose_spec
  refine ⟨(List.range' h.cells.val.length (h'.cells.val.length - h.cells.val.length)).map f,
    ?_, ?_, by simp; omega⟩
  · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range'
    have a := (hf x hx).2
    have b := (hf y hy).2
    rw [hxy] at a
    exact hw'.2.2.1 x y _ a b
  · intro k' hk'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk'
    refine ⟨(hf q hq).1, fun i hi => ?_, q, (hf q hq).2⟩
    have hi' := heapExtends_path he hi
    have e := hw'.2.2.1 i q _ hi' (hf q hq).2
    have hil : i < h.cells.val.length := hi.lt
    rw [List.mem_range'_1] at hq
    omega

end Lemma.Link.QueryCanon
