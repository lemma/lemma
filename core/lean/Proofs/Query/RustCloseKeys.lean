module
public import Proofs.Query.RustCanonPath

/-! Route B, layer 6 (rd-run-20): **the keys a function of `close` interns** (`NewKeysIn`): every
new cell of the heap is the cell of a key of a set `X`. `NewPrefixes` is the case of the prefixes of
one key. A well formed heap grown this way is grown by distinct new keys of `X`, one a cell
(`newKeysIn_count`), so the ledger counts them as objects of the universe when `X` is covered. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Link.QueryCanon

open Classical
open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec

/-- **Every new cell of `h'` is the cell of a key of `X`.** -/
def NewKeysIn (h h' : eval.heap.Heap) (X : Key → Prop) : Prop :=
  ∀ (q : Nat) (c : eval.heap.Cell), h.cells.val.length ≤ q → h'.cells.val[q]? = some c →
    ∃ k', X k' ∧ PathRep h' q k'

theorem newKeysIn_refl (h : eval.heap.Heap) (X : Key → Prop) : NewKeysIn h h X := by
  intro q c hq hc
  have := (List.getElem?_eq_some_iff.mp hc).1
  omega

theorem newKeysIn_of_prefixes {h h' : eval.heap.Heap} {k : Key} (hn : NewPrefixes h h' k) :
    NewKeysIn h h' (· <+: k) := hn

theorem newKeysIn_mono {h h' : eval.heap.Heap} {X Y : Key → Prop} (hXY : ∀ k, X k → Y k)
    (hn : NewKeysIn h h' X) : NewKeysIn h h' Y := by
  intro q c hq hc
  obtain ⟨k', hk', hp⟩ := hn q c hq hc
  exact ⟨k', hXY k' hk', hp⟩

theorem newKeysIn_trans {h0 h1 h2 : eval.heap.Heap} {X : Key → Prop} (he : HeapExtends h1 h2)
    (h01 : NewKeysIn h0 h1 X) (h12 : NewKeysIn h1 h2 X) : NewKeysIn h0 h2 X := by
  intro q c hq hc
  by_cases hq1 : q < h1.cells.val.length
  · obtain ⟨k', hk', hp⟩ := h01 q _ hq (List.getElem?_eq_getElem hq1)
    exact ⟨k', hk', pathRep_mono he hp⟩
  · exact h12 q c (by omega) hc

/-- **The new cells of keys of `X` are new keys of `X`**, one a cell (`newPrefixes_count` for a set
of keys). -/
theorem newKeysIn_count {nodes : List ir.program.Node} {h h' : eval.heap.Heap} {X : Key → Prop}
    (hw' : WfHeap nodes h') (he : HeapExtends h h') (hn : NewKeysIn h h' X) :
    ∃ ks : List Key, ks.Nodup ∧
      (∀ k' ∈ ks, X k' ∧ (∀ i, ¬ PathRep h i k') ∧ ∃ q, PathRep h' q k') ∧
      h'.cells.val.length = h.cells.val.length + ks.length := by
  have hl := he.1.length_le
  have hex : ∀ q ∈ List.range' h.cells.val.length (h'.cells.val.length - h.cells.val.length),
      ∃ k', X k' ∧ PathRep h' q k' := by
    intro q hq
    rw [List.mem_range'_1] at hq
    exact hn q _ hq.1 (List.getElem?_eq_getElem (by omega))
  let f : Nat → Key := fun q => if hq : ∃ k', X k' ∧ PathRep h' q k' then hq.choose else []
  have hf : ∀ q ∈ List.range' h.cells.val.length (h'.cells.val.length - h.cells.val.length),
      X (f q) ∧ PathRep h' q (f q) := by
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
