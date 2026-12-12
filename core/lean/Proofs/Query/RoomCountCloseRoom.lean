module
public import Proofs.Query.RustCloseLoopL
public import Proofs.Query.RoomCountCloseTerms

/-! Layer 9 of the room (route B), lc-run-21: **the counts of the closure** (`machine.rs`, `close`)
from the machine's representation (`MachRep`), for the planner's terms of `RoomCountCloseTerms`.

- `nodes_le_entries_classes`: the nodes of a closure that the machine stands for are node 0, at most
  one node per entry and at most one per root of a class node (`node_eq`); `nodes_le_room`: at
  most `1 + 2 Dc` with the entries among `Dc` places and the roots of the class nodes among `Sw`
  keys (`sw_le_dc`);
- `nodes_entries_le`, `classes_entries_le`, `edge_index_entries_le`: the indexes of the machine
  have at most as many entries as the nodes, the nodes and the edges;
- `groomL_all_false`, `vroomL_false_open`: the clause of `VRoomL` (and `hroomG` of
  `visit_global_specL`) that asks `GRoomL` of every `GlobalsRep` cannot hold: a `Globals` of
  `Usize.max` edges stands for a list of `Usize.max` keys. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.RoomCount

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Room Lemma.Ir.Closure Lemma.Link.QueryTable
  Lemma.Link.QueryWorld Lemma.Link.QueryClose

/-! ## The nodes of a closure the machine stands for -/

section Nodes

variable {nodes : List ir.program.Node} {vals : List eval.request.ReqVal} {heap : eval.heap.Heap}
  {ps : List Place} {M : eval.query.machine.Machine} {a : AClosed}

/-- **The nodes of a closure**: node 0, the nodes with an entry (one per entry, by the index of the
entries) and the other nodes (one per root, by the index of the classes): when the entries are
places of `sE` and the roots of the other nodes are keys of `sC`, the nodes are at most
`1 + |sE| + |sC|`. -/
theorem nodes_le_entries_classes (h : MachRep vals heap ps M a) (hw : WfHeap nodes heap)
    (hnd : ps.Nodup) (hEB : EntryBase a) (sE : Finset Place) (sC : Finset Key)
    (hE : ∀ n π, n < a.nodes → a.entry n = some π → π ∈ sE)
    (hC : ∀ n, n ≠ 0 → n < a.nodes → a.entry n = none → a.base n ∈ sC) :
    a.nodes ≤ 1 + sE.card + sC.card := by
  set Ent := (Finset.range a.nodes).filter fun n => a.entry n ≠ none
  set Cls := (Finset.range a.nodes).filter fun n => n ≠ 0 ∧ a.entry n = none
  have hcover : Finset.range a.nodes ⊆ ({0} : Finset Nat) ∪ Ent ∪ Cls := by
    intro n hn
    simp only [Finset.mem_union, Finset.mem_singleton, Ent, Cls, Finset.mem_filter]
    by_cases h0 : n = 0
    · exact Or.inl (Or.inl h0)
    · by_cases he : a.entry n = none
      · exact Or.inr ⟨hn, h0, he⟩
      · exact Or.inl (Or.inr ⟨hn, he⟩)
  have hEnt : Ent.card ≤ sE.card := by
    rw [← Finset.card_image_of_injective sE (Option.some_injective Place)]
    refine Finset.card_le_card_of_injOn (fun n => a.entry n) ?_ ?_
    · intro n hn
      obtain ⟨hn, hne⟩ := Finset.mem_filter.mp hn
      obtain ⟨π, hπ⟩ := Option.ne_none_iff_exists'.mp hne
      simp only [hπ]
      exact Finset.mem_image_of_mem some (hE n π (Finset.mem_range.mp hn) hπ)
    · intro n hn n' hn' heq
      obtain ⟨hn, hne⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn', hne'⟩ := Finset.mem_filter.mp hn'
      obtain ⟨π, hπ⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨π', hπ'⟩ := Option.ne_none_iff_exists'.mp hne'
      simp only [hπ, hπ', Option.some.injEq] at heq
      subst heq
      have hn0 := Finset.mem_range.mp hn
      have hn0' := Finset.mem_range.mp hn'
      obtain ⟨hi, hnz, hb⟩ := hEB n π hn0 hπ
      obtain ⟨hi', hnz', hb'⟩ := hEB n' π hn0' hπ'
      have hlen := innermost_unique hi hi'
      have hbase : a.base n = a.base n' := by rw [hb, hb', hlen]
      have hz : (n = 0) ↔ (n' = 0) := by
        constructor
        · intro h0
          subst h0
          obtain ⟨x, hx, hxe, -⟩ := h.ctx0
          have hc := (h.out.ctx 0 x hx).2.2
          rw [hxe] at hc
          rw [hπ] at hc
          exact hc.elim
        · intro h0
          subst h0
          obtain ⟨x, hx, hxe, -⟩ := h.ctx0
          have hc := (h.out.ctx 0 x hx).2.2
          rw [hxe] at hc
          rw [hπ'] at hc
          exact hc.elim
      exact node_eq h hw hnd hn0 hn0' hbase (by rw [hπ, hπ']) hz
  have hCls : Cls.card ≤ sC.card := by
    refine Finset.card_le_card_of_injOn (fun n => a.base n) ?_ ?_
    · intro n hn
      obtain ⟨hn, h0, he⟩ := Finset.mem_filter.mp hn
      exact hC n h0 (Finset.mem_range.mp hn) he
    · intro n hn n' hn' heq
      obtain ⟨hn, h0, he⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn', h0', he'⟩ := Finset.mem_filter.mp hn'
      exact node_eq h hw hnd (Finset.mem_range.mp hn) (Finset.mem_range.mp hn') heq
        (by rw [he, he']) (by simp [h0, h0'])
  have hc := Finset.card_le_card hcover
  rw [Finset.card_range] at hc
  have hu := (Finset.card_union_le ({0} ∪ Ent) Cls).trans
    (Nat.add_le_add_right (Finset.card_union_le {0} Ent) _)
  simp only [Finset.card_singleton] at hu
  omega

/-- **The nodes of a closure in the planner's terms**: with the entries among `Dc` places and the
roots of the other nodes among `Sw` keys, at most `1 + 2 Dc`. -/
theorem nodes_le_room (h : MachRep vals heap ps M a) (hw : WfHeap nodes heap)
    (hnd : ps.Nodup) (hEB : EntryBase a) {P : Program} {A : Annotations} {N : Nat}
    (sE : Finset Place) (sC : Finset Key) (hsE : sE.card ≤ Dc P A N) (hsC : sC.card ≤ Sw P A N)
    (hE : ∀ n π, n < a.nodes → a.entry n = some π → π ∈ sE)
    (hC : ∀ n, n ≠ 0 → n < a.nodes → a.entry n = none → a.base n ∈ sC) :
    a.nodes ≤ 1 + 2 * Dc P A N :=
  (nodes_le_entries_classes h hw hnd hEB sE sC hE hC).trans (nodes_term_le P A N hsE hsC)

/-! ## The indexes of the machine -/

/-- **A well formed table with the keys of its entries in `S` has at most `|S|` entries.** -/
theorem entries_le_of_keys {t : eval.table.KeyTable} (hwf : WfKeyTable t) (S : Finset (Nat × Nat × Nat))
    (hS : ∀ e ∈ t.entries.val, (e.key.1.val, e.key.2.1.val, e.key.2.2.val) ∈ S) :
    t.entries.val.length ≤ S.card := by
  have hnd := hwf.1
  have hlen : (t.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)).length =
      t.entries.val.length := List.length_map _
  rw [← hlen, ← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact hS e he

/-- The key of an entry of a table has a value there. -/
theorem keyGet_some_of_entry' {t : eval.table.KeyTable} {e : eval.table.KeyEntry}
    (he : e ∈ t.entries.val) : ∃ n, keyGet t e.key.1.val e.key.2.1.val e.key.2.2.val = some n := by
  have hne : keyGet t e.key.1.val e.key.2.1.val e.key.2.2.val ≠ none := by
    unfold keyGet
    intro hn
    rw [Option.map_eq_none_iff, List.find?_eq_none] at hn
    exact hn e he (by simp)
  exact Option.ne_none_iff_exists'.mp hne

/-- **The index of the entries has at most one entry per node.** -/
theorem nodes_entries_le (h : MachRep vals heap ps M a) : M.nodes.entries.val.length ≤ a.nodes := by
  have hk := entries_le_of_keys h.nodesWf
    ((Finset.range M.out.contexts.val.length).image fun n =>
      (((M.out.contexts.val[n]?).bind (·.entry)).map (·.val) |>.getD 0, 0, 0)) ?_
  · exact hk.trans (Finset.card_image_le.trans (by rw [Finset.card_range, h.out.nodes]))
  · intro e he
    obtain ⟨n, hn⟩ := keyGet_some_of_entry' he
    obtain ⟨hb, hd, x, hx, hxe⟩ := h.nodesGet _ _ _ n hn
    refine Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp hx).1, ?_⟩
    simp [hx, hxe, hb, hd]

/-- **The index of the classes has at most one entry per node.** -/
theorem classes_entries_le (h : MachRep vals heap ps M a) :
    M.classes.entries.val.length ≤ a.nodes := by
  have hk := entries_le_of_keys h.classesWf
    ((Finset.range M.out.contexts.val.length).image fun n =>
      (((M.out.contexts.val[n]?).map (·.base.val)).getD 0, 0, 0)) ?_
  · exact hk.trans (Finset.card_image_le.trans (by rw [Finset.card_range, h.out.nodes]))
  · intro e he
    obtain ⟨n, hn⟩ := keyGet_some_of_entry' he
    obtain ⟨hb, hd, -, x, hx, -, hxb⟩ := h.classesGet _ _ _ n hn
    refine Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp hx).1, ?_⟩
    simp [hx, hxb, hb, hd]

/-- **The index of the edges has at most one entry per edge.** -/
theorem edge_index_entries_le (h : MachRep vals heap ps M a) :
    M.edge_index.entries.val.length ≤ M.out.edges.val.length := by
  have hk := entries_le_of_keys h.edgesWf
    (M.out.edges.val.map fun x => (x.from.val, x.path.val, x.to.val)).toFinset ?_
  · exact hk.trans ((List.toFinset_card_le _).trans (by simp))
  · intro e he
    obtain ⟨n, hn⟩ := keyGet_some_of_entry' he
    obtain ⟨x, hx, h1, h2, h3⟩ := (h.edgesGet _ _ _).mp (by rw [hn]; simp)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, by rw [h1, h2, h3]⟩)

end Nodes

/-! ## `GRoomL` of every `GlobalsRep` cannot hold -/

section Unsat

/-- **No machine has `GRoomL` for every `Globals` that stands for keys**: when one `Globals` stands
for keys in a heap whose cell `0` is the end of a path, the `Globals` with the same places and
`Usize.max` edges `(0, 0, 0)` stands for `Usize.max` empty keys in that heap, and no edges of a
machine plus `Usize.max` are below `Usize.max`. So the clause of `VRoomL` and the premise `hroomG`
of `visit_global_specL` hold of no state with a `GlobalsRep` over such a heap. -/
theorem groomL_all_false (M : eval.query.machine.Machine) (a : AClosed) {heap : eval.heap.Heap}
    {gl0 : eval.query.world.Globals} {P0 : List Nat} {Es0 : List (Key × Key × Key)}
    (h0 : GlobalsRep heap gl0 P0 Es0) (hpe : heap.cells.val[0]? = some .PathEnd) :
    ¬ ∀ heap'' gl P Es, GlobalsRep heap'' gl P Es → GRoomL M a gl Es := by
  intro hall
  let gl : eval.query.world.Globals :=
    { places := gl0.places
      edges := alloc.vec.Vec.from (List.replicate Usize.max (0#usize, 0#usize, 0#usize))
        (by simp) }
  have hrep : GlobalsRep heap gl P0 (List.replicate Usize.max (([] : Key), ([] : Key), ([] : Key))) := by
    refine ⟨h0.1, ?_⟩
    simp only [gl, alloc.vec.Vec.from_val]
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_replicate]
    exact ⟨.nil hpe, .nil hpe, .nil hpe⟩
  have := (hall heap gl P0 _ hrep).2.2.2.1
  simp at this

/-- **`VRoomL` as lc-run-21 found it fails at every place with an open `given`** over a heap with a
`GlobalsRep` and the end of a path at cell `0`: its last clause asked `GRoomL` of every
`GlobalsRep`, with the machine and the closure of the state itself (`groomL_all_false`). The
statement is that definition, unfolded; rd-run-25 restated `VRoomL` to the `Globals` of
`GlobLedger`. -/
theorem vroomL_false_open {w : World} {M : eval.query.machine.Machine} {a : AClosed} {π : Place}
    (hog : OpenGiven w π) {heap : eval.heap.Heap} {gl0 : eval.query.world.Globals} {P0 : List Nat}
    {Es0 : List (Key × Key × Key)} (h0 : GlobalsRep heap gl0 P0 Es0)
    (hpe : heap.cells.val[0]? = some .PathEnd) :
    ¬ ∃ nR : Nat, (∀ ar : ARec, ARec.Rep w π ar → ar.reads.length ≤ nR) ∧
      M.out.givens.val.length < Usize.max ∧ a.nodes + nR + 1 < Usize.max ∧
      M.nodes.entries.val.length + nR + 2 ≤ Usize.max ∧
      M.edge_index.entries.val.length + nR + 2 ≤ Usize.max ∧
      M.out.edges.val.length + nR < Usize.max ∧ M.work.val.length + nR < Usize.max ∧
      (OpenGiven w π → ∀ (M' : eval.query.machine.Machine) (a' : AClosed),
        a'.nodes ≤ a.nodes + nR → M'.classes = M.classes →
        M'.edge_index.entries.val.length ≤ M.edge_index.entries.val.length + nR →
        M'.out.edges.val.length ≤ M.out.edges.val.length + nR →
        M'.work.val.length ≤ M.work.val.length + nR →
        ∀ heap'' gl P Es, GlobalsRep heap'' gl P Es → GRoomL M' a' gl Es) := by
  rintro ⟨nR, -, -, -, -, -, -, -, hgl⟩
  exact groomL_all_false M a h0 hpe
    (hgl hog M a (Nat.le_add_right _ _) rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      (Nat.le_add_right _ _))

end Unsat

end Lemma.Link.RoomCount
