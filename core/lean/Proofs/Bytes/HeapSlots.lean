module
public import Proofs.Heap.InternLight
public import Proofs.Bytes.Grow
public import Proofs.Bytes.PlaceChunks

/-! The slots of the index of the heap (`eval/heap.rs`): `Heap::grow` makes `grownSlots` of them
(`heap_grow_slots_spec`), and `Heap::intern` keeps the heap or adds a cell as `SlotsAdd` says
(`intern_slots_spec`: `intern_light_spec` with the slots, and with the step of the arrays for the
new cell, `ArraysStep`). A heap built by interns keeps `Doubled` of its cells and slots
(`HeapDoubled.intern`), and any heap keeps the upper bound (`intern_slots_le`) and with it
`HeapSized` (`HeapSized.intern`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Bytes

open Lemma.Ir Lemma.Link Lemma.Link.HeapSpec

/-- The index of the heap: `Doubled` of its cells and slots. -/
def HeapDoubled (heap : eval.heap.Heap) : Prop :=
  Doubled heap.cells.val.length heap.index.slots.val.length

/-- `Heap::grow` gives the heap with an index of `grownSlots` slots that agrees with the cells
(`grow_spec` with the number of slots). -/
theorem heap_grow_slots_spec (heap : eval.heap.Heap) (hx : IndexAgrees heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    eval.heap.Heap.grow heap ⦃ h' => ∃ s : alloc.vec.Vec Usize,
      h' = { heap with index := { slots := s } } ∧ heap.cells.val.length + 1 < s.val.length ∧
      IndexAgrees h' ∧ s.val.length = grownSlots heap.index.slots.val.length ⦄ := by
  have hn := hx.1
  unfold eval.heap.Heap.grow
  obtain ⟨half, hhalf, hhv⟩ := UScalar.div_spec core.num.Usize.MAX (y := 2#usize) (by simp)
  rw [hhalf, bind_ok]
  obtain ⟨size, hsize, hsv⟩ : ∃ size : Usize,
      (if alloc.vec.Vec.len heap.index.slots ≤ half then alloc.vec.Vec.len heap.index.slots * 2#usize
        else ok core.num.Usize.MAX) = ok size ∧
        size.val = grownSlots heap.index.slots.val.length := by
    have hlen : (alloc.vec.Vec.len heap.index.slots).val = heap.index.slots.val.length :=
      alloc.vec.Vec.len_val _
    have hhv' : half.val = Usize.max / 2 := by rw [hhv]; simp [core.num.Usize.MAX]
    split
    · rename_i hle
      have hle' : heap.index.slots.val.length ≤ Usize.max / 2 := by
        have : (alloc.vec.Vec.len heap.index.slots).val ≤ half.val := hle
        omega
      obtain ⟨z, hz, hv⟩ := spec_imp_exists (UScalar.mul_spec
        (x := alloc.vec.Vec.len heap.index.slots) (y := 2#usize) (by scalar_tac))
      refine ⟨z, hz, ?_⟩
      rw [grownSlots_of_le hle']
      simp at hv
      omega
    · rename_i hle
      have hle' : ¬ heap.index.slots.val.length ≤ Usize.max / 2 := by
        intro h
        apply hle
        show (alloc.vec.Vec.len heap.index.slots).val ≤ half.val
        omega
      refine ⟨_, rfl, ?_⟩
      unfold grownSlots
      simp [hle', core.num.Usize.MAX]
  rw [hsize, bind_ok]
  have hgr : heap.cells.val.length + 1 < size.val := by
    rw [hsv]
    unfold grownSlots
    split <;> omega
  obtain ⟨sl, hsl, hslv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize size (by rfl))
  rw [hsl, bind_ok]
  have hs0 : SlotsFor heap sl.val (0#usize : Usize).val := by
    refine ⟨?_, ?_, fun j hj => absurd hj (by simp)⟩
    · intro k x hk
      rw [hslv] at hk
      simp only [List.getElem?_replicate] at hk
      split at hk <;> simp at hk
      subst hk; simp
    · intro k k' x hk _ hx0
      rw [hslv] at hk
      simp only [List.getElem?_replicate] at hk
      split at hk <;> simp at hk
      subst hk; simp at hx0
  obtain ⟨s, hs, hsl', hsf⟩ := spec_imp_exists (grow_loop_spec heap (fun j c hc => hx.view hc) sl
    0#usize (by simp) (by rw [hslv]; simp; omega) hs0)
  rw [hs, bind_ok, spec_ok]
  have hsl2 : s.val.length = size.val := by rw [hsl', hslv]; simp
  refine ⟨s, rfl, by rw [hsl2]; exact hgr, ⟨by dsimp only; omega, hsf.1, hsf.2.1, ?_⟩,
    by rw [hsl2, hsv]⟩
  intro i c hc
  dsimp only
  rw [hash_cell_index]
  exact hsf.2.2 i (lt_of_cell hc) c hc

/-- `Heap::intern` as `intern_light_spec` says, and the heap is kept or gains a cell whose add to the
slots is as `SlotsAdd` says. -/
theorem intern_slots_spec (heap : eval.heap.Heap) (d : eval.heap.Draft) (hx : IndexAgrees heap)
    (hf : ChunksFew heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hfit : DraftFits d) :
    eval.heap.Heap.intern heap d ⦃ r => InternLight heap d r ∧ (r.2 = heap ∨
      SlotsAdd heap.cells.val.length heap.index.slots.val.length r.2.index.slots.val.length) ∧
      (r.2 = heap ∨ ∃ c, r.2.cells.val = heap.cells.val ++ [c] ∧ ArraysStep heap r.2 c) ⦄ := by
  unfold eval.heap.Heap.intern
  refine spec_bind (find_spec heap d hx) ?_
  intro o ho
  cases o with
  | some id =>
    dsimp only
    rw [spec_ok]
    obtain ⟨c, hc, hv⟩ := ho
    exact ⟨⟨heapExtends_refl heap, hx, hf, Nat.le_succ _, ⟨c, hc, hv⟩, Or.inl rfl, rfl, rfl⟩,
      Or.inl rfl, Or.inl rfl⟩
  | none =>
    dsimp only
    have hcl : (alloc.vec.Vec.len heap.cells).val = heap.cells.val.length :=
      alloc.vec.Vec.len_val _
    have hsl : (alloc.vec.Vec.len heap.index.slots).val = heap.index.slots.val.length :=
      alloc.vec.Vec.len_val _
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := alloc.vec.Vec.len heap.cells) (y := 1#usize)
      (by simp; omega)
    obtain ⟨i3, hi3, hi3v⟩ := UScalar.div_spec (alloc.vec.Vec.len heap.index.slots)
      (y := 2#usize) (by simp)
    rw [hi1, bind_ok, hi3, bind_ok]
    have e1 : (1#usize : Usize).val = 1 := rfl
    have e2 : (2#usize : Usize).val = 2 := rfl
    rw [e1, hcl] at hi1v
    rw [e2, hsl] at hi3v
    refine spec_bind (Pₘ := fun s1 : eval.heap.Heap => ∃ ix : eval.heap.Index,
      s1 = { heap with index := ix } ∧ IndexAgrees s1 ∧
        heap.cells.val.length + 1 < ix.slots.val.length ∧
        SlotsAdd heap.cells.val.length heap.index.slots.val.length ix.slots.val.length) ?_ ?_
    · split
      · rename_i hgt
        have hgt' : i3.val < i1.val := hgt
        refine spec_mono (heap_grow_slots_spec heap hx (by omega)) ?_
        rintro h' ⟨s, rfl, hlt, hix, hsv⟩
        exact ⟨{ slots := s }, rfl, hix, hlt, Or.inr ⟨by omega, hsv⟩⟩
      · rename_i hng
        rw [spec_ok]
        refine ⟨heap.index, rfl, hx, ?_, Or.inl ⟨?_, rfl⟩⟩
        · have hng' : ¬ (i3.val < i1.val) := hng
          have := hx.1
          omega
        · have hng' : ¬ (i3.val < i1.val) := hng
          omega
    rintro s1 ⟨ix, rfl, hix1, hlt1, hsadd⟩
    have hfew : ChunksFew { heap with index := ix } := hf
    refine spec_bind (place_chunks_spec _ d hfit (ChunksFew.room hfew (by dsimp only; omega))) ?_
    rintro ⟨c, s2⟩ ⟨⟨⟨hext2, hcells2, hindex2, hlk2, hlo2, hgrow2⟩, hv2⟩, hstep2⟩
    dsimp only at hext2 hcells2 hindex2 hlk2 hlo2 hgrow2 hv2 hstep2
    obtain ⟨H, hH⟩ := hash_draft_ok d
    have hcl2 : s2.cells.val.length < Usize.max := by rw [hcells2]; omega
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec s2.cells c hcl2)
    have hvl : (alloc.vec.Vec.len v).val = heap.cells.val.length + 1 := by
      have e : (alloc.vec.Vec.len v).val = v.val.length := alloc.vec.Vec.len_val v
      rw [e, hvv, hcells2]
      simp
    obtain ⟨id, hid, hidv⟩ := usize_sub_ok (x := alloc.vec.Vec.len v) (y := 1#usize)
      (by rw [hvl]; simp)
    have hid' : id.val = heap.cells.val.length := by rw [hidv, hvl]; simp
    have hz : ∃ j : Nat, (alloc.vec.Vec.deref s2.index.slots).val[j]? = some 0#usize := by
      rw [deref_val, hindex2]
      exact exists_zero_slot ix.slots.val heap.cells.val.length (by omega) hix1.2.1 hix1.2.2.1
    obtain ⟨k, hk, hkp⟩ := spec_imp_exists (empty_slot_spec _ H hz)
    rw [deref_val, hindex2] at hkp
    obtain ⟨i5, hi5, hi5v⟩ := usize_add_ok (x := id) (y := 1#usize) (by simp; omega)
    have hi5v' : i5.val = heap.cells.val.length + 1 := by rw [hi5v, hid']; simp
    have hkl : k.val < ix.slots.val.length := by
      obtain ⟨D, -, e, -, -⟩ := hkp
      rw [e]
      exact Nat.mod_lt _ (by omega)
    obtain ⟨x0, hx0⟩ : ∃ x, s2.index.slots.val[k.val]? = some x := by
      rw [hindex2]
      exact ⟨_, List.getElem?_eq_getElem hkl⟩
    refine spec_bind (Pₘ := fun h => H = h) (by rw [hH, spec_ok]) ?_
    intro h0 e0
    subst e0
    refine spec_bind (Pₘ := fun w => v = w) (by rw [hv, spec_ok]) ?_
    intro w0 e0
    subst e0
    rw [hid, bind_ok, hk, bind_ok, hi5, bind_ok, vec_index_mut_ok hx0, bind_ok]
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    generalize hh' : ({ s2 with
        cells := v, index := { slots := alloc.vec.Vec.set s2.index.slots k i5 } } :
      eval.heap.Heap) = heap'
    have hs2 : HeapExtends s2 heap' := by
      rw [← hh']
      exact ⟨⟨[c], hvv.symm⟩, chunksExtend_refl _, chunksExtend_refl _, chunksExtend_refl _,
        chunksExtend_refl _, chunksExtend_refl _, chunksExtend_refl _, List.prefix_refl _⟩
    have hext : HeapExtends heap heap' :=
      heapExtends_trans (heapExtends_trans (heapExtends_refl heap) hext2) hs2
    have hcells : heap'.cells.val = heap.cells.val ++ [c] := by
      rw [← hh']
      exact hvv.trans (by rw [hcells2])
    have hview : eval.heap.view heap' c = ok d := view_extend hs2 hv2
    have hcn : heap'.cells.val[heap.cells.val.length]? = some c := by rw [hcells]; simp
    have hslots : heap'.index.slots.val = ix.slots.val.set k.val i5 := by
      rw [← hh']
      show (alloc.vec.Vec.set s2.index.slots k i5).val = _
      rw [alloc.vec.Vec.set_val_eq, hindex2]
    have hix : IndexAgrees heap' := by
      have hs1 : SlotsFor heap' ix.slots.val heap.cells.val.length :=
        slotsFor_extend (heapExtends_trans hext2 hs2) (le_refl _) hix1.slotsFor
      have hH' : eval.heap.hash_cell heap' c = ok H := by rw [hash_cell_eq hview, hH]
      have hs := slotsFor_insert heap' ix.slots.val heap.cells.val.length hs1 hcn hH' hkp i5 hi5v'
      refine indexAgrees_of_slotsFor ?_ ?_
      · rw [hslots, hcells, List.length_set]; simp; omega
      · rw [hslots, hcells]; simpa using hs
    have hfew' : ChunksFew heap' := by
      refine ChunksFew.grow hf ?_ (by rw [hcells]; simp)
      rw [← hh']
      exact hgrow2
    have hlk : heap'.lookups = heap.lookups := by rw [← hh']; exact hlk2
    have hlo : heap'.lookup_of = heap.lookup_of := by rw [← hh']; exact hlo2
    refine ⟨⟨hext, hix, hfew', by rw [hcells]; simp, ⟨c, by rw [hid']; exact hcn, hview⟩,
      Or.inr ⟨c, hcells, hid', hview, ho⟩, hlk, hlo⟩, Or.inr ?_, Or.inr ⟨c, hcells, ?_⟩⟩
    · rw [hslots, List.length_set]
      exact hsadd
    · rw [← hh']
      exact hstep2

/-- The slots of a heap after `Heap::intern` are at most those before or four times its cells. -/
theorem intern_slots_le {heap : eval.heap.Heap} {d : eval.heap.Draft} {r : Usize × eval.heap.Heap}
    (h : InternLight heap d r ∧ (r.2 = heap ∨
      SlotsAdd heap.cells.val.length heap.index.slots.val.length r.2.index.slots.val.length)) :
    r.2.index.slots.val.length ≤ max heap.index.slots.val.length (4 * r.2.cells.val.length) := by
  rcases h.2 with e | hs
  · rw [e]; omega
  · have hle := hs.le_max
    rcases h.1.2.2.2.2.2.1 with e | ⟨c, hc, -⟩
    · rw [e]; omega
    · have : r.2.cells.val.length = heap.cells.val.length + 1 := by rw [hc]; simp
      omega

/-- An intern keeps `HeapDoubled` while twice the cells are at most half of what a `usize`
counts. -/
theorem HeapDoubled.intern {heap : eval.heap.Heap} {d : eval.heap.Draft}
    {r : Usize × eval.heap.Heap} (hd : HeapDoubled heap) (hx : IndexAgrees heap)
    (h : InternLight heap d r ∧ (r.2 = heap ∨
      SlotsAdd heap.cells.val.length heap.index.slots.val.length r.2.index.slots.val.length))
    (hn : 2 * heap.cells.val.length + 1 ≤ Usize.max / 2) : HeapDoubled r.2 := by
  rcases h.1.2.2.2.2.2.1 with e | ⟨c, hc, -, -, -⟩
  · rw [e]; exact hd
  · rcases h.2 with e | hs
    · rw [e]; exact hd
    · unfold HeapDoubled
      rw [hc, List.length_append, List.length_singleton]
      exact Doubled.add hd (by have := hx.1; omega) hs hn

/-- The indexes of the tables with keys stay sized when the heap keeps them and its cells. -/
theorem _root_.Lemma.Link.LookupsSized.mono {h h' : eval.heap.Heap} (hs : LookupsSized h)
    (hlk : h'.lookups = h.lookups)
    (hc : ∀ (i : Nat) (x : eval.heap.Cell), h.cells.val[i]? = some x → h'.cells.val[i]? = some x) :
    LookupsSized h' := by
  intro L hL
  rw [hlk] at hL
  obtain ⟨i, r, v, hi, hsz⟩ := hs L hL
  exact ⟨i, r, v, hc i _ hi, hsz⟩

/-- A heap whose vectors are no longer than its contents need (`HeapSized`) stays so after
`Heap::intern`: the slots by `intern_slots_le`, the index of the tables with keys is kept, and the
arrays take a step for the new cell (`ArraysStep.sized`). -/
theorem _root_.Lemma.Link.HeapSized.intern {heap : eval.heap.Heap} {d : eval.heap.Draft}
    {r : Usize × eval.heap.Heap} (hs : HeapSized heap)
    (h : InternLight heap d r ∧ (r.2 = heap ∨
      SlotsAdd heap.cells.val.length heap.index.slots.val.length r.2.index.slots.val.length) ∧
      (r.2 = heap ∨ ∃ c, r.2.cells.val = heap.cells.val ++ [c] ∧ ArraysStep heap r.2 c)) :
    HeapSized r.2 := by
  rcases h.2.2 with e | ⟨c, hc, ha⟩
  · rw [e]; exact hs
  · have hle := intern_slots_le ⟨h.1, h.2.1⟩
    have hlo : r.2.lookup_of = heap.lookup_of := h.1.2.2.2.2.2.2.2
    have hcl : r.2.cells.val.length = heap.cells.val.length + 1 := by rw [hc]; simp
    have h1 := hs.1
    have hlk : r.2.lookups = heap.lookups := h.1.2.2.2.2.2.2.1
    refine ⟨by omega, by rw [hlo]; exact hs.2.1,
      hs.2.2.1.mono hlk (fun i x hx => by
        rw [hc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx),
      ArraysStep.sized hs.2.2.2 ha hc⟩

/-- The slots of the index of a heap of at most `2^56` cells with the upper bound of `Doubled` fit
in bytes. -/
theorem heap_slots_bytes {heap : eval.heap.Heap}
    (hs : heap.index.slots.val.length ≤ max 16 (4 * heap.cells.val.length))
    (hn : heap.cells.val.length ≤ 2 ^ 56) : VecFits heap.index.slots.val.length slotBytes :=
  vecFits_slots hs hn

end Lemma.Bytes
