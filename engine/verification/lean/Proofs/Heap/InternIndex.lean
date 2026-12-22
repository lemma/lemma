module
public import Proofs.Heap.Place
public import Proofs.Heap.Parts

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link

/-! ## The numbers of a draft fit in one range -/

theorem limbs_le_of_size {a : math.naturals.Natural} (hw : Natural.Wf a)
    (hs : Nat.size (Natural.value a) ≤ 32768) : a.limbs.val.length ≤ 1024 := by
  by_contra hcon
  have hne : a.limbs.val ≠ [] := by
    intro h
    rw [h] at hcon
    simp at hcon
  have hle := NoZero.le hw hne
  have hbase : base = 2 ^ 32 := rfl
  rw [hbase, ← pow_mul] at hle
  have hlt : 32 * (a.limbs.val.length - 1) < Nat.size (Natural.value a) := Nat.lt_size.mpr hle
  omega

/-- The two magnitudes of a large rational fit in a single range. -/
theorem large_limbs {p : math.rationals.Parts} (hv : Rational.Valid (.Large p)) :
    p.numerator.limbs.val.length + p.denominator.limbs.val.length ≤ 2048 := by
  obtain ⟨hwf, hfit⟩ := hv
  obtain ⟨hwf, -⟩ := hwf
  obtain ⟨hn, hd⟩ := hfit
  have hval : Rational.value (.Large p) = Parts.value p := rfl
  rw [hval, hwf.num] at hn
  rw [hval, hwf.den] at hd
  have hn' : Nat.size (Natural.value p.numerator) ≤ 32768 := by
    split at hn <;> simpa using hn
  have h1 := limbs_le_of_size hwf.numerator hn'
  have h2 := limbs_le_of_size hwf.denominator hd
  omega

/-- The limbs of a valid number have at most 1024 limbs each. -/
theorem numberFits_numDraft {r : math.rationals.Rational} (hv : Rational.Valid r) :
    NumberFits (numDraft r) := by
  cases r with
  | Small s => trivial
  | Large p =>
    have := large_limbs hv
    show (alloc.vec.Vec.deref p.numerator.limbs).val.length +
      (alloc.vec.Vec.deref p.denominator.limbs).val.length ≤ Usize.max
    rw [deref_val, deref_val]
    have floor := chunk_le_max
    omega

/-! ## The index of slots -/

theorem _root_.Lemma.Link.IndexAgrees.slotsFor {heap : eval.heap.Heap} (hx : IndexAgrees heap) :
    SlotsFor heap heap.index.slots.val heap.cells.val.length :=
  ⟨hx.2.1, hx.2.2.1, fun j _ c hc => hx.2.2.2 j c hc⟩

theorem indexAgrees_of_slotsFor {heap : eval.heap.Heap}
    (hlt : heap.cells.val.length < heap.index.slots.val.length)
    (hs : SlotsFor heap heap.index.slots.val heap.cells.val.length) : IndexAgrees heap :=
  ⟨hlt, hs.1, hs.2.1, fun i c hc => hs.2.2 i (lt_of_cell hc) c hc⟩

theorem slotsFor_extend {h h' : eval.heap.Heap} (hh : HeapExtends h h') {slots : List Usize}
    {i : Nat} (hi : i ≤ h.cells.val.length) (hs : SlotsFor h slots i) : SlotsFor h' slots i := by
  refine ⟨hs.1, hs.2.1, fun j hj c hc => ?_⟩
  obtain ⟨H, hH, rest⟩ := hs.2.2 j hj c (getElem?_of_prefix hh.cells hc (by omega))
  exact ⟨H, hash_cell_extend hh hH, rest⟩

/-- What `Heap::intern` gives in a heap whose index agrees and whose arrays have few chunks: an
extension whose index agrees and whose arrays have few chunks, with at most one more cell, whose
cell at the id is the draft; it is the heap itself, or the heap with a new cell at its end, which
is the draft, when no old cell is. -/
def InternLight (heap : eval.heap.Heap) (d : eval.heap.Draft) (r : Usize × eval.heap.Heap) : Prop :=
  HeapExtends heap r.2 ∧ IndexAgrees r.2 ∧ ChunksFew r.2 ∧
    r.2.cells.val.length ≤ heap.cells.val.length + 1 ∧
    (∃ c, r.2.cells.val[r.1.val]? = some c ∧ eval.heap.view r.2 c = ok d) ∧
    (r.2 = heap ∨ ∃ c, r.2.cells.val = heap.cells.val ++ [c] ∧ r.1.val = heap.cells.val.length ∧
      eval.heap.view r.2 c = ok d ∧
      ∀ (i : Nat) (c' : eval.heap.Cell), heap.cells.val[i]? = some c' →
        eval.heap.view heap c' ≠ ok d) ∧
    r.2.lookups = heap.lookups ∧ r.2.lookup_of = heap.lookup_of

/-- `Heap::intern` of a draft that fits, in a heap whose index agrees, whose arrays have few chunks
and that has room. -/
theorem intern_light_spec (heap : eval.heap.Heap) (d : eval.heap.Draft) (hx : IndexAgrees heap)
    (hf : ChunksFew heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hfit : DraftFits d) :
    eval.heap.Heap.intern heap d ⦃ r => InternLight heap d r ⦄ := by
  unfold eval.heap.Heap.intern eval.heap.Heap.insert_new eval.heap.Heap.publish
  refine spec_bind (find_spec heap d hx) ?_
  intro o ho
  cases o with
  | some id =>
    dsimp only
    rw [spec_ok]
    obtain ⟨c, hc, hv⟩ := ho
    exact ⟨heapExtends_refl heap, hx, hf, Nat.le_succ _, ⟨c, hc, hv⟩, Or.inl rfl, rfl, rfl⟩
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
    refine spec_bind (Pₘ := fun s1 : eval.heap.Heap => ∃ ix : eval.heap.Index,
      s1 = { heap with index := ix } ∧ IndexAgrees s1 ∧
        heap.cells.val.length + 1 < ix.slots.val.length) ?_ ?_
    · split
      · refine spec_mono (grow_spec heap hx (by omega)) ?_
        rintro h' ⟨s, rfl, hlt, hix⟩
        exact ⟨{ slots := s }, rfl, hix, hlt⟩
      · rename_i hng
        rw [spec_ok]
        refine ⟨heap.index, rfl, hx, ?_⟩
        have hng' : ¬ (i3.val < i1.val) := hng
        have := hx.1
        have e1 : (1#usize : Usize).val = 1 := rfl
        have e2 : (2#usize : Usize).val = 2 := rfl
        rw [e1] at hi1v
        rw [e2] at hi3v
        omega
    rintro s1 ⟨ix, rfl, hix1, hlt1⟩
    have hfew : ChunksFew { heap with index := ix } := hf
    refine spec_bind (place_spec _ d hfit (ChunksFew.room hfew (by dsimp only; omega))) ?_
    rintro ⟨c, s2⟩ ⟨⟨hext2, hcells2, hindex2, hlk2, hlo2, hgrow2⟩, hv2⟩
    dsimp only at hext2 hcells2 hindex2 hlk2 hlo2 hgrow2 hv2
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
    exact ⟨hext, hix, hfew', by rw [hcells]; simp, ⟨c, by rw [hid']; exact hcn, hview⟩,
      Or.inr ⟨c, hcells, hid', hview, ho⟩, hlk, hlo⟩

end Lemma.Link.HeapSpec
