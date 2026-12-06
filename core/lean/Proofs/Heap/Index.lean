module
public import Proofs.Heap.Complete
public import Proofs.Heap.Slots

/-! The index of the heap: `Heap::find` finds a cell that is a draft exactly when there is one
(`find_spec`) and `Heap::grow` rebuilds the index with twice the slots (`grow_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link

/-- A heap is the record of its fields. -/
theorem heap_eta (heap : eval.heap.Heap) :
    ({ cells := heap.cells, ids := heap.ids, words := heap.words, dims := heap.dims,
       rows := heap.rows, args := heap.args, enclosings := heap.enclosings, types := heap.types,
       index := { slots := heap.index.slots }, lookups := heap.lookups, lookup_of := heap.lookup_of } :
       eval.heap.Heap) = heap := rfl

/-! ## Finding a draft -/

/-- What `Heap::find` gives: the id of a cell that is the draft, or none when no cell is. -/
def FindOk (heap : eval.heap.Heap) (d : eval.heap.Draft) : Option Usize → Prop
  | some id => ∃ c, heap.cells.val[id.val]? = some c ∧ eval.heap.view heap c = ok d
  | none => ∀ (i : Nat) (c : eval.heap.Cell), heap.cells.val[i]? = some c →
      eval.heap.view heap c ≠ ok d

/-- The slots probed from the slot of the hash `H` before the step `s` hold ids of cells that are
not the draft. -/
def Probed (heap : eval.heap.Heap) (d : eval.heap.Draft) (H s : Nat) : Prop :=
  ∀ t < s, ∃ x : Usize, heap.index.slots.val[(H + t) % heap.index.slots.val.length]? = some x ∧
    x.val ≠ 0 ∧ ∀ c, heap.cells.val[x.val - 1]? = some c → eval.heap.view heap c ≠ ok d

/-- No cell is the draft when the probe met an empty slot or probed every slot. -/
theorem findOk_none {heap : eval.heap.Heap} {d : eval.heap.Draft} (hx : IndexAgrees heap)
    {H : Usize} (hH : eval.heap.hash_draft d = ok H) {s : Nat} (hp : Probed heap d H.val s)
    (hend : s = heap.index.slots.val.length ∨
      heap.index.slots.val[(H.val + s) % heap.index.slots.val.length]? = some 0#usize) :
    FindOk heap d none := by
  intro i c hc hv
  obtain ⟨H', hH', D, x, hD, hxs, hxi, hbefore⟩ := hx.2.2.2 i c hc
  rw [hash_cell_eq hv, hH, ok.injEq] at hH'
  subst hH'
  have hfalse : ∀ t < s, t ≠ D := by
    intro t ht e
    subst e
    obtain ⟨y, hy, -, hne⟩ := hp t ht
    rw [hxs] at hy
    cases hy
    exact hne c (by rw [hxi]; simpa using hc) hv
  rcases hend with rfl | h0
  · exact hfalse D hD rfl
  · rcases Nat.lt_trichotomy D s with hlt | rfl | hgt
    · exact hfalse D hlt rfl
    · rw [hxs] at h0; cases h0; simp at hxi
    · obtain := hbefore s hgt 0#usize h0
      simp_all

theorem find_loop_spec (heap : eval.heap.Heap) (d : eval.heap.Draft) (hx : IndexAgrees heap)
    {H : Usize} (hH : eval.heap.hash_draft d = ok H) (k : Usize) (steps : Usize)
    (hs : steps.val ≤ heap.index.slots.val.length)
    (hk : k.val = (H.val + steps.val) % heap.index.slots.val.length)
    (hp : Probed heap d H.val steps.val) :
    eval.heap.Heap.find_loop heap.cells heap.ids heap.words heap.dims heap.rows heap.args
      heap.enclosings heap.types heap.index.slots heap.lookups heap.lookup_of d (alloc.vec.Vec.len heap.index.slots) k none
      steps ⦃ o => FindOk heap d o ⦄ := by
  have hn : 0 < heap.index.slots.val.length := by have := hx.1; omega
  unfold eval.heap.Heap.find_loop
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Option Usize × Usize => heap.index.slots.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ heap.index.slots.val.length ∧
      q.1.val = (H.val + q.2.2.val) % heap.index.slots.val.length ∧
      match q.2.1 with
      | none => Probed heap d H.val q.2.2.val
      | some id => FindOk heap d (some id))
  · rintro ⟨k, found, steps⟩ ⟨hs, hk, hf⟩
    unfold eval.heap.Heap.find_loop.body
    cases found with
    | some id =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact hf
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      have hlen : (alloc.vec.Vec.len heap.index.slots).val = heap.index.slots.val.length :=
        alloc.vec.Vec.len_val _
      by_cases hlt : steps < alloc.vec.Vec.len heap.index.slots
      · simp only [hlt, ↓reduceIte]
        have hlt' : steps.val < heap.index.slots.val.length := by scalar_tac
        have hkl : k.val < heap.index.slots.val.length := by rw [hk]; exact Nat.mod_lt _ hn
        obtain ⟨x, hxk⟩ : ∃ x, heap.index.slots.val[k.val]? = some x :=
          ⟨_, List.getElem?_eq_getElem hkl⟩
        rw [vec_index_ok hxk, bind_ok]
        by_cases hx0 : x = 0#usize
        · subst hx0
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
          exact findOk_none hx hH hf (Or.inr (by rw [← hk]; exact hxk))
        · have hx0' : x.val ≠ 0 := fun h => hx0 (usize_ext (by simp [h]))
          simp only [bne_iff_ne, ne_eq, hx0, not_false_eq_true, ↓reduceIte]
          have hxle := hx.2.1 _ _ hxk
          obtain ⟨id, hid, hidv⟩ := usize_sub_ok (x := x) (y := 1#usize) (by simp; omega)
          rw [hid, bind_ok]
          obtain ⟨c, hc⟩ : ∃ c, heap.cells.val[id.val]? = some c :=
            ⟨_, List.getElem?_eq_getElem (by simp at hidv; omega)⟩
          rw [vec_index_ok hc, bind_ok, heap_eta heap]
          obtain ⟨d1, hd1⟩ := hx.view hc
          rw [hd1, bind_ok]
          obtain ⟨b, hb, hbe⟩ := same_draft_eq d1 d
          rw [hb, bind_ok]
          obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
          have hi1v' : i1.val = k.val + 1 := by simpa using hi1v
          have ek : (if i1 = alloc.vec.Vec.len heap.index.slots then (0#usize : Usize) else i1).val =
              (H.val + (steps.val + 1)) % heap.index.slots.val.length := by
            rw [← Nat.add_assoc, ← mod_step hn, ← hk]
            by_cases e : i1 = alloc.vec.Vec.len heap.index.slots
            · have : k.val + 1 = heap.index.slots.val.length := by
                have := congrArg UScalar.val e; rw [hlen] at this; omega
              simp [e, this]
            · have : k.val + 1 ≠ heap.index.slots.val.length := by
                intro h'; apply e; apply usize_ext; rw [hlen]; omega
              simp [e, this, hi1v']
          obtain ⟨s1, hs1, hs1v⟩ := usize_add_ok (x := steps) (y := 1#usize) (by simp; scalar_tac)
          have hs1v' : s1.val = steps.val + 1 := by simpa using hs1v
          by_cases hbt : b = true
          · simp only [hbt, ↓reduceIte, bind_ok, hi1, hs1]
            split
            · rename_i e; simp only [bind_ok, spec_ok]
              refine ⟨⟨by simp at hs1v; omega, ?_, ?_⟩, by simp at hs1v; omega⟩
              · have := ek; rw [ite_eq_left e] at this; rw [this, hs1v']
              · exact ⟨c, hc, by rw [hd1, hbe.mp hbt]⟩
            · rename_i e; simp only [bind_ok, spec_ok]
              refine ⟨⟨by simp at hs1v; omega, ?_, ?_⟩, by simp at hs1v; omega⟩
              · have := ek; rw [ite_eq_right e] at this; rw [this, hs1v']
              · exact ⟨c, hc, by rw [hd1, hbe.mp hbt]⟩
          · simp only [hbt, Bool.false_eq_true, ↓reduceIte, bind_ok, hi1, hs1]
            have hp' : Probed heap d H.val (steps.val + 1) := by
              intro t ht
              rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
              · exact hf t ht
              · refine ⟨x, by rw [← hk]; exact hxk, hx0', fun c' hc' hv' => hbt ?_⟩
                have : x.val - 1 = id.val := by simp at hidv; omega
                rw [this, hc] at hc'
                cases hc'
                exact hbe.mpr (by rw [hd1, ok.injEq] at hv'; exact hv')
            split
            · rename_i e; simp only [bind_ok, spec_ok]
              refine ⟨⟨by simp at hs1v; omega, ?_, ?_⟩, by simp at hs1v; omega⟩
              · have := ek; rw [ite_eq_left e] at this; rw [this, hs1v']
              · simp only [hs1v]; simpa using hp'
            · rename_i e; simp only [bind_ok, spec_ok]
              refine ⟨⟨by simp at hs1v; omega, ?_, ?_⟩, by simp at hs1v; omega⟩
              · have := ek; rw [ite_eq_right e] at this; rw [this, hs1v']
              · simp only [hs1v]; simpa using hp'
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hge : steps.val = heap.index.slots.val.length := by scalar_tac
        exact findOk_none hx hH hf (Or.inl hge)
  · exact ⟨hs, hk, hp⟩

/-- `Heap::find` gives the id of a cell that is the draft, or none when no cell is. -/
theorem find_spec (heap : eval.heap.Heap) (d : eval.heap.Draft) (hx : IndexAgrees heap) :
    eval.heap.Heap.find heap d ⦃ o => FindOk heap d o ⦄ := by
  have hn : 0 < heap.index.slots.val.length := by have := hx.1; omega
  unfold eval.heap.Heap.find
  obtain ⟨H, hH⟩ := hash_draft_ok d
  rw [hH, bind_ok]
  obtain ⟨k, hk, hkv⟩ := usize_rem_ok (x := H) (y := alloc.vec.Vec.len heap.index.slots)
    (by have := alloc.vec.Vec.len_val heap.index.slots; simp only [alloc.vec.Vec.length] at this; omega)
  rw [hk, bind_ok]
  exact find_loop_spec heap d hx hH k 0#usize (by simp) (by rw [hkv]; simp)
    (fun t ht => absurd ht (by simp))

/-! ## Growing the index -/

/-- The hash of a cell does not read the index. -/
theorem hash_cell_index (heap : eval.heap.Heap) (ix : eval.heap.Index) (c : eval.heap.Cell) :
    eval.heap.hash_cell { heap with index := ix } c = eval.heap.hash_cell heap c := rfl

/-- The slots `slots` index the first `i` cells of the heap as `IndexAgrees` says. -/
def SlotsFor (heap : eval.heap.Heap) (slots : List Usize) (i : Nat) : Prop :=
  (∀ (k : Nat) (x : Usize), slots[k]? = some x → x.val ≤ i) ∧
  (∀ (k k' : Nat) (x : Usize), slots[k]? = some x → slots[k']? = some x → x.val ≠ 0 → k = k') ∧
  ∀ j < i, ∀ (c : eval.heap.Cell), heap.cells.val[j]? = some c →
    ∃ H : Usize, eval.heap.hash_cell heap c = ok H ∧
      ∃ (D : Nat) (x : Usize), D < slots.length ∧ slots[(H.val + D) % slots.length]? = some x ∧
        x.val = j + 1 ∧ ∀ d' < D, ∀ y : Usize,
          slots[(H.val + d') % slots.length]? = some y → y.val ≠ 0

/-- The id of the cell `i` plus one placed at the first empty slot from its hash. -/
theorem slotsFor_insert (heap : eval.heap.Heap) (slots : List Usize) (i : Nat)
    (hs : SlotsFor heap slots i) {c : eval.heap.Cell} (hc : heap.cells.val[i]? = some c)
    {H : Usize} (hH : eval.heap.hash_cell heap c = ok H) {k : Nat} (hk : EmptyFrom slots H.val k)
    (u : Usize) (hu : u.val = i + 1) : SlotsFor heap (slots.set k u) (i + 1) := by
  obtain ⟨hle, hd, hcl⟩ := hs
  obtain ⟨D, hD, rfl, hz, hb⟩ := hk
  have hn : 0 < slots.length := by omega
  have hK : (H.val + D) % slots.length < slots.length := Nat.mod_lt _ hn
  have hset := getElem?_set_eq slots hK u
  have hne : ∀ (j : Nat) (y : Usize), slots[j]? = some y → y.val ≠ 0 →
      (H.val + D) % slots.length ≠ j := by
    intro j y hy hy0 e
    rw [← e, hz] at hy
    cases hy
    exact hy0 rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j x hx
    rw [hset] at hx
    split at hx
    · cases hx; omega
    · have := hle j x hx; omega
  · intro j j' x h1 h2 hx0
    rw [hset] at h1 h2
    split at h1 <;> split at h2
    · rename_i e1 e2; rw [← e1, ← e2]
    · cases h1; have := hle _ _ h2; omega
    · cases h2; have := hle _ _ h1; omega
    · exact hd j j' x h1 h2 hx0
  · intro j hj c' hc'
    simp only [List.length_set]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · obtain ⟨H', hH', D', x, hD', hx, hxv, hb'⟩ := hcl j hj c' hc'
      refine ⟨H', hH', D', x, hD', ?_, hxv, ?_⟩
      · rw [hset, ite_eq_right (hne _ _ hx (by omega))]; exact hx
      · intro d' hd' y hy
        rw [hset] at hy
        split at hy
        · cases hy; omega
        · exact hb' d' hd' y hy
    · rw [hc] at hc'
      cases hc'
      refine ⟨H, hH, D, u, hD, by rw [hset, ite_eq_left rfl], hu, ?_⟩
      intro d' hd' y hy
      obtain ⟨y', hy', hy0⟩ := hb d' hd'
      rw [hset, ite_eq_right (hne _ _ hy' hy0), hy'] at hy
      cases hy
      exact hy0

theorem grow_loop_spec (heap : eval.heap.Heap)
    (hv : ∀ (j : Nat) (c : eval.heap.Cell), heap.cells.val[j]? = some c →
      ∃ d, eval.heap.view heap c = ok d)
    (slots : alloc.vec.Vec Usize) (i : Usize) (hi : i.val ≤ heap.cells.val.length)
    (hlen : heap.cells.val.length < slots.val.length) (hs : SlotsFor heap slots.val i.val) :
    eval.heap.Heap.grow_loop heap.cells heap.ids heap.words heap.dims heap.rows heap.args
      heap.enclosings heap.types heap.index.slots heap.lookups heap.lookup_of slots i ⦃ s =>
        s.val.length = slots.val.length ∧ SlotsFor heap s.val heap.cells.val.length ⦄ := by
  unfold eval.heap.Heap.grow_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => heap.cells.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ heap.cells.val.length ∧ q.1.val.length = slots.val.length ∧
      SlotsFor heap q.1.val q.2.val)
  · rintro ⟨sl, i⟩ ⟨hi, hl, hs⟩
    dsimp only at hi hl hs ⊢
    unfold eval.heap.Heap.grow_loop.body
    by_cases hlt : i < alloc.vec.Vec.len heap.cells
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < heap.cells.val.length := by scalar_tac
      obtain ⟨c, hc⟩ : ∃ c, heap.cells.val[i.val]? = some c :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hc, bind_ok, heap_eta heap]
      obtain ⟨d, hd⟩ := hv _ _ hc
      obtain ⟨H, hH⟩ := hash_cell_ok_iff.mpr ⟨d, hd⟩
      rw [hH, bind_ok]
      have hz : ∃ j : Nat, (alloc.vec.Vec.deref sl).val[j]? = some 0#usize := by
        rw [deref_val]; exact exists_zero_slot sl.val i.val (by omega) hs.1 hs.2.1
      obtain ⟨k, hk, hkp⟩ := spec_imp_exists (empty_slot_spec (alloc.vec.Vec.deref sl) H hz)
      rw [deref_val] at hkp
      rw [hk, bind_ok]
      obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
      have hkl : k.val < sl.val.length := by
        obtain ⟨D, -, e, -, -⟩ := hkp; rw [e]; exact Nat.mod_lt _ (by omega)
      obtain ⟨x0, hx0⟩ : ∃ x, sl.val[k.val]? = some x := ⟨_, List.getElem?_eq_getElem hkl⟩
      simp only [hi3, bind_ok, vec_index_mut_ok hx0]
      show (ok (cont (sl.set k i3, i3)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, by simp [hl], ?_⟩, by omega⟩
      simp only [alloc.vec.Vec.set_val_eq]
      rw [hi3v']
      exact slotsFor_insert heap sl.val i.val hs hc hH hkp i3 hi3v'
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = heap.cells.val.length := by scalar_tac
      exact ⟨hl, this ▸ hs⟩
  · exact ⟨hi, rfl, hs⟩

/-- `Heap::grow` gives the heap with an index of more slots than the cells and one more, that agrees
with the cells. -/
theorem grow_spec (heap : eval.heap.Heap) (hx : IndexAgrees heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    eval.heap.Heap.grow heap ⦃ h' => ∃ s : alloc.vec.Vec Usize,
      h' = { heap with index := { slots := s } } ∧ heap.cells.val.length + 1 < s.val.length ∧
      IndexAgrees h' ⦄ := by
  have hn := hx.1
  have hlen : (alloc.vec.Vec.len heap.index.slots).val = heap.index.slots.val.length :=
    alloc.vec.Vec.len_val _
  unfold eval.heap.Heap.grow
  obtain ⟨half, hhalf, hhv⟩ := UScalar.div_spec core.num.Usize.MAX (y := 2#usize) (by simp)
  rw [hhalf, bind_ok]
  obtain ⟨size, hsize, hsv⟩ : ∃ size : Usize,
      (if alloc.vec.Vec.len heap.index.slots ≤ half then alloc.vec.Vec.len heap.index.slots * 2#usize
        else ok core.num.Usize.MAX) = ok size ∧ heap.cells.val.length + 1 < size.val := by
    split
    · rename_i hle
      have hle' : heap.index.slots.val.length ≤ Usize.max / 2 := by
        have : half.val ≤ Usize.max / 2 := by rw [hhv]; simp [core.num.Usize.MAX]
        scalar_tac
      obtain ⟨z, hz, hv⟩ := spec_imp_exists (UScalar.mul_spec (x := alloc.vec.Vec.len heap.index.slots)
        (y := 2#usize) (by scalar_tac))
      exact ⟨z, hz, by simp at hv; omega⟩
    · exact ⟨_, rfl, by simp [core.num.Usize.MAX]; omega⟩
  rw [hsize, bind_ok]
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
  have hsl2 : heap.cells.val.length + 1 < s.val.length := by rw [hsl', hslv]; simp; omega
  refine ⟨s, rfl, hsl2, by dsimp only; omega, hsf.1, hsf.2.1, ?_⟩
  intro i c hc
  dsimp only
  rw [hash_cell_index]
  exact hsf.2.2 i (lt_of_cell hc) c hc

end Lemma.Link.HeapSpec
