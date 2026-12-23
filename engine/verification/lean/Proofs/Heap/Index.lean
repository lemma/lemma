module
import all Aeneas.Data.List.List
public import Proofs.Heap.Complete
public import Proofs.Heap.Slots
public import Proofs.Heap.SlotsGrow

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
          rw [vec_index_ok hc, bind_ok]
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
    eval.heap.Heap.reindex_loop heap slots i ⦃ r => ∃ s : alloc.vec.Vec Usize,
      r = (heap.cells, heap.ids, heap.words, heap.dims, heap.rows, heap.args, heap.enclosings,
        heap.types, heap.lookups, heap.lookup_of, s) ∧
        s.val.length = slots.val.length ∧ SlotsFor heap s.val heap.cells.val.length ⦄ := by
  unfold eval.heap.Heap.reindex_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => heap.cells.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ heap.cells.val.length ∧ q.1.val.length = slots.val.length ∧
      SlotsFor heap q.1.val q.2.val)
  · rintro ⟨sl, i⟩ ⟨hi, hl, hs⟩
    dsimp only at hi hl hs ⊢
    unfold eval.heap.Heap.reindex_loop.body
    by_cases hlt : i < alloc.vec.Vec.len heap.cells
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < heap.cells.val.length := by scalar_tac
      obtain ⟨c, hc⟩ : ∃ c, heap.cells.val[i.val]? = some c :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hc, bind_ok]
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
      exact ⟨sl, rfl, hl, this ▸ hs⟩
  · exact ⟨hi, rfl, hs⟩

/-- Rebuilding a hash index cannot change the cell array, even if the
caller only knows that the rebuild returned. -/
private theorem reindex_cells (heap : eval.heap.Heap) (slots : alloc.vec.Vec Usize) (i : Usize)
    {r} (call : heap.reindex_loop slots i = ok r) : ∃ slots',
      r = (heap.cells,heap.ids,heap.words,heap.dims,heap.rows,heap.args,heap.enclosings,
        heap.types,heap.lookups,heap.lookup_of,slots') ∧
      ∀ registry, eval.heap.Heap.reindex_loop {heap with lookup_of := registry} slots i =
        ok (heap.cells,heap.ids,heap.words,heap.dims,heap.rows,heap.args,heap.enclosings,
          heap.types,heap.lookups,registry,slots') := by
  unfold eval.heap.Heap.reindex_loop at call
  rw [loop.eq_def] at call
  by_cases active : i < heap.cells.len
  · simp only [eval.heap.Heap.reindex_loop.body,active,ite_true] at call
    obtain ⟨result,step,rest⟩ := (bind_eq_ok ..).mp call
    obtain ⟨cell,get,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨hash,hashed,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨k,empty,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨next,inc,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨⟨old,back⟩,atSlot,eq⟩ := (bind_eq_ok ..).mp step
    have := ok_injective eq
    subst result
    obtain ⟨dst,same,follow⟩ := reindex_cells heap (back next) next rest
    refine ⟨dst,same,fun registry => ?_⟩
    have hashEq : eval.heap.hash_cell {heap with lookup_of := registry} cell = ok hash := hashed
    unfold eval.heap.Heap.reindex_loop
    rw [loop.eq_def]
    simp only [eval.heap.Heap.reindex_loop.body,active,ite_true,get,bind_ok,hashEq,
      empty,inc,atSlot,uncurry]
    exact follow registry
  · simp only [eval.heap.Heap.reindex_loop.body,active,ite_false,bind_ok,ok.injEq] at call
    rw [← call]
    refine ⟨_,rfl,fun registry => ?_⟩
    unfold eval.heap.Heap.reindex_loop
    rw [loop.eq_def]
    simp only [eval.heap.Heap.reindex_loop.body,active,ite_false,bind_ok]
termination_by heap.cells.val.length - i.val
decreasing_by
  have hn : next.val = i.val + 1 := (usize_add_eq_ok.mp inc).2
  have hi : i.val < heap.cells.val.length := by scalar_tac
  omega

open Lemma.Bytes

/-- Resizing uses the slot buffer already owned by the heap. Resetting it
before filling it clears every old entry, even with spare capacity. -/
theorem grow_reindex (heap : eval.heap.Heap) :
    ∃ size : Usize, ∃ slots : alloc.vec.Vec Usize,
      size.val = grownSlots heap.index.slots.val.length ∧
      slots.val = List.replicate size.val 0#usize ∧ heap.grow = heap.reindex slots := by
  obtain ⟨size,compute,eq⟩ := spec_imp_exists (grown_count_spec heap.index.slots.len)
  obtain ⟨empty,reset,contents⟩ := spec_imp_exists
    (alloc.vec.Vec.resize_spec core.clone.CloneUsize heap.index.slots 0#usize 0#usize (by rfl))
  obtain ⟨slots,fill,values⟩ := spec_imp_exists
    (alloc.vec.Vec.resize_spec core.clone.CloneUsize empty size 0#usize (by rfl))
  refine ⟨size,slots,eq,?_,?_⟩
  · simp [values,contents,List.resize]
  · change plan.scope.reset core.clone.CloneUsize heap.index.slots 0#usize = ok empty at reset
    simp only [eval.heap.Heap.grow,compute,bind_ok,core.mem.swap,uncurry,
          reset,fill]
    rfl

theorem grow_index_only {heap out : eval.heap.Heap} (call : heap.grow = ok out) :
    ∃ idx, out = {heap with index := idx} := by
  obtain ⟨_,slots,_,_,rebuild⟩ := grow_reindex heap
  rw [rebuild] at call
  unfold eval.heap.Heap.reindex at call
  obtain ⟨r,reindexed,last⟩ := (bind_eq_ok ..).mp call
  obtain ⟨_,rfl,-⟩ := reindex_cells heap slots 0#usize reindexed
  rw [← ok_injective last]
  exact ⟨_,rfl⟩

/-- Rebuilding the cell index only reads drafts. Recording a new table
position first has no effect on any slot chosen by the rebuild. -/
theorem grow_lookup_of {heap out : eval.heap.Heap} (call : heap.grow = ok out)
    (registry : eval.table.KeyTable) :
    eval.heap.Heap.grow {heap with lookup_of := registry} = ok {out with lookup_of := registry} := by
  obtain ⟨n,slots,size,values,rebuild⟩ := grow_reindex heap
  obtain ⟨m,other,size',values',rebuild'⟩ := grow_reindex {heap with lookup_of := registry}
  have eq : slots = other := by
    apply alloc.vec.Vec.ext
    simp only [values,values',size,size']
  subst other
  rw [rebuild] at call
  rw [rebuild']
  unfold eval.heap.Heap.reindex at call ⊢
  obtain ⟨r,reindexed,last⟩ := (bind_eq_ok ..).mp call
  obtain ⟨_,rfl,follow⟩ := reindex_cells heap slots 0#usize reindexed
  rw [← ok_injective last,follow,bind_ok]
  rfl

theorem grow_storage {heap out : eval.heap.Heap} (call : heap.grow = ok out) :
    out.cells = heap.cells ∧ out.words = heap.words := by
  obtain ⟨_,rfl⟩ := grow_index_only call
  exact ⟨rfl,rfl⟩

theorem grow_cells {heap out : eval.heap.Heap} (call : heap.grow = ok out) :
    out.cells = heap.cells := (grow_storage call).1

/-- Rebuild the index in empty storage without moving any cell. -/
theorem reindex_spec (heap : eval.heap.Heap) (hx : IndexAgrees heap)
    (sl : alloc.vec.Vec Usize) (size : Usize)
    (hslv : sl.val = List.replicate size.val 0#usize)
    (hgr : heap.cells.val.length + 1 < size.val) :
    heap.reindex sl ⦃ h' => ∃ s : alloc.vec.Vec Usize,
      h' = { heap with index := { slots := s } } ∧ heap.cells.val.length + 1 < s.val.length ∧
      IndexAgrees h' ∧ s.val.length = size.val ⦄ := by
  unfold eval.heap.Heap.reindex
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
  obtain ⟨out, hs, s, rfl, hsl', hsf⟩ := spec_imp_exists (grow_loop_spec heap (fun j c hc => hx.view hc) sl
    0#usize (by simp) (by rw [hslv]; simp; omega) hs0)
  simp only [hs, bind_ok, uncurry, spec_ok]
  have hsl2 : s.val.length = size.val := by rw [hsl', hslv]; simp
  refine ⟨s, rfl, by rw [hsl2]; exact hgr, ⟨by dsimp only; omega, hsf.1, hsf.2.1, ?_⟩,
    hsl2⟩
  intro i c hc
  dsimp only
  rw [hash_cell_index]
  exact hsf.2.2 i (lt_of_cell hc) c hc

/-- `Heap::grow` gives the heap with an index of `grownSlots` slots that agrees with the cells
(`grow_spec` with the number of slots). -/
theorem grow_with_slots_spec (heap : eval.heap.Heap) (hx : IndexAgrees heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    eval.heap.Heap.grow heap ⦃ h' => ∃ s : alloc.vec.Vec Usize,
      h' = { heap with index := { slots := s } } ∧ heap.cells.val.length + 1 < s.val.length ∧
      IndexAgrees h' ∧ s.val.length = grownSlots heap.index.slots.val.length ⦄ := by
  have hn := hx.1
  obtain ⟨size,sl,hsv,hslv,rebuild⟩ := grow_reindex heap
  rw [rebuild]
  have hgr : heap.cells.val.length + 1 < size.val := by
    rw [hsv]
    unfold grownSlots
    split <;> omega
  rw [← hsv]
  exact reindex_spec heap hx sl size hslv hgr

/-- `Heap::grow` gives the heap with an index of more slots than the cells and one more, that agrees
with the cells. -/
theorem grow_spec (heap : eval.heap.Heap) (hx : IndexAgrees heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    eval.heap.Heap.grow heap ⦃ h' => ∃ s : alloc.vec.Vec Usize,
      h' = { heap with index := { slots := s } } ∧ heap.cells.val.length + 1 < s.val.length ∧
      IndexAgrees h' ⦄ := by
  refine spec_mono (grow_with_slots_spec heap hx hroom) ?_
  rintro h' ⟨s, eq, room, valid, -⟩
  exact ⟨s, eq, room, valid⟩

end Lemma.Link.HeapSpec
