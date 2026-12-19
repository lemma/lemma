module
public import Proofs.Heap.Place
public import Proofs.Heap.SlotsGrow

/-! The chunks of an array of the heap (`put` in `eval/heap.rs`): `put` of `a` and `b` appends them
to the last chunk when that stays within `CHUNK = 65536` elements, and otherwise puts them alone in
a new chunk, so every chunk that it changes or makes has at most `max 65536 (|a| + |b|)` elements
(`put_chunks_spec`: `put_spec` with the lengths). Chunks of at most `N` elements stay so when every
range put is at most `N` long and `65536 ≤ N` (`ChunksLe.put`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Bytes

open Lemma.Link Lemma.Link.HeapSpec

variable {T : Type}

/-- Every chunk has at most `N` elements. -/
def ChunksLe (N : Nat) (chunks : List (alloc.vec.Vec T)) : Prop :=
  ∀ w ∈ chunks, w.val.length ≤ N

/-- `put` as `put_spec` says, and every chunk of the result is a chunk that was there at its index
or has at most `max 65536 (|a| + |b|)` elements. -/
theorem put_chunks_spec (inst : core.marker.Copy T) (chunks : alloc.vec.Vec (alloc.vec.Vec T))
    (a b : Slice T) (hab : a.val.length + b.val.length ≤ Usize.max)
    (hn : chunks.val.length < Usize.max) :
    eval.heap.put inst chunks a b ⦃ r => PutOk chunks.val a.val b.val r ∧
      ∀ (k : Nat) (w : alloc.vec.Vec T), r.2.val[k]? = some w →
        chunks.val[k]? = some w ∨ w.val.length ≤ max 65536 (a.val.length + b.val.length) ⦄ := by
  unfold eval.heap.put
  have hla : (Slice.len a).val = a.val.length := Slice.len_val a
  have hlb : (Slice.len b).val = b.val.length := Slice.len_val b
  have hln : (alloc.vec.Vec.len chunks).val = chunks.val.length := alloc.vec.Vec.len_val chunks
  have hC := chunk_val
  have hCm := chunk_le_max
  refine spec_bind (Pₘ := fun f : Bool => f = true → 0 < chunks.val.length ∧
    ∃ v : alloc.vec.Vec T, chunks.val[chunks.val.length - 1]? = some v ∧
      v.val.length + a.val.length + b.val.length ≤ 65536) ?_ ?_
  · split
    · rename_i hpos
      dsimp only
      split
      · rename_i hle
        obtain ⟨i3, hi3, hi3v⟩ := usize_sub_ok (x := eval.heap.CHUNK) (y := Slice.len a)
          (by scalar_tac)
        rw [hi3, bind_ok]
        split
        · rename_i hle2
          have hpos' : 0 < chunks.val.length := by scalar_tac
          obtain ⟨i4, hi4, hi4v⟩ := usize_sub_ok (x := alloc.vec.Vec.len chunks) (y := 1#usize)
            (by simp; omega)
          have hi4v' : i4.val = chunks.val.length - 1 := by simp at hi4v; omega
          obtain ⟨v, hv⟩ : ∃ v, chunks.val[i4.val]? = some v :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨i9, hi9, hi9v⟩ := usize_sub_ok (x := i3) (y := Slice.len b) (by scalar_tac)
          rw [hi4, bind_ok, vec_index_ok hv, bind_ok, bind_ok, hi9, bind_ok, spec_ok]
          intro hf
          have hf' : (alloc.vec.Vec.len v).val ≤ i9.val := by simpa using hf
          refine ⟨hpos', v, by rw [← hi4v']; exact hv, ?_⟩
          have := alloc.vec.Vec.len_val v
          scalar_tac
        · rw [spec_ok]; simp
      · rw [spec_ok]; simp
    · rw [spec_ok]; simp
  intro f hf
  refine spec_bind (Pₘ := fun ch1 : alloc.vec.Vec (alloc.vec.Vec T) =>
    ch1.val.length ≤ chunks.val.length + 1 ∧ 0 < ch1.val.length ∧
    (∀ (k : Nat) (x : alloc.vec.Vec T), chunks.val[k]? = some x → ch1.val[k]? = some x) ∧
    (∀ (k : Nat) (x : alloc.vec.Vec T), ch1.val[k]? = some x → k ≠ ch1.val.length - 1 →
      chunks.val[k]? = some x) ∧
    ∃ v : alloc.vec.Vec T, ch1.val[ch1.val.length - 1]? = some v ∧
      v.val.length + a.val.length + b.val.length ≤ Usize.max ∧
      v.val.length + a.val.length + b.val.length ≤ max 65536 (a.val.length + b.val.length)) ?_ ?_
  · split
    · rename_i hft
      obtain ⟨hpos, v, hv, hvl⟩ := hf hft
      rw [spec_ok]
      exact ⟨by omega, hpos, fun k x h => h, fun k x h _ => h, v, hv, by omega, by omega⟩
    · obtain ⟨ch, hch, hchv⟩ := spec_imp_exists
        (alloc.vec.Vec.push_spec chunks (alloc.vec.Vec.new T) hn)
      rw [hch, spec_ok]
      refine ⟨by simp [hchv], by simp [hchv], ?_, ?_, alloc.vec.Vec.new T, by simp [hchv], ?_,
        ?_⟩
      · intro k x h
        rw [hchv, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
        exact h
      · intro k x h hk
        rw [hchv] at h hk
        simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hk
        have hlt : k < chunks.val.length := by
          have := (List.getElem?_eq_some_iff.mp h).1
          simp only [List.length_append, List.length_singleton] at this
          omega
        rw [List.getElem?_append_left hlt] at h
        exact h
      · simp [alloc.vec.Vec.new]; omega
      · simp [alloc.vec.Vec.new]
  rintro ch1 ⟨hl1, hpos1, hext1, hold1, v, hv, hvl, hvc⟩
  have hln1 : (alloc.vec.Vec.len ch1).val = ch1.val.length := alloc.vec.Vec.len_val ch1
  obtain ⟨c, hc, hcv⟩ := usize_sub_ok (x := alloc.vec.Vec.len ch1) (y := 1#usize)
    (by simp; omega)
  have hcv' : c.val = ch1.val.length - 1 := by simp at hcv; omega
  have hv' : ch1.val[c.val]? = some v := by rw [hcv']; exact hv
  have hcl : c.val < ch1.val.length := by omega
  dsimp only
  rw [hc, bind_ok, vec_index_ok hv', bind_ok]
  have e : ch1 = alloc.vec.Vec.set ch1 c v := by
    apply vec_eq_of_val
    rw [alloc.vec.Vec.set_val_eq]
    refine (List.ext_getElem? fun j => ?_).symm
    rw [getElem?_set_eq _ hcl]
    split
    · rename_i h; rw [← h, hv']
    · rfl
  rw [e]
  refine spec_bind (put_loop0_spec a c ch1 v.val 0#usize v hcl (by simp) (by simp) (by omega)) ?_
  rintro ch2 ⟨w1, rfl, hw1⟩
  refine spec_bind (put_loop1_spec b c ch1 (v.val ++ a.val) 0#usize w1 hcl (by simp)
    (by simp [hw1]) (by simp; omega)) ?_
  rintro ch3 ⟨w2, rfl, hw2⟩
  obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok (x := Slice.len a) (y := Slice.len b) (by omega)
  rw [hi3, bind_ok, spec_ok]
  have hw2c : (alloc.vec.Vec.set ch1 c w2).val[c.val]? = some w2 := by
    rw [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_self hcl
  refine ⟨⟨?_, ?_, ⟨w2, hw2c, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro k x hk
    have hk1 := hext1 k x hk
    rw [alloc.vec.Vec.set_val_eq, getElem?_set_eq _ hcl]
    split
    · rename_i h
      subst h
      rw [hv'] at hk1
      cases hk1
      exact ⟨w2, rfl, a.val ++ b.val, by rw [hw2, List.append_assoc]⟩
    · exact ⟨x, hk1, List.prefix_refl _⟩
  · simp only [alloc.vec.Vec.set_val_eq, List.length_set]; omega
  · dsimp only; rw [hw2]; simp; omega
  · unfold spanOf
    dsimp only
    rw [hw2c]
    dsimp only
    rw [hw2, hi3v, List.append_assoc]
    simp
  · dsimp only; rw [hi3v]; omega
  · intro k w hk
    rw [alloc.vec.Vec.set_val_eq, getElem?_set_eq _ hcl] at hk
    split at hk
    · rename_i h
      subst h
      cases hk
      have hlen : w2.val.length = v.val.length + a.val.length + b.val.length := by
        rw [hw2]; simp; omega
      right
      omega
    · left
      exact hold1 k w hk (by rw [← hcv']; exact Ne.symm ‹_›)

/-- Chunks of at most `N` elements stay so after `put` of a range of at most `N` elements, when
`65536 ≤ N`. -/
theorem ChunksLe.put {N : Nat} {chunks : alloc.vec.Vec (alloc.vec.Vec T)} {a b : List T}
    {r : eval.heap.Span × alloc.vec.Vec (alloc.vec.Vec T)} (h : ChunksLe N chunks.val)
    (hr : ∀ (k : Nat) (w : alloc.vec.Vec T), r.2.val[k]? = some w →
      chunks.val[k]? = some w ∨ w.val.length ≤ max 65536 (a.length + b.length))
    (hab : a.length + b.length ≤ N) (hN : 65536 ≤ N) : ChunksLe N r.2.val := by
  intro w hw
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hw
  rcases hr k w hk with h1 | h1
  · exact h w (List.mem_of_getElem? h1)
  · omega

end Lemma.Bytes
