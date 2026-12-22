module
public import Proofs.Heap.Copy
public import Proofs.Heap.SourceSpan
public import Proofs.Heap.SlotsGrow
public import Specification.Ir.ChunkStorage

/-! The two slices form one contiguous range. A large range can
occupy an entire chunk. An empty tail can receive it without adding
another header. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link

/-! ## `put` -/

section Put

variable {T : Type}

theorem vec_set_set (v : alloc.vec.Vec T) (i : Usize) (x y : T) :
    alloc.vec.Vec.set (alloc.vec.Vec.set v i x) i y = alloc.vec.Vec.set v i y :=
  vec_eq_of_val (by simp [List.set_set])

theorem put_loop0_spec (a : Slice T) (c : Usize) (chunks : alloc.vec.Vec (alloc.vec.Vec T))
    (base : List T) (i : Usize) (w : alloc.vec.Vec T) (hc : c.val < chunks.val.length)
    (hi : i.val ≤ a.val.length) (hw : w.val = base ++ a.val.take i.val)
    (hroom : base.length + a.val.length ≤ Usize.max) :
    eval.heap.put_loop0 (alloc.vec.Vec.set chunks c w) a c i ⦃ ch =>
      ∃ w' : alloc.vec.Vec T, ch = alloc.vec.Vec.set chunks c w' ∧ w'.val = base ++ a.val ⦄ := by
  unfold eval.heap.put_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec (alloc.vec.Vec T) × Usize => a.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.val.length ∧ ∃ w : alloc.vec.Vec T,
      q.1 = alloc.vec.Vec.set chunks c w ∧ w.val = base ++ a.val.take q.2.val)
  · rintro ⟨ch, j⟩ ⟨hj, w, hch, hw⟩
    dsimp only at hj hch hw ⊢
    subst hch
    unfold eval.heap.put_loop0.body
    have hlen := Slice.len_val a
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < a.val.length := by scalar_tac
      have hcw : (alloc.vec.Vec.set chunks c w).val[c.val]? = some w := by
        rw [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_self hc
      have hwl : w.val.length < Usize.max := by rw [hw]; simp; omega
      obtain ⟨w1, hw1, hw1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec w a.val[j.val] hwl)
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      have hj1v' : j1.val = j.val + 1 := by simpa using hj1v
      simp only [vec_index_mut_ok hcw, bind_ok, slice_index_ok (List.getElem?_eq_getElem hlt'),
        hj1]
      show (do
          let v1 ← alloc.vec.Vec.push w a.val[j.val]
          ok (cont (alloc.vec.Vec.set (alloc.vec.Vec.set chunks c w) c v1, j1))) ⦃ _ ⦄
      rw [hw1, bind_ok, spec_ok]
      dsimp only
      refine ⟨⟨by omega, w1, vec_set_set _ _ _ _, ?_⟩, by omega⟩
      rw [hw1v, hw, hj1v', List.take_add_one, List.getElem?_eq_getElem hlt']
      simp
    · simp only [spec_ok]
      have : j.val = a.val.length := by scalar_tac
      exact ⟨w, rfl, by rw [hw, this, List.take_length]⟩
  · exact ⟨hi, w, rfl, hw⟩

theorem put_loop1_spec (b : Slice T) (c : Usize) (chunks : alloc.vec.Vec (alloc.vec.Vec T))
    (base : List T) (i : Usize) (w : alloc.vec.Vec T) (hc : c.val < chunks.val.length)
    (hi : i.val ≤ b.val.length) (hw : w.val = base ++ b.val.take i.val)
    (hroom : base.length + b.val.length ≤ Usize.max) :
    eval.heap.put_loop1 (alloc.vec.Vec.set chunks c w) b c i ⦃ ch =>
      ∃ w' : alloc.vec.Vec T, ch = alloc.vec.Vec.set chunks c w' ∧ w'.val = base ++ b.val ⦄ := by
  unfold eval.heap.put_loop1
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec (alloc.vec.Vec T) × Usize => b.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ b.val.length ∧ ∃ w : alloc.vec.Vec T,
      q.1 = alloc.vec.Vec.set chunks c w ∧ w.val = base ++ b.val.take q.2.val)
  · rintro ⟨ch, j⟩ ⟨hj, w, hch, hw⟩
    dsimp only at hj hch hw ⊢
    subst hch
    unfold eval.heap.put_loop1.body
    have hlen := Slice.len_val b
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < b.val.length := by scalar_tac
      have hcw : (alloc.vec.Vec.set chunks c w).val[c.val]? = some w := by
        rw [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_self hc
      have hwl : w.val.length < Usize.max := by rw [hw]; simp; omega
      obtain ⟨w1, hw1, hw1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec w b.val[j.val] hwl)
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      have hj1v' : j1.val = j.val + 1 := by simpa using hj1v
      simp only [vec_index_mut_ok hcw, bind_ok, slice_index_ok (List.getElem?_eq_getElem hlt'),
        hj1]
      show (do
          let v1 ← alloc.vec.Vec.push w b.val[j.val]
          ok (cont (alloc.vec.Vec.set (alloc.vec.Vec.set chunks c w) c v1, j1))) ⦃ _ ⦄
      rw [hw1, bind_ok, spec_ok]
      dsimp only
      refine ⟨⟨by omega, w1, vec_set_set _ _ _ _, ?_⟩, by omega⟩
      rw [hw1v, hw, hj1v', List.take_add_one, List.getElem?_eq_getElem hlt']
      simp
    · simp only [spec_ok]
      have : j.val = b.val.length := by scalar_tac
      exact ⟨w, rfl, by rw [hw, this, List.take_length]⟩
  · exact ⟨hi, w, rfl, hw⟩

theorem chunk_val : eval.heap.CHUNK.val = 65536 := by unfold eval.heap.CHUNK; rfl

theorem chunk_le_max : 65536 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

/-- What `put` of `a` and `b` into `chunks` gives: an extension with at most one more chunk, and a
range in it of the elements of `a` and then `b`. -/
def PutOk (chunks : List (alloc.vec.Vec T)) (a b : List T)
    (r : eval.heap.Span × alloc.vec.Vec (alloc.vec.Vec T)) : Prop :=
  ChunksExtend chunks r.2.val ∧ r.2.val.length ≤ chunks.length + 1 ∧ SpanIn r.2.val r.1 ∧
    spanOf r.2.val r.1 = a ++ b ∧ r.1.len.val = a.length + b.length


/-- A successful tail test is exactly the room needed for this range.
A full or missing tail requires a new chunk. -/
theorem fits_tail_spec (chunks : Slice (alloc.vec.Vec T)) (count : Usize) :
    eval.heap.fits_tail chunks count ⦃ r => r = true ↔
      ∃ last, chunks.val[chunks.val.length - 1]? = some last ∧
        Execution.fitsTail last.val.length count.val ⦄ := by
  unfold eval.heap.fits_tail
  by_cases empty : chunks.len = 0#usize
  · have length : chunks.val.length = 0 := by simpa [UScalar.eq_equiv] using empty
    simp [empty,List.length_eq_zero_iff.mp length]
  have pos : 0 < chunks.val.length := by scalar_tac
  obtain ⟨index,dec,eq⟩ := usize_sub_ok (x := chunks.len) (y := 1#usize) (by scalar_tac)
  have last : index.val = chunks.val.length - 1 := by scalar_tac
  have inside : index.val < chunks.val.length := by omega
  have read : Slice.index_usize chunks index = ok chunks.val[index.val] :=
    slice_index_ok (List.getElem?_eq_getElem inside)
  simp only [empty,ite_false,dec,read,bind_ok,← last,List.getElem?_eq_getElem inside,
    Option.some.injEq,Execution.fitsTail]
  have bound := chunk_val
  split
  · rw [spec_ok]; simp [-List.length_eq_zero_iff]; scalar_tac
  · split
    · step as ⟨room,roomEq⟩
      simp [-List.length_eq_zero_iff]
      scalar_tac
    · rw [spec_ok]; simp [-List.length_eq_zero_iff]; scalar_tac

end Put

end Lemma.Link.HeapSpec

namespace Lemma.Bytes

open Lemma.Link Lemma.Link.HeapSpec

variable {T : Type}

/-- `put` as `put_spec` says, and every chunk of the result is a chunk that was there at its index
or has at most `max 65536 (|a| + |b|)` elements. -/
theorem put_chunks_spec (inst : core.marker.Copy T) (chunks : alloc.vec.Vec (alloc.vec.Vec T))
    (a b : Slice T) (hab : a.val.length + b.val.length ≤ Usize.max)
    (hn : chunks.val.length < Usize.max) :
    eval.heap.put inst chunks a b ⦃ r => PutOk chunks.val a.val b.val r ∧
      ∀ (k : Nat) (w : alloc.vec.Vec T), r.2.val[k]? = some w →
        chunks.val[k]? = some w ∨ w.val.length ≤ max 65536 (a.val.length + b.val.length) ⦄ := by
  unfold eval.heap.put
  have hCm := chunk_le_max
  obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok (x := Slice.len a) (y := Slice.len b) (by simpa using hab)
  have count : i3.val = a.val.length + b.val.length := by simpa using hi3v
  simp only [hi3,bind_ok]
  refine spec_bind (fits_tail_spec _ _) ?_
  intro f hf
  rw [deref_val] at hf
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
      obtain ⟨v,hv,hvl⟩ := hf.mp hft
      have hpos := (List.getElem?_eq_some_iff.mp hv).1
      unfold Ir.Execution.fitsTail at hvl
      rw [spec_ok]
      exact ⟨by omega, by omega, fun k x h => h, fun k x h _ => h, v, hv, by omega, by omega⟩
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
  rw [spec_ok]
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

end Lemma.Bytes


namespace Lemma.Link.HeapSpec

variable {T : Type}

/-- `put` adds `a` and `b` as one range. -/
theorem put_spec (inst : core.marker.Copy T) (chunks : alloc.vec.Vec (alloc.vec.Vec T))
    (a b : Slice T) (hab : a.val.length + b.val.length ≤ Usize.max)
    (hn : chunks.val.length < Usize.max) :
    eval.heap.put inst chunks a b ⦃ r => PutOk chunks.val a.val b.val r ⦄ := by
  exact spec_mono (Lemma.Bytes.put_chunks_spec inst chunks a b hab hn) (fun _ result => result.1)

end Lemma.Link.HeapSpec
