module
public import Proofs.Heap.ChunksPut

/-! The chunks that `Heap::place` changes (`eval/heap.rs`): every array of the heap after `place`
has the chunks it had, each at its index, but for one that has at most `CHUNK = 65536` elements or
at most as many as a range of the new cell in that array (`place_chunks_spec`: `place_spec` with
the chunks, `ArraysStep`). The ranges of a cell in each array are those that `HeapSized` counts
(`idLens`, `wordLens`, `dimLens`, `rowLens`, `argLens`, `enclosingLens`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Bytes

open Lemma.Link Lemma.Link.HeapSpec

variable {T : Type}

/-- Every chunk of `new` is the chunk of `old` at its index, or has at most `65536` elements, or at
most `n` for an `n` of `ns`. -/
def ChunksStep (old new : List (alloc.vec.Vec T)) (ns : List Nat) : Prop :=
  ∀ (k : Nat) (w : alloc.vec.Vec T), new[k]? = some w →
    old[k]? = some w ∨ w.val.length ≤ 65536 ∨ ∃ n ∈ ns, w.val.length ≤ n

theorem chunksStep_refl (xs : List (alloc.vec.Vec T)) (ns : List Nat) : ChunksStep xs xs ns :=
  fun _ _ h => Or.inl h

/-- The chunks after `put` of `a` and `b` (`put_chunks_spec`), whose range is as long as `a` and
`b`. -/
theorem chunksStep_put {chunks : List (alloc.vec.Vec T)} {a b : List T}
    {r : eval.heap.Span × alloc.vec.Vec (alloc.vec.Vec T)}
    (hr : ∀ (k : Nat) (w : alloc.vec.Vec T), r.2.val[k]? = some w →
      chunks[k]? = some w ∨ w.val.length ≤ max 65536 (a.length + b.length))
    (hlen : r.1.len.val = a.length + b.length) : ChunksStep chunks r.2.val [r.1.len.val] := by
  intro k w hk
  rcases hr k w hk with h | h
  · exact Or.inl h
  · right
    by_cases h1 : w.val.length ≤ 65536
    · exact Or.inl h1
    · exact Or.inr ⟨r.1.len.val, List.mem_singleton_self _, by omega⟩

/-- Chunks of an array, each at most `65536` long or as long as a range of a cell, stay so when the
array takes a step for a new cell. -/
theorem ChunksStep.sized {old new : List (alloc.vec.Vec T)} {cells : List eval.heap.Cell}
    {lens : eval.heap.Cell → List Nat} {c : eval.heap.Cell} (hs : ChunksSized old cells lens)
    (h : ChunksStep old new (lens c)) : ChunksSized new (cells ++ [c]) lens := by
  intro w hw
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hw
  rcases h k w hk with h1 | h1 | ⟨n, hn, h1⟩
  · rcases hs w (List.mem_of_getElem? h1) with h2 | ⟨c', hc', n, hn, h2⟩
    · exact Or.inl h2
    · exact Or.inr ⟨c', List.mem_append_left _ hc', n, hn, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨c, List.mem_append_right _ (List.mem_singleton_self _), n, hn, h1⟩

/-- Every array of `h'` takes a step from that of `h` for the cell `c`: the chunks are kept, but
for one that has at most `65536` elements or as many as a range of `c` in that array. -/
def ArraysStep (h h' : eval.heap.Heap) (c : eval.heap.Cell) : Prop :=
  ChunksStep h.ids.val h'.ids.val (idLens c) ∧ ChunksStep h.words.val h'.words.val (wordLens c) ∧
    ChunksStep h.dims.val h'.dims.val (dimLens c) ∧ ChunksStep h.rows.val h'.rows.val (rowLens c) ∧
    ChunksStep h.args.val h'.args.val (argLens c) ∧
    ChunksStep h.enclosings.val h'.enclosings.val (enclosingLens c)

/-- The arrays of a heap, each sized, stay so when they take a step for a new cell. -/
theorem ArraysStep.sized {h h' : eval.heap.Heap} {c : eval.heap.Cell}
    (hs : ChunksSized h.ids.val h.cells.val idLens ∧ ChunksSized h.words.val h.cells.val wordLens ∧
      ChunksSized h.dims.val h.cells.val dimLens ∧ ChunksSized h.rows.val h.cells.val rowLens ∧
      ChunksSized h.args.val h.cells.val argLens ∧
      ChunksSized h.enclosings.val h.cells.val enclosingLens)
    (ha : ArraysStep h h' c) (hc : h'.cells.val = h.cells.val ++ [c]) :
    ChunksSized h'.ids.val h'.cells.val idLens ∧ ChunksSized h'.words.val h'.cells.val wordLens ∧
      ChunksSized h'.dims.val h'.cells.val dimLens ∧ ChunksSized h'.rows.val h'.cells.val rowLens ∧
      ChunksSized h'.args.val h'.cells.val argLens ∧
      ChunksSized h'.enclosings.val h'.cells.val enclosingLens := by
  rw [hc]
  exact ⟨ha.1.sized hs.1, ha.2.1.sized hs.2.1, ha.2.2.1.sized hs.2.2.1,
    ha.2.2.2.1.sized hs.2.2.2.1, ha.2.2.2.2.1.sized hs.2.2.2.2.1, ha.2.2.2.2.2.sized hs.2.2.2.2.2⟩

theorem put_number_chunks_spec (heap : eval.heap.Heap) (x : eval.heap.NumberDraft)
    (hx : NumberFits x) (hw : heap.words.val.length < Usize.max) :
    eval.heap.Heap.put_number heap x ⦃ r => ∃ v : alloc.vec.Vec (alloc.vec.Vec U32),
      r.2 = { heap with words := v } ∧ ChunksExtend heap.words.val v.val ∧
      v.val.length ≤ heap.words.val.length + 1 ∧ NumberDraftOf r.2 r.1 x ∧
      ChunksStep heap.words.val v.val (numberWordLens r.1) ⦄ := by
  unfold eval.heap.Heap.put_number
  cases x with
  | Small s =>
    rw [spec_ok]
    exact ⟨heap.words, rfl, chunksExtend_refl _, by omega, rfl, chunksStep_refl _ _⟩
  | Large neg n d =>
    dsimp only
    refine spec_bind (put_chunks_spec _ heap.words n d hx hw) ?_
    rintro ⟨s, v⟩ ⟨⟨hext, hl, hin, hof, hlen⟩, hch⟩
    dsimp only at hext hl hin hof hlen hch
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    have hn : (Slice.len n).val = n.val.length := Slice.len_val n
    refine ⟨v, rfl, hext, hl, ⟨rfl, hin, ?_, ?_, ?_⟩, ?_⟩
    · rw [hn]; omega
    · rw [hof, hn, List.take_left]
    · rw [hof, hn, List.drop_left]
    · exact chunksStep_put (r := (s, v)) hch hlen

theorem put_measure_chunks_spec (heap : eval.heap.Heap) (m : eval.heap.MeasDraft)
    (hw : heap.dims.val.length < Usize.max) :
    eval.heap.Heap.put_measure heap m ⦃ r => ∃ v : alloc.vec.Vec (alloc.vec.Vec (Usize × I64)),
      r.2 = { heap with dims := v } ∧ ChunksExtend heap.dims.val v.val ∧
      v.val.length ≤ heap.dims.val.length + 1 ∧ MeasDraftOf r.2 r.1 m ∧
      ChunksStep heap.dims.val v.val (measDimLens r.1) ⦄ := by
  unfold eval.heap.Heap.put_measure
  cases m with
  | Ratio =>
    rw [spec_ok]
    exact ⟨heap.dims, rfl, chunksExtend_refl _, by omega, trivial, chunksStep_refl _ _⟩
  | Dimension d =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_chunks_spec _ heap.dims d _ (by simp) hw) ?_
    rintro ⟨s, v⟩ ⟨⟨hext, hl, hin, hof, hlen⟩, hch⟩
    dsimp only at hext hl hin hof hlen hch
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨v, rfl, hext, hl, ⟨hin, ?_⟩, chunksStep_put (r := (s, v)) hch hlen⟩
    rw [hof, empty_slice_val, List.append_nil]

/-- `put_req` as `put_req_spec` says, and the ids and words take a step for the ranges of the
requirement, the other arrays kept. -/
theorem put_req_chunks_spec (heap : eval.heap.Heap) (r : eval.heap.ReqDraft) (hr : ReqFits r)
    (hroom : ArraysRoom heap) :
    eval.heap.Heap.put_req heap r ⦃ q => StoreOk heap q.2 ∧ ReqDraftOf q.2 q.1 r ∧
      ChunksStep heap.ids.val q.2.ids.val (reqIdLens q.1) ∧
      ChunksStep heap.words.val q.2.words.val (reqWordLens q.1) ∧
      q.2.dims = heap.dims ∧ q.2.rows = heap.rows ∧ q.2.args = heap.args ∧
      q.2.enclosings = heap.enclosings ⦄ := by
  obtain ⟨hids, hwords, -, -, -, -, htypes⟩ := hroom
  unfold eval.heap.Heap.put_req
  cases r with
  | Shape t =>
    dsimp only
    rw [copy_ty_ok, bind_ok]
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec heap.types t htypes)
    have hvl : (alloc.vec.Vec.len v).val = heap.types.val.length + 1 := by
      have e : (alloc.vec.Vec.len v).val = v.val.length := alloc.vec.Vec.len_val v
      rw [e, hvv]; simp
    obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := alloc.vec.Vec.len v) (y := 1#usize)
      (by rw [hvl]; simp)
    rw [hv, bind_ok, hi1, bind_ok, spec_ok]
    refine ⟨storeOk_types ⟨[t], hvv.symm⟩ (by rw [hvv]; simp), ?_, chunksStep_refl _ _,
      chunksStep_refl _ _, rfl, rfl, rfl, rfl⟩
    show v.val[i1.val]? = some t
    have : i1.val = heap.types.val.length := by rw [hi1v, hvl]; simp
    rw [this, hvv]
    simp
  | InsideDomain o vs | PrecisionEnough o vs | Stated o vs =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_chunks_spec _ heap.ids vs _ (by simp) hids) ?_
    rintro ⟨s, v⟩ ⟨⟨hext, hl, hin, hof, hlen⟩, hch⟩
    dsimp only at hext hl hin hof hlen hch
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨storeOk_ids hext hl, ⟨rfl, hin, ?_⟩, chunksStep_put (r := (s, v)) hch hlen,
      chunksStep_refl _ _, rfl, rfl, rfl, rfl⟩
    rw [hof, empty_slice_val, List.append_nil]
  | Match vs =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_chunks_spec _ heap.ids vs _ (by simp) hids) ?_
    rintro ⟨s, v⟩ ⟨⟨hext, hl, hin, hof, hlen⟩, hch⟩
    dsimp only at hext hl hin hof hlen hch
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨storeOk_ids hext hl, ⟨hin, ?_⟩, chunksStep_put (r := (s, v)) hch hlen,
      chunksStep_refl _ _, rfl, rfl, rfl, rfl⟩
    rw [hof, empty_slice_val, List.append_nil]
  | KeysDistinct a =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_chunks_spec _ heap.ids a _ (by simp) hids) ?_
    rintro ⟨s, v⟩ ⟨⟨hext, hl, hin, hof, hlen⟩, hch⟩
    dsimp only at hext hl hin hof hlen hch
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨storeOk_ids hext hl, ⟨hin, ?_⟩, chunksStep_put (r := (s, v)) hch hlen,
      chunksStep_refl _ _, rfl, rfl, rfl, rfl⟩
    rw [hof, empty_slice_val, List.append_nil]
  | ScalePositive m u q =>
    dsimp only
    refine spec_bind (put_number_chunks_spec heap q hr hwords) ?_
    rintro ⟨n, h1⟩ ⟨v, hv, hext, hl, hnd, hch⟩
    dsimp only at hv hnd hch
    subst hv
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨storeOk_words hext hl, ⟨rfl, rfl, hnd⟩, chunksStep_refl _ _, hch, rfl, rfl, rfl, rfl⟩
  | _ =>
    rw [spec_ok]
    exact ⟨storeOk_refl heap, by simp [ReqDraftOf], chunksStep_refl _ _, chunksStep_refl _ _,
      rfl, rfl, rfl, rfl⟩

/-- `Heap::place` as `place_spec` says, and the arrays take a step for the new cell. -/
theorem place_chunks_spec (heap : eval.heap.Heap) (d : eval.heap.Draft) (hfit : DraftFits d)
    (hroom : ArraysRoom heap) :
    eval.heap.Heap.place heap d ⦃ r => PlaceOk heap d r ∧ ArraysStep heap r.2 r.1 ⦄ := by
  have hroom' := hroom
  obtain ⟨hids, hwords, hdims, hrows, hargs, hencs, -⟩ := hroom'
  have R := chunksStep_refl (T := Usize)
  have RW := chunksStep_refl (T := U32)
  have RD := chunksStep_refl (T := Usize × I64)
  have RR := chunksStep_refl (T := eval.heap.Row)
  have RA := chunksStep_refl (T := eval.heap.Arg)
  have RE := chunksStep_refl (T := eval.heap.Enclosing)
  unfold eval.heap.Heap.place
  cases d with
  | Num x =>
    dsimp only
    refine spec_bind (put_number_chunks_spec heap x hfit hwords) ?_
    rintro ⟨n, h1⟩ ⟨v, hv, hext, hl, hnd, hch⟩
    dsimp only at hv hnd hch
    subst hv
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨⟨storeOk_words hext hl, (view_eq_ok_iff _ _ _).mpr hnd⟩,
      R _ _, hch, RD _ _, RR _ _, RA _ _, RE _ _⟩
  | Amount x m =>
    dsimp only
    refine spec_bind (put_number_chunks_spec heap x hfit hwords) ?_
    rintro ⟨n, h1⟩ ⟨v, hv, hext, hl, hnd, hch⟩
    dsimp only at hv hnd hch
    subst hv
    refine spec_bind (put_measure_chunks_spec _ m hdims) ?_
    rintro ⟨m1, h2⟩ ⟨w, hw, hext', hl', hmd, hch'⟩
    dsimp only at hw hmd hch'
    subst hw
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨⟨storeOk_words_dims hext hl hext' hl', (view_eq_ok_iff _ _ _).mpr
      ⟨numberDraftOf_extend (heapExtends_dims hext') hnd, hmd⟩⟩,
      R _ _, hch, hch', RR _ _, RA _ _, RE _ _⟩
  | Radical _ d | Pair _ d =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_chunks_spec _ heap.dims d _ (by simp) hdims) ?_
    rintro ⟨s, v⟩ ⟨⟨hext, hl, hin, hof, hlen⟩, hch⟩
    dsimp only at hext hl hin hof hlen hch
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨⟨storeOk_words_dims (heap := heap) (chunksExtend_refl _) (by omega) hext hl, (view_eq_ok_iff _ _ _).mpr ⟨rfl, hin, ?_⟩⟩,
      R _ _, RW _ _, chunksStep_put (r := (s, v)) hch hlen, RR _ _, RA _ _, RE _ _⟩
    rw [hof, empty_slice_val, List.append_nil]
  | Text w =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_chunks_spec _ heap.words w _ (by simp) hwords) ?_
    rintro ⟨s, v⟩ ⟨⟨hext, hl, hin, hof, hlen⟩, hch⟩
    dsimp only at hext hl hin hof hlen hch
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨⟨storeOk_words hext hl, (view_eq_ok_iff _ _ _).mpr ⟨hin, ?_⟩⟩,
      R _ _, chunksStep_put (r := (s, v)) hch hlen, RD _ _, RR _ _, RA _ _, RE _ _⟩
    rw [hof, empty_slice_val, List.append_nil]
  | List ts =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_chunks_spec _ heap.ids ts _ (by simp) hids) ?_
    rintro ⟨s, v⟩ ⟨⟨hext, hl, hin, hof, hlen⟩, hch⟩
    dsimp only at hext hl hin hof hlen hch
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨⟨storeOk_ids hext hl, (view_eq_ok_iff _ _ _).mpr ⟨hin, ?_⟩⟩,
      chunksStep_put (r := (s, v)) hch hlen, RW _ _, RD _ _, RR _ _, RA _ _, RE _ _⟩
    rw [hof, empty_slice_val, List.append_nil]
  | Keyed rs vs =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_chunks_spec _ heap.rows rs _ (by simp) hrows) ?_
    rintro ⟨s, v⟩ ⟨⟨hext, hl, hin, hof, hlen⟩, hch⟩
    dsimp only at hext hl hin hof hlen hch
    refine spec_bind (Pₘ := fun x => x = Array.to_slice (Std.Array.empty Usize))
      (by rw [lift_ok, spec_ok]) ?_
    rintro _ rfl
    refine spec_bind (put_chunks_spec _ heap.ids vs _ (by simp) hids) ?_
    rintro ⟨s', v'⟩ ⟨⟨hext', hl', hin', hof', hlen'⟩, hch'⟩
    dsimp only at hext' hl' hin' hof' hlen' hch'
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨⟨storeOk_rows_ids hext hl hext' hl', (view_eq_ok_iff _ _ _).mpr ⟨hin, ?_, hin', ?_⟩⟩,
      chunksStep_put (r := (s', v')) hch' hlen', RW _ _, RD _ _,
      chunksStep_put (r := (s, v)) hch hlen, RA _ _, RE _ _⟩
    · rw [hof, empty_slice_val, List.append_nil]
    · rw [hof', empty_slice_val, List.append_nil]
  | Violation ss =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_chunks_spec _ heap.ids ss _ (by simp) hids) ?_
    rintro ⟨s, v⟩ ⟨⟨hext, hl, hin, hof, hlen⟩, hch⟩
    dsimp only at hext hl hin hof hlen hch
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨⟨storeOk_ids hext hl, (view_eq_ok_iff _ _ _).mpr ⟨hin, ?_⟩⟩,
      chunksStep_put (r := (s, v)) hch hlen, RW _ _, RD _ _, RR _ _, RA _ _, RE _ _⟩
    rw [hof, empty_slice_val, List.append_nil]
  | Instance d p args =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_chunks_spec _ heap.args args _ (by simp) hargs) ?_
    rintro ⟨s, v⟩ ⟨⟨hext, hl, hin, hof, hlen⟩, hch⟩
    dsimp only at hext hl hin hof hlen hch
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨⟨storeOk_args hext hl, (view_eq_ok_iff _ _ _).mpr ⟨rfl, rfl, hin, ?_⟩⟩,
      R _ _, RW _ _, RD _ _, RR _ _, chunksStep_put (r := (s, v)) hch hlen, RE _ _⟩
    rw [hof, empty_slice_val, List.append_nil]
  | Subject p m en =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_chunks_spec _ heap.enclosings en _ (by simp) hencs) ?_
    rintro ⟨s, v⟩ ⟨⟨hext, hl, hin, hof, hlen⟩, hch⟩
    dsimp only at hext hl hin hof hlen hch
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨⟨storeOk_enclosings hext hl, (view_eq_ok_iff _ _ _).mpr ⟨rfl, rfl, hin, ?_⟩⟩,
      R _ _, RW _ _, RD _ _, RR _ _, RA _ _, chunksStep_put (r := (s, v)) hch hlen⟩
    rw [hof, empty_slice_val, List.append_nil]
  | Source s r =>
    dsimp only
    refine spec_bind (put_req_chunks_spec heap r hfit hroom) ?_
    rintro ⟨r1, h1⟩ ⟨hst, hrd, hci, hcw, hd, hr, ha, he⟩
    dsimp only at hci hcw hd hr ha he
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨⟨hst, (view_eq_ok_iff _ _ _).mpr ⟨rfl, hrd⟩⟩, hci, hcw, ?_, ?_, ?_, ?_⟩
    · rw [hd]; exact RD _ _
    · rw [hr]; exact RR _ _
    · rw [ha]; exact RA _ _
    · rw [he]; exact RE _ _
  | _ =>
    rw [spec_ok]
    exact ⟨⟨storeOk_refl heap, (view_eq_ok_iff _ _ _).mpr (by simp [CellDraft])⟩,
      R _ _, RW _ _, RD _ _, RR _ _, RA _ _, RE _ _⟩

end Lemma.Bytes
