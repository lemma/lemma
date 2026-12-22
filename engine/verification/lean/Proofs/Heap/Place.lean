module
public import Proofs.Heap.ChunksPut
public import Proofs.Math.RationalsForms

/-! Placing a draft: `put` adds two slices to an array as one range, at the end of its last chunk
or in a new chunk (`put_spec`), and `Heap::place` makes the cell of a draft, which views to the
draft, in an extension of the heap with the same cells and index (`place_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link

/-! ## Extending one array of the heap -/

section Fields

variable {heap : eval.heap.Heap}

theorem heapExtends_ids {v : alloc.vec.Vec (alloc.vec.Vec Usize)} (h : ChunksExtend heap.ids.val v.val) :
    HeapExtends heap { heap with ids := v } :=
  ⟨List.prefix_refl _, h, chunksExtend_refl _, chunksExtend_refl _, chunksExtend_refl _,
    chunksExtend_refl _, chunksExtend_refl _, List.prefix_refl _⟩

theorem heapExtends_words {v : alloc.vec.Vec (alloc.vec.Vec U32)}
    (h : ChunksExtend heap.words.val v.val) : HeapExtends heap { heap with words := v } :=
  ⟨List.prefix_refl _, chunksExtend_refl _, h, chunksExtend_refl _, chunksExtend_refl _,
    chunksExtend_refl _, chunksExtend_refl _, List.prefix_refl _⟩

theorem heapExtends_dims {v : alloc.vec.Vec (alloc.vec.Vec (Usize × I64))}
    (h : ChunksExtend heap.dims.val v.val) : HeapExtends heap { heap with dims := v } :=
  ⟨List.prefix_refl _, chunksExtend_refl _, chunksExtend_refl _, h, chunksExtend_refl _,
    chunksExtend_refl _, chunksExtend_refl _, List.prefix_refl _⟩

theorem heapExtends_rows_ids {v : alloc.vec.Vec (alloc.vec.Vec eval.heap.Row)}
    {w : alloc.vec.Vec (alloc.vec.Vec Usize)} (h : ChunksExtend heap.rows.val v.val)
    (h' : ChunksExtend heap.ids.val w.val) : HeapExtends heap { heap with ids := w, rows := v } :=
  ⟨List.prefix_refl _, h', chunksExtend_refl _, chunksExtend_refl _, h,
    chunksExtend_refl _, chunksExtend_refl _, List.prefix_refl _⟩

theorem heapExtends_args {v : alloc.vec.Vec (alloc.vec.Vec eval.heap.Arg)}
    (h : ChunksExtend heap.args.val v.val) : HeapExtends heap { heap with args := v } :=
  ⟨List.prefix_refl _, chunksExtend_refl _, chunksExtend_refl _, chunksExtend_refl _,
    chunksExtend_refl _, h, chunksExtend_refl _, List.prefix_refl _⟩

theorem heapExtends_enclosings {v : alloc.vec.Vec (alloc.vec.Vec eval.heap.Enclosing)}
    (h : ChunksExtend heap.enclosings.val v.val) : HeapExtends heap { heap with enclosings := v } :=
  ⟨List.prefix_refl _, chunksExtend_refl _, chunksExtend_refl _, chunksExtend_refl _,
    chunksExtend_refl _, chunksExtend_refl _, h, List.prefix_refl _⟩

theorem heapExtends_types {v : alloc.vec.Vec ir.syntax.Ty} (h : heap.types.val <+: v.val) :
    HeapExtends heap { heap with types := v } :=
  ⟨List.prefix_refl _, chunksExtend_refl _, chunksExtend_refl _, chunksExtend_refl _,
    chunksExtend_refl _, chunksExtend_refl _, chunksExtend_refl _, h⟩

end Fields

theorem empty_slice_val {α : Type} : (Array.to_slice (Std.Array.empty α)).val = [] := rfl

theorem lift_ok {α : Type} (x : α) : Std.lift x = ok x := rfl

/-- Reusing an existing range has the same extension and content
guarantees as adding the sources at the end of the array. -/
theorem put_sources_spec (chunks : alloc.vec.Vec (alloc.vec.Vec Usize))
    (ss : Slice Usize) (room : chunks.val.length < Usize.max) :
    eval.heap.put_sources chunks ss ⦃ r => PutOk chunks.val ss.val [] r ⦄ := by
  rcases put_sources_cases chunks ss with ⟨_,span,shared,inside,order,len⟩ | ⟨_,copied⟩
  · rw [shared,spec_ok]
    exact ⟨chunksExtend_refl _,Nat.le_succ _,inside,by simpa using order,by simpa using len⟩
  · rw [copied]
    exact put_spec _ _ _ _ (by simp) room

/-! ## Placing a draft -/

/-- The limbs of a large number fit in one range. -/
def NumberFits : eval.heap.NumberDraft → Prop
  | .Small _ => True
  | .Large _ n d => n.val.length + d.val.length ≤ Usize.max

/-- The two slices of a requirement fit in one range. -/
def ReqFits : eval.heap.ReqDraft → Prop
  | .ScalePositive _ _ q => NumberFits q
  | _ => True

/-- The two slices of a draft that go into one range fit in it. -/
def DraftFits : eval.heap.Draft → Prop
  | .Num x => NumberFits x
  | .Amount x _ => NumberFits x
  | .Source _ r => ReqFits r
  | _ => True

/-- Every array gains at most one chunk, and the types at most one type. -/
def ArraysGrow (h h' : eval.heap.Heap) : Prop :=
  h'.ids.val.length ≤ h.ids.val.length + 1 ∧ h'.words.val.length ≤ h.words.val.length + 1 ∧
    h'.dims.val.length ≤ h.dims.val.length + 1 ∧ h'.rows.val.length ≤ h.rows.val.length + 1 ∧
    h'.args.val.length ≤ h.args.val.length + 1 ∧
    h'.enclosings.val.length ≤ h.enclosings.val.length + 1 ∧
    h'.types.val.length ≤ h.types.val.length + 1

/-- Room in every array for one more chunk, and in the types for one more type. -/
def ArraysRoom (h : eval.heap.Heap) : Prop :=
  h.ids.val.length < Usize.max ∧ h.words.val.length < Usize.max ∧ h.dims.val.length < Usize.max ∧
    h.rows.val.length < Usize.max ∧ h.args.val.length < Usize.max ∧
    h.enclosings.val.length < Usize.max ∧ h.types.val.length < Usize.max

theorem ChunksFew.room {h : eval.heap.Heap} (hf : ChunksFew h) (hr : h.cells.val.length < Usize.max) :
    ArraysRoom h := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hf
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem ChunksFew.grow {h h' : eval.heap.Heap} (hf : ChunksFew h) (hg : ArraysGrow h h')
    (hc : h'.cells.val.length = h.cells.val.length + 1) : ChunksFew h' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hf
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hg
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem put_number_spec (heap : eval.heap.Heap) (x : eval.heap.NumberDraft) (hx : NumberFits x)
    (hw : heap.words.val.length < Usize.max) :
    eval.heap.Heap.put_number heap x ⦃ r => ∃ v : alloc.vec.Vec (alloc.vec.Vec U32),
      r.2 = { heap with words := v } ∧ ChunksExtend heap.words.val v.val ∧
      v.val.length ≤ heap.words.val.length + 1 ∧ NumberDraftOf r.2 r.1 x ⦄ := by
  unfold eval.heap.Heap.put_number
  cases x with
  | Small s =>
    rw [spec_ok]
    exact ⟨heap.words, rfl, chunksExtend_refl _, by omega, rfl⟩
  | Large neg n d =>
    dsimp only
    refine spec_bind (put_spec _ heap.words n d hx hw) ?_
    rintro ⟨s, v⟩ ⟨hext, hl, hin, hof, hlen⟩
    dsimp only at hext hl hin hof hlen
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    have hn : (Slice.len n).val = n.val.length := Slice.len_val n
    refine ⟨v, rfl, hext, hl, rfl, hin, ?_, ?_, ?_⟩
    · rw [hn]; omega
    · rw [hof, hn, List.take_left]
    · rw [hof, hn, List.drop_left]

theorem put_measure_spec (heap : eval.heap.Heap) (m : eval.heap.MeasDraft)
    (hw : heap.dims.val.length < Usize.max) :
    eval.heap.Heap.put_measure heap m ⦃ r => ∃ v : alloc.vec.Vec (alloc.vec.Vec (Usize × I64)),
      r.2 = { heap with dims := v } ∧ ChunksExtend heap.dims.val v.val ∧
      v.val.length ≤ heap.dims.val.length + 1 ∧ MeasDraftOf r.2 r.1 m ⦄ := by
  unfold eval.heap.Heap.put_measure
  cases m with
  | Ratio =>
    rw [spec_ok]
    exact ⟨heap.dims, rfl, chunksExtend_refl _, by omega, trivial⟩
  | Dimension d =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_spec _ heap.dims d _ (by simp) hw) ?_
    rintro ⟨s, v⟩ ⟨hext, hl, hin, hof, hlen⟩
    dsimp only at hext hl hin hof hlen
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨v, rfl, hext, hl, hin, ?_⟩
    rw [hof, empty_slice_val, List.append_nil]

/-- The heap `h'` stores more than `h`: an extension with the same cells, index and indexes of the
tables with keys, and at most one more chunk of each array and one more type. -/
def StoreOk (h h' : eval.heap.Heap) : Prop :=
  HeapExtends h h' ∧ h'.cells = h.cells ∧ h'.index = h.index ∧ h'.lookups = h.lookups ∧
    h'.lookup_of = h.lookup_of ∧ ArraysGrow h h'

theorem storeOk_refl (h : eval.heap.Heap) : StoreOk h h :=
  ⟨heapExtends_refl h, rfl, rfl, rfl, rfl, by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega⟩

theorem storeOk_ids {heap : eval.heap.Heap} {v : alloc.vec.Vec (alloc.vec.Vec Usize)}
    (h : ChunksExtend heap.ids.val v.val) (hl : v.val.length ≤ heap.ids.val.length + 1) :
    StoreOk heap { heap with ids := v } :=
  ⟨heapExtends_ids h, rfl, rfl, rfl, rfl, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega⟩

theorem storeOk_words {heap : eval.heap.Heap} {v : alloc.vec.Vec (alloc.vec.Vec U32)}
    (h : ChunksExtend heap.words.val v.val) (hl : v.val.length ≤ heap.words.val.length + 1) :
    StoreOk heap { heap with words := v } :=
  ⟨heapExtends_words h, rfl, rfl, rfl, rfl, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega⟩

theorem storeOk_args {heap : eval.heap.Heap} {v : alloc.vec.Vec (alloc.vec.Vec eval.heap.Arg)}
    (h : ChunksExtend heap.args.val v.val) (hl : v.val.length ≤ heap.args.val.length + 1) :
    StoreOk heap { heap with args := v } :=
  ⟨heapExtends_args h, rfl, rfl, rfl, rfl, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega⟩

theorem storeOk_enclosings {heap : eval.heap.Heap}
    {v : alloc.vec.Vec (alloc.vec.Vec eval.heap.Enclosing)}
    (h : ChunksExtend heap.enclosings.val v.val)
    (hl : v.val.length ≤ heap.enclosings.val.length + 1) :
    StoreOk heap { heap with enclosings := v } :=
  ⟨heapExtends_enclosings h, rfl, rfl, rfl, rfl, by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega⟩

theorem storeOk_types {heap : eval.heap.Heap} {v : alloc.vec.Vec ir.syntax.Ty}
    (h : heap.types.val <+: v.val) (hl : v.val.length ≤ heap.types.val.length + 1) :
    StoreOk heap { heap with types := v } :=
  ⟨heapExtends_types h, rfl, rfl, rfl, rfl, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega⟩

theorem storeOk_rows_ids {heap : eval.heap.Heap} {v : alloc.vec.Vec (alloc.vec.Vec eval.heap.Row)}
    {w : alloc.vec.Vec (alloc.vec.Vec Usize)} (h : ChunksExtend heap.rows.val v.val)
    (hl : v.val.length ≤ heap.rows.val.length + 1) (h' : ChunksExtend heap.ids.val w.val)
    (hl' : w.val.length ≤ heap.ids.val.length + 1) :
    StoreOk heap { heap with ids := w, rows := v } :=
  ⟨heapExtends_rows_ids h h', rfl, rfl, rfl, rfl, by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega⟩

theorem storeOk_words_dims {heap : eval.heap.Heap} {v : alloc.vec.Vec (alloc.vec.Vec U32)}
    {w : alloc.vec.Vec (alloc.vec.Vec (Usize × I64))} (h : ChunksExtend heap.words.val v.val)
    (hl : v.val.length ≤ heap.words.val.length + 1) (h' : ChunksExtend heap.dims.val w.val)
    (hl' : w.val.length ≤ heap.dims.val.length + 1) :
    StoreOk heap { { heap with words := v } with dims := w } :=
  ⟨heapExtends_trans (heapExtends_words h) (heapExtends_dims h'), rfl, rfl, rfl, rfl, by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega⟩

/-- `put_req` stores the slices of a requirement, and gives the requirement that is the draft. -/
theorem put_req_spec (heap : eval.heap.Heap) (r : eval.heap.ReqDraft) (hr : ReqFits r)
    (hroom : ArraysRoom heap) :
    eval.heap.Heap.put_req heap r ⦃ q => StoreOk heap q.2 ∧ ReqDraftOf q.2 q.1 r ⦄ := by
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
    refine ⟨storeOk_types ⟨[t], hvv.symm⟩ (by rw [hvv]; simp), ?_⟩
    show v.val[i1.val]? = some t
    have : i1.val = heap.types.val.length := by rw [hi1v, hvl]; simp
    rw [this, hvv]
    simp
  | InsideDomain o vs | PrecisionEnough o vs | Stated o vs =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_spec _ heap.ids vs _ (by simp) hids) ?_
    rintro ⟨s, v⟩ ⟨hext, hl, hin, hof, -⟩
    dsimp only at hext hl hin hof
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨storeOk_ids hext hl, rfl, hin, ?_⟩
    rw [hof, empty_slice_val, List.append_nil]
  | Match vs =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_spec _ heap.ids vs _ (by simp) hids) ?_
    rintro ⟨s, v⟩ ⟨hext, hl, hin, hof, -⟩
    dsimp only at hext hl hin hof
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨storeOk_ids hext hl, hin, ?_⟩
    rw [hof, empty_slice_val, List.append_nil]
  | KeysDistinct a =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_spec _ heap.ids a _ (by simp) hids) ?_
    rintro ⟨s, v⟩ ⟨hext, hl, hin, hof, -⟩
    dsimp only at hext hl hin hof
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨storeOk_ids hext hl, hin, ?_⟩
    rw [hof, empty_slice_val, List.append_nil]
  | ScalePositive m u q =>
    dsimp only
    refine spec_bind (put_number_spec heap q hr hwords) ?_
    rintro ⟨n, h1⟩ ⟨v, hv, hext, hl, hnd⟩
    dsimp only at hv hnd
    subst hv
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨storeOk_words hext hl, rfl, rfl, hnd⟩
  | _ =>
    rw [spec_ok]
    exact ⟨storeOk_refl heap, by simp [ReqDraftOf]⟩

/-- What placing a draft gives: the heap stores more, and the cell views to the draft. -/
def PlaceOk (heap : eval.heap.Heap) (d : eval.heap.Draft) (r : eval.heap.Cell × eval.heap.Heap) :
    Prop :=
  StoreOk heap r.2 ∧ eval.heap.view r.2 r.1 = ok d

/-- `Heap::place` makes the cell of a draft. -/
theorem place_spec (heap : eval.heap.Heap) (d : eval.heap.Draft) (hfit : DraftFits d)
    (hroom : ArraysRoom heap) : eval.heap.Heap.place heap d ⦃ r => PlaceOk heap d r ⦄ := by
  have hroom' := hroom
  obtain ⟨hids, hwords, hdims, hrows, hargs, hencs, -⟩ := hroom'
  unfold eval.heap.Heap.place
  cases d with
  | Num x =>
    dsimp only
    refine spec_bind (put_number_spec heap x hfit hwords) ?_
    rintro ⟨n, h1⟩ ⟨v, hv, hext, hl, hnd⟩
    dsimp only at hv hnd
    subst hv
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨storeOk_words hext hl, (view_eq_ok_iff _ _ _).mpr hnd⟩
  | Amount x m =>
    dsimp only
    refine spec_bind (put_number_spec heap x hfit hwords) ?_
    rintro ⟨n, h1⟩ ⟨v, hv, hext, hl, hnd⟩
    dsimp only at hv hnd
    subst hv
    refine spec_bind (put_measure_spec _ m hdims) ?_
    rintro ⟨m1, h2⟩ ⟨w, hw, hext', hl', hmd⟩
    dsimp only at hw hmd
    subst hw
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨storeOk_words_dims hext hl hext' hl', (view_eq_ok_iff _ _ _).mpr
      ⟨numberDraftOf_extend (heapExtends_dims hext') hnd, hmd⟩⟩
  | Text w =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_spec _ heap.words w _ (by simp) hwords) ?_
    rintro ⟨s, v⟩ ⟨hext, hl, hin, hof, -⟩
    dsimp only at hext hl hin hof
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨storeOk_words hext hl, (view_eq_ok_iff _ _ _).mpr ⟨hin, ?_⟩⟩
    rw [hof, empty_slice_val, List.append_nil]
  | List ts =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_spec _ heap.ids ts _ (by simp) hids) ?_
    rintro ⟨s, v⟩ ⟨hext, hl, hin, hof, -⟩
    dsimp only at hext hl hin hof
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨storeOk_ids hext hl, (view_eq_ok_iff _ _ _).mpr ⟨hin, ?_⟩⟩
    rw [hof, empty_slice_val, List.append_nil]
  | Keyed rs vs =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_spec _ heap.rows rs _ (by simp) hrows) ?_
    rintro ⟨s, v⟩ ⟨hext, hl, hin, hof, -⟩
    dsimp only at hext hl hin hof
    refine spec_bind (Pₘ := fun x => x = Array.to_slice (Std.Array.empty Usize)) (by rw [lift_ok, spec_ok]) ?_
    rintro _ rfl
    refine spec_bind (put_spec _ heap.ids vs _ (by simp) hids) ?_
    rintro ⟨s', v'⟩ ⟨hext', hl', hin', hof', -⟩
    dsimp only at hext' hl' hin' hof'
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨storeOk_rows_ids hext hl hext' hl', (view_eq_ok_iff _ _ _).mpr ⟨hin, ?_, hin', ?_⟩⟩
    · rw [hof, empty_slice_val, List.append_nil]
    · rw [hof', empty_slice_val, List.append_nil]
  | Violation ss =>
    dsimp only
    refine spec_bind (put_sources_spec heap.ids ss hids) ?_
    rintro ⟨s, v⟩ ⟨hext, hl, hin, hof, -⟩
    dsimp only at hext hl hin hof
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨storeOk_ids hext hl, (view_eq_ok_iff _ _ _).mpr ⟨hin, ?_⟩⟩
    rw [hof, List.append_nil]
  | Instance d p args =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_spec _ heap.args args _ (by simp) hargs) ?_
    rintro ⟨s, v⟩ ⟨hext, hl, hin, hof, -⟩
    dsimp only at hext hl hin hof
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨storeOk_args hext hl, (view_eq_ok_iff _ _ _).mpr ⟨rfl, rfl, hin, ?_⟩⟩
    rw [hof, empty_slice_val, List.append_nil]
  | Subject p m en =>
    dsimp only
    rw [lift_ok, bind_ok]
    refine spec_bind (put_spec _ heap.enclosings en _ (by simp) hencs) ?_
    rintro ⟨s, v⟩ ⟨hext, hl, hin, hof, -⟩
    dsimp only at hext hl hin hof
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨storeOk_enclosings hext hl, (view_eq_ok_iff _ _ _).mpr ⟨rfl, rfl, hin, ?_⟩⟩
    rw [hof, empty_slice_val, List.append_nil]
  | Source s r =>
    dsimp only
    refine spec_bind (put_req_spec heap r hfit hroom) ?_
    rintro ⟨r1, h1⟩ ⟨hst, hrd⟩
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨hst, (view_eq_ok_iff _ _ _).mpr ⟨rfl, hrd⟩⟩
  | _ =>
    rw [spec_ok]
    exact ⟨storeOk_refl heap, (view_eq_ok_iff _ _ _).mpr (by simp [CellDraft])⟩

end Lemma.Link.HeapSpec
