module
public import Proofs.Steps.ListsElement
public import Proofs.Steps.GivenAccess
public import Proofs.Heap.Complete

/-! The lazy list rules intern the frame and the thunk of an element when they
read it. The elements that an earlier read reached are in the heap already (the places of the memo
are represented in the heap), and `Heap::intern` of a draft that a cell of the heap is finds it and
adds no cell: `intern_found`, `frame_extend_found`, `element_place_found`, `element_found`. The
versions that do not know the cell is there are `element_spec` (`ListsElement`) and
`element_place_spec` (at most one cell more). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Lists

open Lemma.Ir

/-- `Heap::intern` of a draft that a cell of the heap is: the heap is unchanged, and the cell at the
id is the draft. -/
theorem intern_found {nodes : List ir.program.Node} (heap : eval.heap.Heap) (d : eval.heap.Draft)
    (hwf : WfHeap nodes heap)
    (hmem : ∃ (j : Nat) (c : eval.heap.Cell), heap.cells.val[j]? = some c ∧
      eval.heap.view heap c = ok d) :
    eval.heap.Heap.intern heap d ⦃ r => r.2 = heap ∧
      ∃ c, heap.cells.val[r.1.val]? = some c ∧ eval.heap.view heap c = ok d ⦄ := by
  unfold eval.heap.Heap.intern
  refine spec_bind (find_spec heap d hwf.inv.index) ?_
  intro o ho
  cases o with
  | none =>
    obtain ⟨j, c, hc, hv⟩ := hmem
    exact absurd hv (ho j c hc)
  | some id =>
    simp only [spec_ok]
    exact ⟨by trivial, ho⟩

/-- A cell of a well formed heap that stands for a frame is a draft of the heap that stands for
it, with parts below the cells. -/
theorem frame_cell_draft {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) {f : Nat} {Φ : Frame} (h : FrameRep nodes heap f Φ) :
    ∃ c d, heap.cells.val[f]? = some c ∧ eval.heap.view heap c = ok d ∧
      FrameDraftRep nodes heap d Φ ∧ ∀ x ∈ draftParts d, x < heap.cells.val.length := by
  obtain ⟨c, hc⟩ : ∃ c, heap.cells.val[f]? = some c :=
    ⟨_, List.getElem?_eq_getElem (Lemma.Link.FrameRep.lt h)⟩
  obtain ⟨d, hv⟩ := hwf.inv.index.view hc
  refine ⟨c, d, hc, hv, (frameRep_iff_view hc hv).mp h, fun x hx => ?_⟩
  rw [← cellParts_view hv] at hx
  have := hwf.inv.below f c hc x hx
  have := Lemma.Link.FrameRep.lt h
  omega

/-- `frame_extend` when the heap has the frame that it makes: the heap is unchanged. -/
theorem frame_extend_found {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (frame operator thunk j : Usize) (Φ : Frame) (op : Expr) (t : Ir.Thunk) (jl : Nat)
    (hwf : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hΦ : FrameRep nodes heap frame.val Φ) (hop : ExprRep nodes operator.val op)
    (ht : ThunkRep nodes heap thunk.val t) (hj : WordRep j jl)
    (hex : ∃ f0, FrameRep nodes heap f0 (Φ.extend op t jl)) :
    eval.cells.frame_extend heap frame operator thunk j ⦃ r =>
      r.2 = heap ∧ FrameRep nodes heap r.1.val (Φ.extend op t jl) ⦄ := by
  obtain ⟨I, bl, ol⟩ := Φ
  obtain ⟨c1, d1, hc1, hv1, hd1, -⟩ := frame_cell_draft hwf hΦ
  have hi : ∃ i o, eval.cells.frame_instance heap frame = ok i ∧
      eval.cells.frame_owner heap frame = ok o ∧ InstanceRep nodes heap i.val I ∧
      OptNatRep o ol := by
    have hd := (view_eq_ok_iff _ _ _).mp hv1
    cases bl with
    | nil =>
      cases d1 <;> simp only [FrameDraftRep] at hd1
      rename_i i o
      cases c1 <;> simp only [CellDraft] at hd
      rw [hd.1, hd.2] at hc1
      refine ⟨i, o, given_frame_root_instance heap frame i o hc1, ?_, hd1.1, hd1.2⟩
      unfold eval.cells.frame_owner
      rw [given_index_cell heap frame _ hc1, bind_ok]
    | cons x bl =>
      obtain ⟨⟨_, _⟩, _⟩ := x
      cases d1 <;> simp only [FrameDraftRep] at hd1
      rename_i i o b p
      cases c1 <;> simp only [CellDraft] at hd
      rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2] at hc1
      refine ⟨i, o, given_frame_instance heap frame i o b p hc1, ?_, hd1.1, hd1.2.1⟩
      unfold eval.cells.frame_owner
      rw [given_index_cell heap frame _ hc1, bind_ok]
  obtain ⟨i, o, hfi, hfo, hI, ho⟩ := hi
  let d : eval.heap.Draft := .Frame i o { thunk, position := j, operator } frame
  have hdr : FrameDraftRep nodes heap d (Frame.extend (.mk I bl ol) op t jl) :=
    ⟨hI, ho, ht, hj, hop, hΦ⟩
  have hp : ∀ x ∈ draftParts d, x < heap.cells.val.length := by
    intro x hx
    simp only [d, draftParts, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Lemma.Link.InstanceRep.lt hI
    · exact Lemma.Link.ThunkRep.lt ht
    · exact Lemma.Link.FrameRep.lt hΦ
  have hmem : ∃ (j : Nat) (c : eval.heap.Cell), heap.cells.val[j]? = some c ∧
      eval.heap.view heap c = ok d := by
    obtain ⟨f0, hf0⟩ := hex
    obtain ⟨c0, d0, hc0, hv0, hd0, hp0⟩ := frame_cell_draft hwf hf0
    have e := (hwf.inv.uniqBelow (heapExtends_refl heap)).frame_draft
      (fun _ => hprog.2.1) hp0 hp hd0 hdr
    exact ⟨f0, c0, hc0, by rw [hv0, e]⟩
  unfold eval.cells.frame_extend eval.cells.frame_parts
  simp only [hfi,hfo,bind_ok,uncurry]
  apply spec_mono (intern_found heap d hwf hmem)
  rintro r ⟨hr2, c, hc, hv⟩
  exact ⟨hr2, (frameRep_iff_view hc hv).mpr hdr⟩

/-- The place of an expression in the frame of an element, when it is made: at most one new cell. -/
theorem element_place_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (operator frame thunk j expr : Usize) (Φ : Frame) (op : Expr) (t : Ir.Thunk) (jl : Nat)
    (e : Expr) (hwf : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hΦ : FrameRep nodes heap frame.val Φ) (hop : ExprRep nodes operator.val op)
    (ht : ThunkRep nodes heap thunk.val t) (hj : WordRep j jl)
    (he : ExprRep nodes expr.val e) :
    eval.reads.element_place heap operator frame thunk j expr ⦃ r =>
      Grew nodes heap r.2 1 ∧ PlaceRep nodes r.2 r.1 ⟨Φ.extend op t jl, e⟩ ⦄ := by
  unfold eval.reads.element_place
  have hfe := frame_extend_spec heap frame operator thunk j Φ op t jl hwf hprog hroom hΦ hop ht hj
  step with hfe as ⟨f, h2, hg, hfr⟩
  exact ⟨hg, hfr, he⟩

/-- The place of an expression in the frame of an element, when the heap has the frame: the heap is
unchanged. -/
theorem element_place_found {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (operator frame thunk j expr : Usize) (Φ : Frame) (op : Expr) (t : Ir.Thunk) (jl : Nat)
    (e : Expr) (hwf : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hΦ : FrameRep nodes heap frame.val Φ) (hop : ExprRep nodes operator.val op)
    (ht : ThunkRep nodes heap thunk.val t) (hj : WordRep j jl)
    (he : ExprRep nodes expr.val e)
    (hex : ∃ f0, FrameRep nodes heap f0 (Φ.extend op t jl)) :
    eval.reads.element_place heap operator frame thunk j expr ⦃ r =>
      r.2 = heap ∧ PlaceRep nodes heap r.1 ⟨Φ.extend op t jl, e⟩ ⦄ := by
  unfold eval.reads.element_place
  have hfe := frame_extend_found heap frame operator thunk j Φ op t jl hwf hprog hΦ hop ht hj hex
  step with hfe as ⟨f, h2, hr2, hfr⟩
  subst hr2
  exact ⟨rfl, hfr, he⟩

/-- The thunk of the element `k` when the heap has a thunk that stands for it: the heap is
unchanged. -/
theorem element_found {nodes : List ir.program.Node} (heap : eval.heap.Heap) (value k : Usize)
    (x : Value) (ts : List Ir.Thunk) (hwf : WfHeap nodes heap)
    (hx : ValueRep nodes heap value.val x) (hts : x.asList? = some ts)
    (hk : k.val < ts.length) (hex : ∃ t0, ThunkRep nodes heap t0 ts[k.val]) :
    eval.cells.element heap value k ⦃ r =>
      r.2 = heap ∧ ThunkRep nodes heap r.1.val ts[k.val] ⦄ := by
  cases hx with
  | bool => simp [Value.asList?] at hts
  | num => simp [Value.asList?] at hts
  | amt => simp [Value.asList?] at hts
  | text => simp [Value.asList?] at hts
  | range => simp [Value.asList?] at hts
  | inst => simp [Value.asList?] at hts
  | @list _ s ts' h hs ht =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    rw [element_eq]
    rw [given_index_cell heap value _ h, bind_ok]
    have hl := ht.length_eq
    simp only [spanIds, List.length_map, spanOf_length hs] at hl
    have hlk : k < s.len := by
      show k.val < s.len.val
      omega
    simp only [massert, hlk, ↓reduceIte, bind_ok]
    have hsl : heap.ids_of s = ok (spanSlice heap.ids.val s) :=
      (ids_of_eq_ok_iff heap s _).mpr ⟨hs, spanSlice_val _ _⟩
    have hlt : k.val < (spanOf heap.ids.val s).length := by rw [spanOf_length hs]; omega
    rw [hsl, bind_ok, HeapSpec.slice_index_ok (x := (spanOf heap.ids.val s)[k.val])
      (by rw [spanSlice_val]; exact List.getElem?_eq_getElem hlt), bind_ok, spec_ok]
    refine ⟨rfl, ?_⟩
    have := (List.forall₂_iff_get.mp ht).2 k.val (by simpa [spanIds] using hlt) (by omega)
    simpa [spanIds] using this
  | @keyed _ s v rl h hs hv hr =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    rw [element_eq]
    rw [given_index_cell heap value _ h, bind_ok]
    have hl := rowsRep_length _ rl hr
    have hk' : k.val < rl.length := by simpa using hk
    have hlt : k.val < (spanOf heap.rows.val s).length := by omega
    have hlk : k < s.len := by
      show k.val < s.len.val
      rw [← spanOf_length hs]; exact hlt
    simp only [massert, hlk, ↓reduceIte, bind_ok]
    have hsl : heap.rows_of s = ok (spanSlice heap.rows.val s) :=
      (rows_of_eq_ok_iff heap s _).mpr ⟨hs, spanSlice_val _ _⟩
    rw [hsl, bind_ok, HeapSpec.slice_index_ok (x := (spanOf heap.rows.val s)[k.val])
      (by rw [spanSlice_val]; exact List.getElem?_eq_getElem hlt), bind_ok]
    generalize hrow : (spanOf heap.rows.val s)[k.val] = row
    obtain ⟨I, ks, hrl, hI⟩ := rowsRep_get _ rl hr k.val row
      (by rw [← hrow]; exact List.getElem?_eq_getElem hlt)
    have hget : (rl.map fun r => Thunk.ready (Value.inst r.1))[k.val] =
        Thunk.ready (Value.inst I) := by
      have := List.getElem?_eq_getElem hk'
      rw [hrl] at this
      simp only [List.getElem_map]
      rw [← Option.some.inj this]
    obtain ⟨t0, ht0⟩ := hex
    rw [hget] at ht0
    -- the thunk and the value of the instance that the heap has
    cases ht0 with
    | @ready _ v0 _ hr0 hv0 =>
      cases hv0 with
      | @inst _ j0 _ hi0 hj0 =>
        have hjj : j0 = row.instance := UScalar.eq_of_val_eq (hwf.inv.inst _ _ _ hj0 hI)
        subst hjj
        unfold eval.cells.value_inst
        refine spec_bind (intern_found heap (.Inst row.instance) hwf
          ⟨_, _, hi0, (view_eq_ok_iff _ _ _).mpr rfl⟩) ?_
        rintro ⟨v1, h1⟩ ⟨hr1, c1, hc1, hvc1⟩
        simp only at hr1 hc1 hvc1
        subst hr1
        have hvr : ValueRep nodes h1 v1.val (.inst I) := (valueRep_iff_view hc1 hvc1).mpr hj0
        have hv0' : ValueRep nodes h1 v0.val (.inst I) := .inst hi0 hj0
        have hvv : v1 = v0 := UScalar.eq_of_val_eq (hwf.inv.value _ _ _ hvr hv0')
        subst hvv
        unfold eval.cells.thunk_ready
        apply spec_mono (intern_found h1 (.Ready v1) hwf
          ⟨_, _, hr0, (view_eq_ok_iff _ _ _).mpr rfl⟩)
        rintro r ⟨hr2, c2, hc2, hvc2⟩
        exact ⟨hr2, by rw [hget]; exact (thunkRep_iff_view hc2 hvc2).mpr hv0'⟩

end Lemma.Link.Lists
