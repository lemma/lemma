module
public import Proofs.Heap.Intern
public import Proofs.Heap.Same
public import Proofs.Steps.GivenReadsBase

/-! Running a function of the heap again in a heap that extends the heap that its first run left,
and that is well formed: it gives the same result and leaves the heap unchanged. `Heap::intern`
finds the cell that its first run gave, as no two cells of a well formed heap have the same view
(`intern_replay`). The first run is only known to have succeeded: what it keeps of the heap is
`LightInv`, that its index agrees and that its arrays have few chunks. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Replay

open Lemma.Ir Lemma.Link HeapSpec

/-- What a run of a function of the heap keeps of the heap, with no hypothesis on its arguments:
the index agrees with the cells and the arrays have few chunks. -/
def LightInv (h : eval.heap.Heap) : Prop := IndexAgrees h ∧ ChunksFew h

theorem lightInv_of_wf {nodes : List ir.program.Node} {h : eval.heap.Heap} (hw : WfHeap nodes h) :
    LightInv h := ⟨hw.inv.index, hw.inv.few⟩

theorem bind_ok_tail {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Std.bind x f = ok y) : ∃ a, f a = ok y := by
  obtain ⟨a, -, h'⟩ := gvr_bind_ok_inv h
  exact ⟨a, h'⟩

/-! ## What a successful `Heap::intern` did -/

/-- A successful `put` puts two slices that fit in one range. -/
theorem put_ok_fits {T : Type} (inst : core.marker.Copy T) (chunks : alloc.vec.Vec (alloc.vec.Vec T))
    (a b : Slice T) {r : eval.heap.Span × alloc.vec.Vec (alloc.vec.Vec T)}
    (H : eval.heap.put inst chunks a b = ok r) : a.val.length + b.val.length ≤ Usize.max := by
  unfold eval.heap.put at H
  obtain ⟨_, H⟩ := bind_ok_tail H
  obtain ⟨_, H⟩ := bind_ok_tail H
  obtain ⟨_, H⟩ := bind_ok_tail H
  obtain ⟨_, H⟩ := bind_ok_tail H
  obtain ⟨_, H⟩ := bind_ok_tail H
  obtain ⟨_, H⟩ := bind_ok_tail H
  obtain ⟨z, hz, -⟩ := gvr_bind_ok_inv H
  have := (usize_add_eq_ok.mp hz).1
  rw [Slice.len_val, Slice.len_val] at this
  exact this

theorem put_number_ok_fits {heap : eval.heap.Heap} {x : eval.heap.NumberDraft}
    {r : eval.heap.Number × eval.heap.Heap} (H : eval.heap.Heap.put_number heap x = ok r) :
    NumberFits x := by
  unfold eval.heap.Heap.put_number at H
  cases x with
  | Small _ => trivial
  | Large neg n d =>
    obtain ⟨p, hp, -⟩ := gvr_bind_ok_inv H
    exact put_ok_fits _ _ _ _ hp

/-- A successful `place` places a draft that fits. -/
theorem place_ok_fits {heap : eval.heap.Heap} {d : eval.heap.Draft}
    {r : eval.heap.Cell × eval.heap.Heap} (H : eval.heap.Heap.place heap d = ok r) :
    DraftFits d := by
  unfold eval.heap.Heap.place at H
  cases d with
  | Num x =>
    obtain ⟨p, hp, -⟩ := gvr_bind_ok_inv H
    exact put_number_ok_fits hp
  | Amount x m =>
    obtain ⟨p, hp, -⟩ := gvr_bind_ok_inv H
    exact put_number_ok_fits hp
  | Source s q =>
    obtain ⟨p, hp, -⟩ := gvr_bind_ok_inv H
    unfold eval.heap.Heap.put_req at hp
    cases q with
    | ScalePositive m u y =>
      obtain ⟨p', hp', -⟩ := gvr_bind_ok_inv hp
      exact put_number_ok_fits hp'
    | _ => trivial
  | _ => trivial

/-- `grow` changes only the index. -/
theorem grow_ok_cells {heap h' : eval.heap.Heap} (H : eval.heap.Heap.grow heap = ok h') :
    h'.cells = heap.cells := by
  unfold eval.heap.Heap.grow at H
  obtain ⟨_, H⟩ := bind_ok_tail H
  obtain ⟨_, H⟩ := bind_ok_tail H
  obtain ⟨_, H⟩ := bind_ok_tail H
  obtain ⟨_, H⟩ := bind_ok_tail H
  cases (Result.ok_injective H)
  rfl

theorem put_number_ok_cells {heap : eval.heap.Heap} {x : eval.heap.NumberDraft}
    {r : eval.heap.Number × eval.heap.Heap} (H : eval.heap.Heap.put_number heap x = ok r) :
    r.2.cells = heap.cells := by
  unfold eval.heap.Heap.put_number at H
  cases x with
  | Small _ => cases (Result.ok_injective H); rfl
  | Large neg n d =>
    obtain ⟨⟨_, _⟩, H⟩ := bind_ok_tail H
    cases (Result.ok_injective H)
    rfl

theorem put_req_ok_cells {heap : eval.heap.Heap} {q : eval.heap.ReqDraft}
    {r : eval.heap.Req × eval.heap.Heap} (H : eval.heap.Heap.put_req heap q = ok r) :
    r.2.cells = heap.cells := by
  unfold eval.heap.Heap.put_req at H
  cases q with
  | Shape t =>
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨_, H⟩ := bind_ok_tail H
    cases (Result.ok_injective H); rfl
  | InsideDomain op vs =>
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨⟨_, _⟩, H⟩ := bind_ok_tail H
    cases (Result.ok_injective H); rfl
  | PrecisionEnough op vs =>
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨⟨_, _⟩, H⟩ := bind_ok_tail H
    cases (Result.ok_injective H); rfl
  | Match vs =>
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨⟨_, _⟩, H⟩ := bind_ok_tail H
    cases (Result.ok_injective H); rfl
  | Stated g vs =>
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨⟨_, _⟩, H⟩ := bind_ok_tail H
    cases (Result.ok_injective H); rfl
  | KeysDistinct a =>
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨⟨_, _⟩, H⟩ := bind_ok_tail H
    cases (Result.ok_injective H); rfl
  | ScalePositive m u y =>
    obtain ⟨⟨n, h1⟩, hp, H⟩ := gvr_bind_ok_inv H
    cases (Result.ok_injective H)
    exact put_number_ok_cells hp
  | _ => cases (Result.ok_injective H); rfl

/-- `place` changes no cell. -/
theorem place_ok_cells {heap : eval.heap.Heap} {d : eval.heap.Draft}
    {r : eval.heap.Cell × eval.heap.Heap} (H : eval.heap.Heap.place heap d = ok r) :
    r.2.cells = heap.cells := by
  unfold eval.heap.Heap.place at H
  cases d with
  | Num x =>
    obtain ⟨⟨n, h1⟩, hp, H⟩ := gvr_bind_ok_inv H
    cases (Result.ok_injective H)
    exact put_number_ok_cells hp
  | Amount x m =>
    obtain ⟨⟨n, h1⟩, hp, H⟩ := gvr_bind_ok_inv H
    have e1 := put_number_ok_cells hp
    obtain ⟨⟨m1, h2⟩, hp', H⟩ := gvr_bind_ok_inv H
    cases (Result.ok_injective H)
    unfold eval.heap.Heap.put_measure at hp'
    cases m with
    | Ratio => cases (Result.ok_injective hp'); exact e1
    | Dimension _ =>
      obtain ⟨_, hp'⟩ := bind_ok_tail hp'
      obtain ⟨⟨_, _⟩, hp'⟩ := bind_ok_tail hp'
      cases (Result.ok_injective hp')
      exact e1
  | Source s q =>
    obtain ⟨⟨n, h1⟩, hp, H⟩ := gvr_bind_ok_inv H
    cases (Result.ok_injective H)
    exact put_req_ok_cells hp
  | Text w | Radical _ w | Pair _ w =>
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨⟨_, _⟩, H⟩ := bind_ok_tail H
    cases (Result.ok_injective H); rfl
  | List w =>
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨⟨_, _⟩, H⟩ := bind_ok_tail H
    cases (Result.ok_injective H); rfl
  | Instance _ _ w =>
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨⟨_, _⟩, H⟩ := bind_ok_tail H
    cases (Result.ok_injective H); rfl
  | Subject _ _ w =>
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨⟨_, _⟩, H⟩ := bind_ok_tail H
    cases (Result.ok_injective H); rfl
  | Keyed rs vs =>
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨⟨_, _⟩, H⟩ := bind_ok_tail H
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨⟨_, _⟩, H⟩ := bind_ok_tail H
    cases (Result.ok_injective H); rfl
  | Violation w =>
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨⟨_, _⟩, H⟩ := bind_ok_tail H
    cases (Result.ok_injective H); rfl
  | _ => cases (Result.ok_injective H); rfl

theorem vec_push_ok_val {α : Type} {v w : alloc.vec.Vec α} {x : α} (H : v.push x = ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at H
  dsimp only at H
  split at H
  · cases (Result.ok_injective H); simp
  · simp at H

/-- What a successful `Heap::intern` did: it found the draft, and the heap is unchanged, or it
found no cell of the draft, placed a draft that fits and added one cell. -/
theorem intern_ok_shape {h0 h1 : eval.heap.Heap} {d : eval.heap.Draft} {i : Usize}
    (H : eval.heap.Heap.intern h0 d = ok (i, h1)) :
    (eval.heap.Heap.find h0 d = ok (some i) ∧ h1 = h0) ∨
      (eval.heap.Heap.find h0 d = ok none ∧ h1.cells.val.length = h0.cells.val.length + 1 ∧
        DraftFits d) := by
  unfold eval.heap.Heap.intern at H
  obtain ⟨o, ho, H⟩ := gvr_bind_ok_inv H
  cases o with
  | some id =>
    cases (Result.ok_injective H)
    exact Or.inl ⟨ho, rfl⟩
  | none =>
    refine Or.inr ⟨ho, ?_⟩
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨s1, hs1, H⟩ := gvr_bind_ok_inv H
    obtain ⟨⟨c, s2⟩, hpl, H⟩ := gvr_bind_ok_inv H
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨v, hv, H⟩ := gvr_bind_ok_inv H
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨_, H⟩ := bind_ok_tail H
    obtain ⟨⟨_, _⟩, H⟩ := bind_ok_tail H
    cases (Result.ok_injective H)
    have e1 : s1.cells = h0.cells := by
      split at hs1
      · exact grow_ok_cells hs1
      · cases (Result.ok_injective hs1); rfl
    have e2 := place_ok_cells hpl
    have e3 := vec_push_ok_val hv
    refine ⟨?_, place_ok_fits hpl⟩
    show v.val.length = _
    rw [e3]
    simp only at e2
    rw [e2, e1]
    simp

/-- A successful `Heap::intern` adds at most one cell. -/
theorem intern_ok_len {h0 h1 : eval.heap.Heap} {d : eval.heap.Draft} {i : Usize}
    (H : eval.heap.Heap.intern h0 d = ok (i, h1)) :
    h0.cells.val.length ≤ h1.cells.val.length := by
  rcases intern_ok_shape H with ⟨-, rfl⟩ | ⟨-, e, -⟩
  · exact le_refl _
  · omega

/-- A successful `Heap::intern` in a heap whose index agrees and whose arrays have few chunks,
whose result has room for one more cell. -/
theorem intern_ok_light {h0 h1 : eval.heap.Heap} {d : eval.heap.Draft} {i : Usize}
    (hl : LightInv h0) (H : eval.heap.Heap.intern h0 d = ok (i, h1))
    (hb : h1.cells.val.length < Usize.max) : InternLight h0 d (i, h1) := by
  rcases intern_ok_shape H with ⟨hf, e⟩ | ⟨-, e, hfit⟩
  · subst e
    obtain ⟨o, ho, hok⟩ := s1_spec_exists (find_spec _ d hl.1)
    rw [hf] at ho
    cases (Result.ok_injective ho)
    exact ⟨heapExtends_refl _, hl.1, hl.2, Nat.le_succ _, hok, Or.inl rfl, rfl, rfl⟩
  · obtain ⟨r, hr, hok⟩ := s1_spec_exists
      (intern_light_spec h0 d hl.1 hl.2 (by omega) hfit)
    rw [H] at hr
    cases (Result.ok_injective hr)
    exact hok

theorem lightInv_of_internLight {h0 : eval.heap.Heap} {d : eval.heap.Draft}
    {r : Usize × eval.heap.Heap} (h : InternLight h0 d r) : LightInv r.2 := ⟨h.2.1, h.2.2.1⟩

/-- The cells of a heap that an extension has. -/
theorem cell_ext {h h' : eval.heap.Heap} (hx : HeapExtends h h') {i : Nat} {c : eval.heap.Cell}
    (hc : h.cells.val[i]? = some c) : h'.cells.val[i]? = some c := by
  obtain ⟨t, ht⟩ := hx.1
  rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]
  exact hc

/-- A well formed heap has room for one more cell. -/
theorem wf_room {nodes : List ir.program.Node} {h : eval.heap.Heap} (hw : WfHeap nodes h) :
    h.cells.val.length < Usize.max := by
  have h1 := hw.inv.index.1
  have h2 : h.index.slots.val.length ≤ Usize.max := h.index.slots.property
  omega

/-- THE REPLAY OF `Heap::intern`: in a well formed heap that extends the heap that a successful
`Heap::intern` left, `Heap::intern` of the same draft finds the same cell and leaves the heap. -/
theorem intern_replay {nodes : List ir.program.Node} {h0 h1 h : eval.heap.Heap}
    {d : eval.heap.Draft} {i : Usize} (hl : LightInv h0)
    (H : eval.heap.Heap.intern h0 d = ok (i, h1)) (hx : HeapExtends h1 h) (hw : WfHeap nodes h) :
    eval.heap.Heap.intern h d = ok (i, h) := by
  have hb : h1.cells.val.length < Usize.max := by
    have := hx.1.length_le
    have := wf_room hw
    omega
  obtain ⟨-, -, -, -, ⟨c, hc, hv⟩, -⟩ := intern_ok_light hl H hb
  have hc' := cell_ext hx hc
  have hv' := view_extend hx hv
  obtain ⟨o, ho, hok⟩ := s1_spec_exists (find_spec h d hw.inv.index)
  unfold eval.heap.Heap.intern
  rw [ho, bind_ok]
  cases o with
  | none => exact (hok _ _ hc' hv').elim
  | some j =>
    obtain ⟨c', hc'', hv''⟩ := hok
    have e : i.val = j.val := hw.inv.views _ _ _ _ hc' hc'' (by rw [hv', hv''])
    have e' : j = i := UScalar.eq_of_val_eq e.symm
    rw [e']

end Lemma.Link.Replay
