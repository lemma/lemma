module
public import Proofs.Steps.ListsWf
public import Proofs.Steps.ListsHeapFun
public import Proofs.Steps.ListsMono
public import Proofs.Steps.ListsDown
public import Proofs.Steps.GivenCells
public import Proofs.Steps.SimpleSameHeap
public import Proofs.Heap.Intern

/-! Package S3: `Heap::intern` for the cells that the list rules make (a list, an instance, a
boolean, a ready or pending thunk): the cell found or added, the heap that is well formed and at
most one cell larger, and what the cell stands for. Each is `heap_intern_spec` of the draft of the
cell, read back through the view of the new cell (`valueRep_iff_view`, `thunkRep_iff_view`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Lists

open Lemma.Ir

theorem getElem_new (cs : List eval.heap.Cell) (c : eval.heap.Cell) :
    (cs ++ [c])[cs.length]? = some c := by simp

theorem forall₂_inj {α β : Type} {R : α → β → Prop} (hinj : ∀ a b x, R a x → R b x → a = b)
    {l l' : List α} {t : List β} (h : List.Forall₂ R l t) (h' : List.Forall₂ R l' t) : l = l' := by
  induction h generalizing l' with
  | nil => cases h'; rfl
  | cons hr _ ih =>
    cases h' with
    | cons hr' hrest' => rw [hinj _ _ _ hr hr', ih hrest']

theorem ids_inj {x v : alloc.vec.Vec Usize} (h : ids x = ids v) : x = v := by
  apply (alloc.vec.Vec.eq_iff x v).mpr
  unfold ids at h
  exact List.map_injective_iff.mpr (fun a b hab => UScalar.eq_of_val_eq hab) h

theorem forall₂_lt {α : Type} {R : Nat → α → Prop} (hlt : ∀ i x, R i x → i < n)
    {l : List Nat} {t : List α} (h : List.Forall₂ R l t) : ∀ j ∈ l, j < n := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hlt _ _ hr
    · exact ih j hj

theorem expr_lt {nodes : List ir.program.Node} {i : Nat} {x : Expr} (h : ExprRep nodes i x) :
    i < nodes.length := by
  cases h <;> exact (List.getElem?_eq_some_iff.mp (by assumption)).1

/-- The heap `h'` extends `h`, is well formed, has at most `k` more cells, and its lists and tables
are small when those of `h` are. -/
def Grew (nodes : List ir.program.Node) (h h' : eval.heap.Heap) (k : Nat) : Prop :=
  HeapExtends h h' ∧ WfHeap nodes h' ∧ h'.cells.val.length ≤ h.cells.val.length + k ∧
    (CellsSmall h → CellsSmall h')

theorem Grew.refl {nodes : List ir.program.Node} {h : eval.heap.Heap} (hwf : WfHeap nodes h) :
    Grew nodes h h 0 := ⟨heapExtends_refl h, hwf, by omega, id⟩

theorem Grew.trans {nodes : List ir.program.Node} {h h' h'' : eval.heap.Heap} {k l : Nat}
    (a : Grew nodes h h' k) (b : Grew nodes h' h'' l) : Grew nodes h h'' (k + l) :=
  ⟨heapExtends_trans a.1 b.1, b.2.1, by have := a.2.2.1; have := b.2.2.1; omega,
    fun h => b.2.2.2 (a.2.2.2 h)⟩

theorem Grew.mono {nodes : List ir.program.Node} {h h' : eval.heap.Heap} {k l : Nat}
    (a : Grew nodes h h' k) (hkl : k ≤ l) : Grew nodes h h' l :=
  ⟨a.1, a.2.1, by have := a.2.2.1; omega, a.2.2.2⟩

/-- `Heap::intern` of a draft: the heap grew by at most one cell, and the cell at the id is the
draft. -/
theorem intern_grew {nodes : List ir.program.Node} (heap : eval.heap.Heap) (d : eval.heap.Draft)
    (hwf : WfHeap nodes heap) (hwe : NeedsExprs d → WfExprs nodes)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hp : ∀ j ∈ draftParts d, j < heap.cells.val.length) (hd : DraftValid heap d)
    (hr : DraftInRange nodes.length d) (hk : KeysFit d) (hs : DraftSmall heap.cells.val.length d) :
    eval.heap.Heap.intern heap d ⦃ r => Grew nodes heap r.2 1 ∧
      ∃ c, r.2.cells.val[r.1.val]? = some c ∧ eval.heap.view r.2 c = ok d ⦄ := by
  obtain ⟨id, heap', hint, hext, hwf', hlen, hcell, -, hcase⟩ :=
    heap_intern_spec heap d hwf hwe hroom hd hp hr hk
  rw [hint, spec_ok]
  exact ⟨⟨hext, hwf', hlen, fun h => cellsSmall_intern h hs hcell hcase⟩, hcell⟩

theorem value_list_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (thunks : alloc.vec.Vec Usize) (ts : List Ir.Thunk) (hwf : WfHeap nodes heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hl30 : thunks.val.length ≤ 2 ^ 30)
    (hts : List.Forall₂ (ThunkRep nodes heap) (ids thunks) ts) :
    eval.cells.value_list heap thunks ⦃ r => Grew nodes heap r.2 1 ∧
      ValueRep nodes r.2 r.1.val (.list ts) ⦄ := by
  unfold eval.cells.value_list
  apply spec_mono (intern_grew heap (.List (alloc.vec.Vec.deref thunks)) hwf (fun h => False.elim h)
    hroom (fun j hj => forall₂_lt (fun _ _ h => thunk_lt h) hts j
      (by simpa [draftParts, ids, alloc.vec.Vec.deref] using hj)) trivial trivial trivial
    (by simpa [DraftSmall, alloc.vec.Vec.deref] using hl30))
  rintro r ⟨hg, c, hc, hv⟩
  exact ⟨hg, (valueRep_iff_view hc hv).mpr (by
    simpa [ValueDraftRep, ids, alloc.vec.Vec.deref] using thunksMono hg.1 hts)⟩

theorem value_bool_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap) (b : Bool)
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    eval.cells.value_bool heap b ⦃ r => Grew nodes heap r.2 1 ∧
      ValueRep nodes r.2 r.1.val (.bool b) ⦄ := by
  unfold eval.cells.value_bool
  apply spec_mono (intern_grew heap (.Bool b) hwf (fun h => False.elim h) hroom
    (by simp [draftParts]) trivial trivial trivial trivial)
  rintro r ⟨hg, c, hc, hv⟩
  exact ⟨hg, (valueRep_iff_view hc hv).mpr rfl⟩

theorem value_inst_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap) (i : Usize)
    (I : Instance) (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hi : InstanceRep nodes heap i.val I) :
    eval.cells.value_inst heap i ⦃ r => Grew nodes heap r.2 1 ∧
      ValueRep nodes r.2 r.1.val (.inst I) ⦄ := by
  unfold eval.cells.value_inst
  apply spec_mono (intern_grew heap (.Inst i) hwf (fun h => False.elim h) hroom
    (by simpa [draftParts] using instance_lt hi) trivial trivial trivial trivial)
  rintro r ⟨hg, c, hc, hv⟩
  exact ⟨hg, (valueRep_iff_view hc hv).mpr (instanceMono hg.1 hi)⟩

theorem thunk_ready_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap) (v : Usize)
    (x : Value) (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hv : ValueRep nodes heap v.val x) :
    eval.cells.thunk_ready heap v ⦃ r => Grew nodes heap r.2 1 ∧
      ThunkRep nodes r.2 r.1.val (.ready x) ⦄ := by
  unfold eval.cells.thunk_ready
  apply spec_mono (intern_grew heap (.Ready v) hwf (fun h => False.elim h) hroom
    (by simpa [draftParts] using value_lt hv) trivial trivial trivial trivial)
  rintro r ⟨hg, c, hc, hv'⟩
  exact ⟨hg, (thunkRep_iff_view hc hv').mpr (repMono hg.1 hv)⟩

theorem thunk_pending_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap) (e f : Usize)
    (x : Expr) (Φ : Frame) (hwf : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (he : ExprRep nodes e.val x) (hf : FrameRep nodes heap f.val Φ) :
    eval.cells.thunk_pending heap e f ⦃ r => Grew nodes heap r.2 1 ∧
      ThunkRep nodes r.2 r.1.val (.pending x Φ) ⦄ := by
  unfold eval.cells.thunk_pending
  apply spec_mono (intern_grew heap (.Pending e f) hwf (fun _ => hprog) hroom
    (by simpa [draftParts] using frame_lt hf) trivial (expr_lt he) trivial trivial)
  rintro r ⟨hg, c, hc, hv⟩
  exact ⟨hg, (thunkRep_iff_view hc hv).mpr ⟨he, frameMono hg.1 hf⟩⟩

end Lemma.Link.Lists
