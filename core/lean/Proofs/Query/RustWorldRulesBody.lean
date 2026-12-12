module

public import Proofs.Query.RustWorldRulesPrem
public import Proofs.Steps.ListsFrame
public import Proofs.Steps.ListsIntern

/-! Part C9b of goal 5: **the heap growth of `thunk_pending` and `frame_extend`** (`HeapGrow`: the
cells and the cells they hold), which `body_rules` of `compute` calls, beside their `Grew` specs
(`thunk_pending_spec`, `frame_extend_spec`, which give what the new cell stands for). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Link.QueryCanon Lemma.Link.Lists

variable {nodes : List ir.program.Node}

/-- Interning a draft of at most `k` parts adds at most one cell, which holds at most `k` cells. -/
theorem intern_grow {heap : eval.heap.Heap} {d : eval.heap.Draft} {k : Nat}
    (hw : WfHeap nodes heap) (hwe : NeedsExprs d → WfExprs nodes)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hd : DraftValid heap d) (hp : ∀ j ∈ draftParts d, j < heap.cells.val.length)
    (hr : DraftInRange nodes.length d) (hk : KeysFit d) (hlen : (draftParts d).length ≤ k) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.heap.Heap.intern heap d = ok (id, heap') ∧
      HeapGrow nodes (k + 1) heap heap' := by
  obtain ⟨id, heap', hint, hext, hw', hl, ⟨c, hc, hv⟩, -, hcase⟩ :=
    heap_intern_spec heap d hw hwe hroom hd hp hr hk
  refine ⟨id, heap', hint, hext, hw', ?_⟩
  have hb := kidsSum_bound hw hext (newKidsLe_intern hc hv hcase)
  have hle := hext.1.length_le
  have : (heap'.cells.val.length - heap.cells.val.length) * (draftParts d).length ≤ k :=
    (Nat.mul_le_mul (show heap'.cells.val.length - heap.cells.val.length ≤ 1 by omega) hlen).trans
      (by omega)
  omega

/-- **`thunk_pending`**: the pending thunk of an expression in a frame, at most one cell more,
which holds one cell. -/
theorem thunk_pending_grow (hwe : WfExprs nodes) {heap : eval.heap.Heap} {e f : Usize} {x : Expr}
    {Φ : Frame} (hw : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (he : ExprRep nodes e.val x) (hf : FrameRep nodes heap f.val Φ) :
    ∃ (t : Usize) (heap' : eval.heap.Heap), eval.cells.thunk_pending heap e f = ok (t, heap') ∧
      HeapGrow nodes 2 heap heap' ∧ (CellsSmall heap → CellsSmall heap') ∧
      ThunkRep nodes heap' t.val (.pending x Φ) := by
  obtain ⟨t, heap', e1, hg⟩ := intern_grow (d := .Pending e f) (k := 1) hw (fun _ => hwe) hroom
    trivial (by simpa [draftParts] using frame_lt hf) (expr_lt he) trivial (by simp [draftParts])
  have e0 : eval.cells.thunk_pending heap e f = eval.heap.Heap.intern heap (.Pending e f) := rfl
  obtain ⟨⟨t', heap''⟩, he', hG, hT⟩ := spec_imp_exists (thunk_pending_spec heap e f x Φ hw hwe
    hroom he hf)
  rw [e0, e1] at he'
  simp only [Result.ok.injEq, Prod.mk.injEq] at he'
  obtain ⟨rfl, rfl⟩ := he'
  exact ⟨t, heap', by rw [e0, e1], hg, hG.2.2.2, hT⟩

/-- **`frame_extend`**: the frame with one binder more, at most one cell more, which holds three
cells. -/
theorem frame_extend_grow (hwe : WfExprs nodes) {heap : eval.heap.Heap}
    {frame operator thunk j : Usize} {Φ : Frame} {op : Expr} {t : Ir.Thunk} {jl : Nat}
    (hw : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hΦ : FrameRep nodes heap frame.val Φ) (hop : ExprRep nodes operator.val op)
    (ht : ThunkRep nodes heap thunk.val t) (hj : NatRep j jl) :
    ∃ (f : Usize) (heap' : eval.heap.Heap),
      eval.cells.frame_extend heap frame operator thunk j = ok (f, heap') ∧
      HeapGrow nodes 4 heap heap' ∧ (CellsSmall heap → CellsSmall heap') ∧
      FrameRep nodes heap' f.val (Φ.extend op t jl) := by
  obtain ⟨⟨f, heap'⟩, he', hG, hF⟩ := spec_imp_exists (frame_extend_spec heap frame operator
    thunk j Φ op t jl hw hwe hroom hΦ hop ht hj)
  obtain ⟨I, bl, ol⟩ := Φ
  obtain ⟨i, o, hfi, hfo, hI, -⟩ := frame_instance_owner hΦ
  have e0 : eval.cells.frame_extend heap frame operator thunk j =
      eval.heap.Heap.intern heap (.Frame i o { thunk, position := j, operator } frame) := by
    unfold eval.cells.frame_extend
    rw [hfi, bind_ok, hfo, bind_ok]
  obtain ⟨f', heap'', e1, hg⟩ := intern_grow
    (d := .Frame i o { thunk, position := j, operator } frame) (k := 3) hw (fun _ => hwe) hroom
    trivial (by
      intro x hx
      simp only [draftParts, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact instance_lt hI
      · exact thunk_lt ht
      · exact frame_lt hΦ) (expr_lt hop) trivial (by simp [draftParts])
  rw [e0, e1] at he'
  simp only [Result.ok.injEq, Prod.mk.injEq] at he'
  obtain ⟨rfl, rfl⟩ := he'
  exact ⟨f', heap'', by rw [e0, e1], hg, hG.2.2.2, hF⟩

/-! ## The sets given to the abstract step (`ReadReps`, which `World::astep` fills) -/

/-- `ReadReps::new`: no set given. -/
theorem readReps_new_spec {heap : eval.heap.Heap} (R : Place → ARec) :
    eval.query.astep.ReadReps.new ⦃ rr => QuerySearch.ReadRepsRep nodes heap rr [] R ⦄ := by
  unfold eval.query.astep.ReadReps.new
  obtain ⟨kt, hkt, he, hw⟩ := keyTable_new_ok
  rw [hkt, bind_ok, spec_ok]
  exact ⟨QuerySearch.seenRep_nil he hw, .nil⟩

/-- `ReadReps::give` of a place not given yet: its set, after the others. -/
theorem readReps_give_spec (hwe : WfExprs nodes) {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    (h : QuerySearch.ReadRepsRep nodes heap rr gs R) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) (hn : π ∉ gs) {r : eval.query.table.Rep}
    (hr : RepRep nodes heap r (R π).rep) (hroom : gs.length + 2 ≤ Usize.max) :
    eval.query.astep.ReadReps.give rr p r ⦃ rr' =>
      QuerySearch.ReadRepsRep nodes heap rr' (gs ++ [π]) R ⦄ := by
  have hlp : rr.places.val.length = gs.length := h.1.1.length_eq
  have hlr : rr.reps.val.length = gs.length := h.2.length_eq
  unfold eval.query.astep.ReadReps.give
  obtain ⟨⟨b, kt⟩, hkt, -, hnin⟩ := spec_imp_exists (QuerySearch.seen_insert_spec hwe hw h.1 hp
    (alloc.vec.Vec.len rr.places) (by simp) hroom)
  obtain ⟨rfl, hS⟩ := hnin hn
  obtain ⟨v, hv, hvv⟩ := vpush_ok rr.places p (by omega)
  obtain ⟨v1, hv1, hv1v⟩ := vpush_ok rr.reps r (by omega)
  simp only [hkt, bind_ok]
  show (do
    massert (true = true)
    let v ← alloc.vec.Vec.push rr.places p
    let v1 ← alloc.vec.Vec.push rr.reps r
    ok ({ places := v, reps := v1, index := kt } : eval.query.astep.ReadReps)) ⦃ _ ⦄
  simp only [massert, ↓reduceIte, hv, hv1, bind_ok, spec_ok]
  refine ⟨?_, ?_⟩
  · show QuerySearch.SeenRep nodes heap v.val kt (gs ++ [π])
    rw [hvv]; exact hS
  · show List.Forall₂ _ v1.val _
    rw [hv1v]
    exact List.rel_append h.2 (.cons hr .nil)

/-- `ReadRepsRep` takes only the records of the places given. -/
theorem readRepsRep_congr {heap : eval.heap.Heap} {rr : eval.query.astep.ReadReps}
    {gs : List Place} {R R' : Place → ARec} (h : QuerySearch.ReadRepsRep nodes heap rr gs R)
    (he : ∀ ρ ∈ gs, R' ρ = R ρ) : QuerySearch.ReadRepsRep nodes heap rr gs R' := by
  refine ⟨h.1, ?_⟩
  obtain ⟨-, h2⟩ := h
  generalize rr.reps.val = xs at h2
  induction h2 with
  | nil => exact .nil
  | @cons r π rs πs hr _ ih =>
    refine .cons (by rw [he π List.mem_cons_self]; exact hr) (ih fun ρ hρ => he ρ
      (List.mem_cons_of_mem _ hρ))

end Lemma.Link.QueryWorld
