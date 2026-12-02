module
public import Proofs.Steps.ListsFound
public import Proofs.Steps.ListsOperand
public import Proofs.Steps.ListsCScan
public import Proofs.Steps.PureReads
public import Proofs.Steps.PureJunction
public import Proofs.Steps.PureGets
public import Proofs.Steps.PureJunctionMain
public import Proofs.Steps.StepRaise
public import Proofs.Steps.GivenAccess

/-! Package S3 (part C): one element of the loops of `find`, `any` and `all`: the thunk and the
frame of the element are made when the loop reaches it, and when the memo has the place of the
element, the heap has them already and the loop adds no cell. The loops are unfolded with
`lc_loop_cont`, `lc_loop_done` and `lc_loop_fail`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

theorem lc_loop_done {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {z : β}
    (h : body x = ok (.done z)) : loop body x = ok z := by
  unfold loop
  simp [h]

theorem lc_loop_cont {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α}
    (h : body x = ok (.cont y)) : loop body x = loop body y := by
  conv_lhs => unfold loop
  simp [h]

theorem lc_loop_fail {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {e : Error}
    (h : body x = .fail e) : loop body x = .fail e := by
  unfold loop
  simp [h]

theorem lc_forall₂_mem_right {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {y : β} (hy : y ∈ m) : ∃ x ∈ l, R x y := by
  induction h with
  | nil => simp at hy
  | @cons a b _ _ hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, by simp, hr⟩
    · obtain ⟨x, hx, hrx⟩ := ih hy
      exact ⟨x, by simp [hx], hrx⟩

/-- A place that the memo has an outcome of has a frame in the heap. -/
theorem lc_memo_frame {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {memo : eval.outcome.Memo} {es : List Entry} (hmemo : MemoRep nodes cs memo es) {π : Place}
    {o : Outcome} (h : Memo.ofEntries es π = some o) : ∃ f0, FrameRep nodes cs f0 π.frame := by
  unfold Memo.ofEntries at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨x, hf, -⟩ := h
  have hx := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  obtain ⟨e, he, hrep⟩ := lc_forall₂_mem_right hmemo hx
  have : x.place = π := by simpa using hp
  have h2 := hrep.1.1
  rw [this] at h2
  exact ⟨_, h2⟩

/-- The thunk of an element, in a heap that has a thunk for it, adds no cell. -/
theorem lc_element {nodes : List ir.program.Node} (heap : eval.heap.Heap) (value k : Usize)
    (x : Value) (ts : List Ir.Thunk) (hwf : WfHeap nodes heap.cells.val)
    (hlen : heap.cells.val.length + 2 < Usize.max)
    (hx : ValueRep nodes heap.cells.val value.val x) (hts : x.asList? = some ts)
    (hk : k.val < ts.length) :
    eval.cells.element heap value k ⦃ r =>
      Grew nodes heap r.2 2 ∧ ThunkRep nodes r.2.cells.val r.1.val ts[k.val] ∧
        ((∃ t0, ThunkRep nodes heap.cells.val t0 ts[k.val]) → r.2 = heap) ⦄ := by
  by_cases hex : ∃ t0, ThunkRep nodes heap.cells.val t0 ts[k.val]
  · apply spec_mono (element_found heap value k x ts hwf (by omega) hx hts hk hex)
    intro r ⟨h1, h2⟩
    rw [h1]
    exact ⟨(Grew.refl hwf).mono (by omega), h2, fun _ => rfl⟩
  · apply spec_mono (element_spec heap value k x ts hwf hlen hx hts hk)
    intro r ⟨h1, h2⟩
    exact ⟨h1, h2, fun h => absurd h hex⟩

/-- The frame of an element, in a heap that has it, adds no cell. -/
theorem lc_frame_extend {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (frame operator thunk j : Usize) (Φ : Frame) (op : Expr) (t : Ir.Thunk) (jl : Nat)
    (hwf : WfHeap nodes heap.cells.val) (hprog : WfExprs nodes)
    (hlen : heap.cells.val.length < Usize.max)
    (hΦ : FrameRep nodes heap.cells.val frame.val Φ) (hop : ExprRep nodes operator.val op)
    (ht : ThunkRep nodes heap.cells.val thunk.val t) (hj : NatRep j jl)
    (hcap : ∀ i bs o, heap.cells.val[frame.val]? = some (.Frame i bs o) →
      bs.val.length < Usize.max) :
    eval.cells.frame_extend heap frame operator thunk j ⦃ r =>
      Grew nodes heap r.2 1 ∧ FrameRep nodes r.2.cells.val r.1.val (Φ.extend op t jl) ∧
        ((∃ f0, FrameRep nodes heap.cells.val f0 (Φ.extend op t jl)) → r.2 = heap) ⦄ := by
  by_cases hex : ∃ f0, FrameRep nodes heap.cells.val f0 (Φ.extend op t jl)
  · apply spec_mono (frame_extend_found heap frame operator thunk j Φ op t jl hwf hprog hlen hΦ
      hop ht hj hcap hex)
    intro r ⟨h1, h2⟩
    rw [h1]
    exact ⟨(Grew.refl hwf).mono (by omega), h2, fun _ => rfl⟩
  · apply spec_mono (frame_extend_spec heap frame operator thunk j Φ op t jl hwf hprog hlen hΦ hop
      ht hj hcap)
    intro r ⟨h1, h2⟩
    exact ⟨h1, h2, fun h => absurd h hex⟩

/-- A heap that stands for a frame with one binder more has a thunk for the binder. -/
theorem lc_thunk_of_frame {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {f : Nat}
    {Φ : Frame} {op : Expr} {t : Ir.Thunk} {j : Nat}
    (h : FrameRep nodes cs f (Φ.extend op t j)) : ∃ t0, ThunkRep nodes cs t0 t :=
  frameRep_extend_thunk h

/-- The body of the loops that push the items of a `Vec` one by one. -/
def lcPushBody {α : Type} (rt c : alloc.vec.Vec α) (j : Usize) :
    Result (ControlFlow (alloc.vec.Vec α × Usize) (alloc.vec.Vec α)) := do
  let i := alloc.vec.Vec.len rt
  if j < i then
    let p ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) rt j
    let c1 ← alloc.vec.Vec.push c p
    let j1 ← j + 1#usize
    ok (ControlFlow.cont (c1, j1))
  else ok (ControlFlow.done c)

theorem lcPushBody_loop_spec {α : Type} (rt : alloc.vec.Vec α) (pre : List α)
    (c : alloc.vec.Vec α) (j : Usize) (hj : j.val ≤ rt.val.length)
    (hcap : pre.length + rt.val.length ≤ Usize.max) (h : c.val = pre ++ rt.val.take j.val) :
    loop (fun (q : alloc.vec.Vec α × Usize) => lcPushBody rt q.1 q.2) (c, j) ⦃ r =>
      r.val = pre ++ rt.val ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec α × Usize) => rt.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rt.val.length ∧ q.1.val = pre ++ rt.val.take q.2.val)
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc ⊢
    unfold lcPushBody
    simp only [alloc.vec.Vec.len]
    split_ifs with hlt
    · have hlt' : j.val < rt.val.length := by simpa using hlt
      rw [vec_index_ok rt j _ (List.getElem?_eq_getElem hlt')]
      simp only [Std.bind_ok]
      have hl : c.val.length < Usize.max := by
        rw [hc]; simp only [List.length_append, List.length_take]; omega
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hc', hc, hj', List.take_add_one, List.getElem?_eq_getElem hlt']
      simp
    · simp only [spec_ok]
      have : j.val = rt.val.length := by
        have : ¬ j.val < rt.val.length := by simpa using hlt
        omega
      rw [hc, this]; simp
  · exact ⟨hj, h⟩

/-- The place of an expression in the frame of an element, in a heap that has the frame, adds no
cell. -/
theorem lc_element_place {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (operator frame thunk j expr : Usize) (Φ : Frame) (op : Expr) (t : Ir.Thunk) (jl : Nat)
    (e : Expr) (hwf : WfHeap nodes heap.cells.val) (hprog : WfExprs nodes)
    (hlen : heap.cells.val.length < Usize.max)
    (hΦ : FrameRep nodes heap.cells.val frame.val Φ) (hop : ExprRep nodes operator.val op)
    (ht : ThunkRep nodes heap.cells.val thunk.val t) (hj : NatRep j jl)
    (he : ExprRep nodes expr.val e)
    (hcap : ∀ i bs o, heap.cells.val[frame.val]? = some (.Frame i bs o) →
      bs.val.length < Usize.max) :
    eval.reads.element_place heap operator frame thunk j expr ⦃ r =>
      Grew nodes heap r.2 1 ∧ PlaceRep nodes r.2.cells.val r.1 ⟨Φ.extend op t jl, e⟩ ∧
        ((∃ f0, FrameRep nodes heap.cells.val f0 (Φ.extend op t jl)) → r.2 = heap) ⦄ := by
  by_cases hex : ∃ f0, FrameRep nodes heap.cells.val f0 (Φ.extend op t jl)
  · apply spec_mono (element_place_found heap operator frame thunk j expr Φ op t jl e hwf hprog hlen
      hΦ hop ht hj he hcap hex)
    intro r ⟨h1, h2⟩
    rw [h1]
    exact ⟨(Grew.refl hwf).mono (by omega), h2, fun _ => rfl⟩
  · apply spec_mono (element_place_spec heap operator frame thunk j expr Φ op t jl e hwf hprog hlen
      hΦ hop ht hj he hcap)
    intro r ⟨h1, h2⟩
    exact ⟨h1, h2, fun h => absurd h hex⟩

theorem lc_one_read_spec (p : eval.outcome.Place) :
    eval.steps_lists.one_read p ⦃ r => r.val = [p] ⦄ := by
  unfold eval.steps_lists.one_read
  exact s1_one_place p

end Lemma.Link.Lists
