module
public import Proofs.Steps.ListsElement
public import Proofs.Heap.Complete

/-! Package S3 (part A): the lazy list rules intern the frame and the thunk of an element when they
read it. The elements that an earlier read reached are in the heap already (the places of the memo
are represented in the heap), and `Heap::intern` of a cell that the heap has finds it and adds no
cell: `intern_found`, `frame_extend_found`, `element_place_found`, `element_found`. The versions
that do not know the cell is there are `element_spec` (`ListsElement`) and `element_place_spec`
(at most one cell more). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

/-- `Heap::intern` of a cell that the heap has: the heap is unchanged, and the id is a cell equal to
it. -/
theorem intern_found (heap : eval.heap.Heap) (cell : eval.heap.Cell)
    (hlen : heap.cells.val.length < Usize.max)
    (hsame : ∀ c ∈ heap.cells.val, eval.heap.same_cell c cell ⦃ r => r = true ↔ c = cell ⦄)
    (hmem : ∃ j : Nat, heap.cells.val[j]? = some cell) :
    eval.heap.Heap.intern heap cell ⦃ r => r.2 = heap ∧ heap.cells.val[r.1.val]? = some cell ⦄ := by
  apply spec_mono (intern_cases heap cell hlen hsame)
  intro r hr
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact ⟨h2, h1⟩
  · obtain ⟨j, hj⟩ := hmem
    exact absurd rfl (h3 _ (List.mem_of_getElem? hj))

/-- A frame with a binder more holds the thunk of the binder. -/
theorem frameRep_extend_thunk {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {f : Nat}
    {Φ : Frame} {op : Expr} {t : Ir.Thunk} {j : Nat} (h : FrameRep nodes cs f (Φ.extend op t j)) :
    ∃ t0, ThunkRep nodes cs t0 t := by
  cases h with
  | mk hc hi hb ho =>
    generalize ‹alloc.vec.Vec eval.heap.Bind›.val = l at hb
    cases hb with
    | cons ht hj he hr => exact ⟨_, ht⟩

/-- `frame_extend` when the heap has the frame that it makes: the heap is unchanged. -/
theorem frame_extend_found {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (frame operator thunk j : Usize) (Φ : Frame) (op : Expr) (t : Ir.Thunk) (jl : Nat)
    (hwf : WfHeap nodes heap.cells.val) (hprog : WfExprs nodes)
    (hlen : heap.cells.val.length < Usize.max)
    (hΦ : FrameRep nodes heap.cells.val frame.val Φ) (hop : ExprRep nodes operator.val op)
    (ht : ThunkRep nodes heap.cells.val thunk.val t) (hj : NatRep j jl)
    (hcap : ∀ i bs o, heap.cells.val[frame.val]? = some (.Frame i bs o) →
      bs.val.length < Usize.max)
    (hex : ∃ f0, FrameRep nodes heap.cells.val f0 (Φ.extend op t jl)) :
    eval.cells.frame_extend heap frame operator thunk j ⦃ r =>
      r.2 = heap ∧ FrameRep nodes heap.cells.val r.1.val (Φ.extend op t jl) ⦄ := by
  cases hΦ with
  | mk h hi hb ho =>
    rename_i ij bs o I bl ol
    unfold eval.cells.frame_extend
    rw [given_index_cell heap frame _ h]
    simp only [Std.bind_ok]
    step as ⟨binds, hbinds⟩
    have hbl := hcap ij bs o h
    step with frame_extend_loop_spec bs binds [⟨thunk, j, operator⟩] 0#usize (by simp)
      (by simp; omega) (by simp [hbinds]) as ⟨binds1, hb1⟩
    have hb0 : ∀ b ∈ binds1.val, b.thunk.val < heap.cells.val.length := by
      intro b hb'
      rw [hb1] at hb'
      rcases List.mem_append.mp hb' with hb' | hb'
      · simp at hb'; subst hb'; exact thunk_lt ht
      · exact bindsRep_lt _ _ hb b hb'
    have hbinds1 : BindsRep nodes heap.cells.val binds1.val
        (((t, jl), op) :: bl) := by
      rw [hb1]
      exact .cons ht hj hop hb
    have hparts : ∀ x ∈ cellParts (eval.heap.Cell.Frame ij binds1 o), x < heap.cells.val.length := by
      intro x hx
      simp only [cellParts, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨b, hb', rfl⟩
      · exact instance_lt hi
      · exact hb0 b hb'
    have hmem : ∃ j' : Nat, heap.cells.val[j']? = some (eval.heap.Cell.Frame ij binds1 o) := by
      obtain ⟨f0, hf0⟩ := hex
      have hnew : FrameRep nodes (heap.cells.val ++ [eval.heap.Cell.Frame ij binds1 o]) heap.cells.val.length
          (Frame.extend (.mk I bl ol) op t jl) :=
        .mk (by simp) (instanceMono ⟨[eval.heap.Cell.Frame ij binds1 o], rfl⟩ hi)
          (bindsMono ⟨[eval.heap.Cell.Frame ij binds1 o], rfl⟩ _ _ hbinds1) ho
      have hf0' : FrameRep nodes (heap.cells.val ++ [eval.heap.Cell.Frame ij binds1 o]) f0 (Frame.extend (.mk I bl ol) op t jl) :=
        frameMono ⟨[eval.heap.Cell.Frame ij binds1 o], rfl⟩ hf0
      exact ⟨f0, HeapSpec.frame_complete hwf hprog hparts hnew (frame_lt hf0) hf0'⟩
    apply spec_mono (intern_found heap (eval.heap.Cell.Frame ij binds1 o) hlen
      (fun c _ => same_cell_frame c ij binds1 o) hmem)
    intro r ⟨hr2, hr⟩
    refine ⟨hr2, ?_⟩
    exact .mk hr hi hbinds1 ho

/-- The place of an expression in the frame of an element, when it is made: at most one new cell. -/
theorem element_place_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (operator frame thunk j expr : Usize) (Φ : Frame) (op : Expr) (t : Ir.Thunk) (jl : Nat)
    (e : Expr) (hwf : WfHeap nodes heap.cells.val) (hprog : WfExprs nodes)
    (hlen : heap.cells.val.length < Usize.max)
    (hΦ : FrameRep nodes heap.cells.val frame.val Φ) (hop : ExprRep nodes operator.val op)
    (ht : ThunkRep nodes heap.cells.val thunk.val t) (hj : NatRep j jl)
    (he : ExprRep nodes expr.val e)
    (hcap : ∀ i bs o, heap.cells.val[frame.val]? = some (.Frame i bs o) →
      bs.val.length < Usize.max) :
    eval.reads.element_place heap operator frame thunk j expr ⦃ r =>
      Grew nodes heap r.2 1 ∧ PlaceRep nodes r.2.cells.val r.1 ⟨Φ.extend op t jl, e⟩ ⦄ := by
  unfold eval.reads.element_place
  have hfe := frame_extend_spec heap frame operator thunk j Φ op t jl hwf hprog hlen hΦ hop ht hj hcap
  step with hfe as ⟨f, h2, hg, hfr⟩
  exact ⟨hg, hfr, he⟩

/-- The place of an expression in the frame of an element, when the heap has the frame: the heap is
unchanged. -/
theorem element_place_found {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (operator frame thunk j expr : Usize) (Φ : Frame) (op : Expr) (t : Ir.Thunk) (jl : Nat)
    (e : Expr) (hwf : WfHeap nodes heap.cells.val) (hprog : WfExprs nodes)
    (hlen : heap.cells.val.length < Usize.max)
    (hΦ : FrameRep nodes heap.cells.val frame.val Φ) (hop : ExprRep nodes operator.val op)
    (ht : ThunkRep nodes heap.cells.val thunk.val t) (hj : NatRep j jl)
    (he : ExprRep nodes expr.val e)
    (hcap : ∀ i bs o, heap.cells.val[frame.val]? = some (.Frame i bs o) →
      bs.val.length < Usize.max)
    (hex : ∃ f0, FrameRep nodes heap.cells.val f0 (Φ.extend op t jl)) :
    eval.reads.element_place heap operator frame thunk j expr ⦃ r =>
      r.2 = heap ∧ PlaceRep nodes heap.cells.val r.1 ⟨Φ.extend op t jl, e⟩ ⦄ := by
  unfold eval.reads.element_place
  have hfe := frame_extend_found heap frame operator thunk j Φ op t jl hwf hprog hlen hΦ hop ht hj
    hcap hex
  step with hfe as ⟨f, h2, hr2, hfr⟩
  subst hr2
  exact ⟨rfl, hfr, he⟩

/-- The thunk of the element `k` when the heap has a thunk that stands for it: the heap is
unchanged. -/
theorem element_found {nodes : List ir.program.Node} (heap : eval.heap.Heap) (value k : Usize)
    (x : Value) (ts : List Ir.Thunk) (hwf : WfHeap nodes heap.cells.val)
    (hlen : heap.cells.val.length < Usize.max)
    (hx : ValueRep nodes heap.cells.val value.val x) (hts : x.asList? = some ts)
    (hk : k.val < ts.length) (hex : ∃ t0, ThunkRep nodes heap.cells.val t0 ts[k.val]) :
    eval.cells.element heap value k ⦃ r =>
      r.2 = heap ∧ ThunkRep nodes heap.cells.val r.1.val ts[k.val] ⦄ := by
  cases hx
  case bool h => simp [Value.asList?] at hts
  case num hq hv h => simp [Value.asList?] at hts
  case amt hv hq hm h => simp [Value.asList?] at hts
  case text hp h => simp [Value.asList?] at hts
  case range hx hy h => simp [Value.asList?] at hts
  case inst hj h => simp [Value.asList?] at hts
  case list tv ts' ht h =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    unfold eval.cells.element; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok]
    have hl := ht.length_eq
    simp only [ids, List.length_map] at hl
    have hlt : k.val < tv.val.length := by omega
    have hlk : k < alloc.vec.Vec.len tv := by
      show k.val < (alloc.vec.Vec.len tv).val
      simpa [alloc.vec.Vec.len] using hlt
    simp only [massert, hlk, ↓reduceIte, Std.bind_ok]
    rw [vec_index_ok tv k _ (List.getElem?_eq_getElem hlt)]
    simp only [Std.bind_ok, spec_ok]
    refine ⟨trivial, ?_⟩
    have := (List.forall₂_iff_get.mp ht).2 k.val (by simpa [ids] using hlt) (by omega)
    simpa [ids] using this
  case keyed rows rl hr h =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    unfold eval.cells.element; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok]
    have hl := rowsRep_length rows.val rl hr
    have hk' : k.val < rl.length := by simpa using hk
    have hlt : k.val < rows.val.length := by omega
    have hlk : k < alloc.vec.Vec.len rows := by
      show k.val < (alloc.vec.Vec.len rows).val
      simpa [alloc.vec.Vec.len] using hlt
    simp only [massert, hlk, ↓reduceIte, Std.bind_ok]
    rw [vec_index_ok rows k _ (List.getElem?_eq_getElem hlt)]
    simp only [Std.bind_ok]
    obtain ⟨I, ks, hrl, hI⟩ := rowsRep_get rows.val rl hr k.val rows.val[k.val]
      (List.getElem?_eq_getElem hlt)
    have hget : (rl.map fun r => Thunk.ready (Value.inst r.1))[k.val] = Thunk.ready (Value.inst I) := by
      have := List.getElem?_eq_getElem hk'
      rw [hrl] at this
      simp only [List.getElem_map]
      have h2 := Option.some.inj this
      rw [← h2]
    obtain ⟨t0, ht0⟩ := hex
    rw [hget] at ht0
    -- the thunk and the value of the instance that the heap has
    cases ht0 with
    | @ready _ v0 _ hr0 hv0 =>
      cases hv0 with
      | @inst _ j0 _ hi0 hj0 =>
        have hjj : j0 = rows.val[k.val].instance :=
          UScalar.eq_of_val_eq (hwf.2.2.2.2.2.1 _ _ _ hj0 hI)
        rw [hjj] at hi0 hj0
        generalize rows.val[k.val].instance = j0 at *
        have hsame : ∀ c ∈ heap.cells.val, eval.heap.same_cell c (.Inst j0) ⦃ r => r = true ↔ c = .Inst j0 ⦄ :=
          fun c _ => same_cell_inst c j0
        unfold eval.cells.value_inst
        step with intern_found heap (.Inst j0) hlen hsame ⟨_, hi0⟩ as ⟨v1, h1, hr1, hc1⟩
        have e1 := hr1.symm
        subst e1
        have hvr : ValueRep nodes heap.cells.val v1.val (.inst I) := .inst hc1 hI
        have hv0' : ValueRep nodes heap.cells.val v0.val (.inst I) := .inst hi0 hj0
        have hvv : v1 = v0 := UScalar.eq_of_val_eq (hwf.2.2.2.1 _ _ _ hvr hv0')
        subst hvv
        unfold eval.cells.thunk_ready
        have hsame2 : ∀ c ∈ heap.cells.val, eval.heap.same_cell c (.Ready v1) ⦃ r => r = true ↔ c = .Ready v1 ⦄ :=
          fun c _ => same_cell_ready c v1
        step with intern_found heap (.Ready v1) hlen hsame2 ⟨_, hr0⟩ as ⟨t2, hr2, hc2⟩
        exact ⟨hr2, by rw [hget]; exact .ready hc2 hv0'⟩

end Lemma.Link.Lists
