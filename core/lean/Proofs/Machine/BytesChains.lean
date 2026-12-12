module
public import Proofs.Machine.Bytes
public import Proofs.Steps.StepRaise
public import Proofs.Steps.GivenPath
public import Proofs.Steps.KeyedRows

/-! Package M (the machine): the vectors of the loops of `step` and of the heap functions that no
earlier bytes fact bounds (the kinds K1 and K3 of the classification in the notes).

- **K1, a chain of earlier cells**: the parts of a key (`path_segments`) and the binders of a
  frame (`frame_binds`, and `frame_positions`, `frame_enclosing` over them). Every link is a cell
  with a smaller id, so the chain is shorter than the heap, whose cells fit in bytes
  (`HeapBytes`). Its items are no larger than a cell.
- **K3, the rows and values of a table that `unique` or `index` builds**: one row per item of the
  operand list (`parse_rows`), at most `2 ^ 30`; values at most `2 ^ 51` (the bounds of a
  `Keyed` cell, `CellSmall`). Both fit at the size of a cell. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

/-- The size in bytes of a `Seg`, a part of a key (Rust `size_of::<Seg>()`, pinned by the size test
of the heap). -/
def segBytes : Nat := 16

/-- The size in bytes of a `Bind`, a binder of a frame (Rust `size_of::<Bind>()`, pinned by the size
test of the heap). -/
def bindBytes : Nat := 24

/-- A `Vec` with fewer items than the heap has cells, of items no larger than a cell, fits in bytes
when the heap does. -/
theorem fits_below_cells {heap : eval.heap.Heap} (hb : HeapBytes heap) {n b : Nat}
    (hn : n < heap.cells.val.length) (hsz : b ≤ cellBytes) : VecFits n b :=
  VecFits.mono hb.1 (Nat.le_of_lt hn) hsz

/-! ## K1: chains of earlier cells -/

/-- **`path_segments`, first loop**: every state of the loop (`gv_segments_loop0`: the parts
pushed and the current id sum to at most the id of the path) has a `back` that fits in bytes. -/
theorem segments_back_fits {heap : eval.heap.Heap} (hb : HeapBytes heap) {q : Usize}
    (hq : q.val < heap.cells.val.length) (back : alloc.vec.Vec eval.heap.Seg) (current : Usize)
    (h : back.val.length + current.val ≤ q.val) : VecFits back.val.length segBytes :=
  fits_below_cells hb (by omega) (by simp [segBytes, cellBytes])

/-- **`path_segments`, second loop**: every state of the loop (`gv_segments_loop1`: `forward` is the
reverse of a suffix of `back`) has a `forward` that fits in bytes. -/
theorem segments_forward_fits {heap : eval.heap.Heap} (hb : HeapBytes heap) {q : Usize}
    (hq : q.val < heap.cells.val.length) (back forward : alloc.vec.Vec eval.heap.Seg) (i : Usize)
    (hback : back.val.length ≤ q.val) (hf : forward.val = (back.val.drop i.val).reverse) :
    VecFits forward.val.length segBytes := by
  have : forward.val.length ≤ back.val.length := by rw [hf]; simp
  exact fits_below_cells hb (by omega) (by simp [segBytes, cellBytes])

/-- A key is no longer than the id of its cell, so its parts fit in bytes: the result of
`path_segments` (`GvPathSegments`). -/
theorem path_parts_fit {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (hb : HeapBytes heap) {i : Nat} {k : Key} (h : PathRep heap i k) :
    VecFits k.length segBytes := by
  have hle : k.length ≤ i := by
    induction h with
    | nil => simp
    | @push i p s k g hc hp hs ih =>
      have := hw.2.1 _ _ hc p.val (by simp [cellParts])
      simp only [List.length_append, List.length_singleton]
      omega
  exact fits_below_cells hb (by have := Lists.path_lt h; omega) (by simp [segBytes, cellBytes])

/-- **`frame_binds`**: a frame has fewer binders than its id (`s1_frame_bound_le`), so every state
of the loop, whose `acc` is a prefix of the binders, and the result fit in bytes. -/
theorem frame_binders_fit {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (hb : HeapBytes heap) {f : Nat} {Φ : Frame}
    (h : FrameRep nodes heap f Φ) {n : Nat} (hn : n ≤ Φ.bound.length) : VecFits n bindBytes := by
  have hle := s1_frame_bound_le hw.2.1 f h
  have hlt := Lists.frame_lt h
  exact fits_below_cells hb (by omega) (by simp [bindBytes, cellBytes])

/-- **`frame_positions`, `frame_enclosing`**: one item per binder, of at most 16 bytes (`usize`,
`Enclosing`, `enclosingBytes`): every state and the result fit in bytes. -/
theorem frame_items_fit {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (hb : HeapBytes heap) {f : Nat} {Φ : Frame}
    (h : FrameRep nodes heap f Φ) {n : Nat} (hn : n ≤ Φ.bound.length) :
    VecFits n enclosingBytes := by
  have hle := s1_frame_bound_le hw.2.1 f h
  have hlt := Lists.frame_lt h
  exact fits_below_cells hb (by omega) (by simp [enclosingBytes, cellBytes])

/-! ## K3: the rows and values of a table that is built -/

/-- The rows that `Program.parseRows` returns are at most the values it parses: each row takes its
instance and its values. -/
theorem parseRows_length_le (P : Program) (xs : List Value) (rl : List (Instance × List Value))
    (h : P.parseRows xs.length xs = some rl) : rl.length ≤ xs.length := by
  have hs := kd_pr_length P xs.length xs rl (le_refl _) h
  have : rl.length ≤ (rl.map fun r => r.2.length + 1).sum := by
    clear hs h
    induction rl with
    | nil => simp
    | cons r rl ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  omega

/-- **`parse_rows`**: the rows it returns are at most its values (`kd_parse_rows_spec`), so with at
most `2 ^ 30` values (the items of a `List` cell, `CellSmall`) they fit in bytes. -/
theorem parse_rows_fit (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (P : Program)
    (hp : ProgramRep ctx.program P) (vs : Slice Usize) (xs : List Value)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) (hn : vs.val.length ≤ 2 ^ 30) :
    eval.keyed.parse_rows ctx heap vs ⦃ r =>
      ∀ rows, r = some rows → rows.val.length ≤ vs.val.length ∧ VecFits rows.val.length rowBytes ⦄ := by
  refine spec_mono (kd_parse_rows_spec ctx heap P hp vs xs hvs) (fun r hr => ?_)
  intro rows hrows
  subst hrows
  have hlen : xs.length = vs.val.length := by
    have := hvs.length_eq
    simpa using this.symm
  cases hP : P.parseRows xs.length xs with
  | none => rw [hP] at hr; exact hr.elim
  | some rows' =>
    rw [hP] at hr
    obtain ⟨hR, -⟩ := hr
    have h1 := kd_rowsRep_length hR
    have h2 := parseRows_length_le P xs rows' hP
    have hle : rows.val.length ≤ vs.val.length := by omega
    refine ⟨hle, ?_⟩
    unfold VecFits isizeMax rowBytes
    omega

/-- **K3a**: a vector with one item per row of a table that is built, at most `2 ^ 30`, of items no
larger than a cell, fits in bytes (`starts`, `of_kind`, `kept`, `groups`, `marked`,
`conflicting`, the `reqs` of the conflicting rows). -/
theorem rows_vec_fits {n b : Nat} (hn : n ≤ 2 ^ 30) (hb : b ≤ cellBytes) : VecFits n b := by
  unfold VecFits isizeMax
  unfold cellBytes at hb
  have : (2 * n + 4) * b ≤ (2 * 2 ^ 30 + 4) * 96 := Nat.mul_le_mul (by omega) hb
  omega

/-- **K3b**: a vector with one item per value or key part of a table that is built, at most
`2 ^ 51` (the values of a `Keyed` cell, `CellSmall`), of items no larger than a cell, fits in
bytes (`parts`, `marks`, the `reqs` of the empty parts, the outcomes of the items). -/
theorem values_vec_fits {n b : Nat} (hn : n ≤ 2 ^ 51) (hb : b ≤ cellBytes) : VecFits n b := by
  unfold VecFits isizeMax
  unfold cellBytes at hb
  have : (2 * n + 4) * b ≤ (2 * 2 ^ 51 + 4) * 96 := Nat.mul_le_mul (by omega) hb
  omega

end Lemma.Machine
