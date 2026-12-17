module
public import Proofs.Query.RustCanonBuild
public import Proofs.Steps.ListsOperand
import all Aeneas.Data.List.List

/-! The walks of `Renamer::cell` and `all_below` of
`engine/src/core/eval/query/canon.rs`: the cells a cell holds, one at a time (`kid_count`, `kid_at`), and
the path of a walk in depth.

A cell holds only cells older than itself (`WfHeap`, its second part: `kidsAt_lt`), so the path of a
walk, where each cell is a kid of the one before it, strictly decreases (`chainKids_pairwise`), and
holds no more cells than the first one plus one (`pairwise_length_le`). The room of every push on the
path comes from the cell count, not from the cells the cells hold. Each cell of the walk is read by
`kid_count` and `kid_at`, which need only that the number of cells that cell holds fits in a `usize`
(`KidsFit`, given by `CellsSmall` (`kidsFit_of_small`) or by the old bound on `kidsSum`
(`kidsFit_of_kidsSum`)). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryCanon

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren

/-! ## The cells a cell holds -/

/-- The cells that the cell `p` of a heap holds, as `kids` gives them. -/
def kidsAt (heap : eval.heap.Heap) (p : Nat) : List Nat :=
  match heap.cells.val[p]? with
  | some c => cellKids heap c
  | none => []

/-- The number of cells that the cells below `n` hold. -/
def kidsSum (heap : eval.heap.Heap) (n : Nat) : Nat :=
  ((List.range n).map fun j => (kidsAt heap j).length).sum

theorem kidsSum_succ (heap : eval.heap.Heap) (n : Nat) :
    kidsSum heap (n + 1) = kidsSum heap n + (kidsAt heap n).length := by
  simp [kidsSum, List.range_succ]

theorem kidsSum_mono (heap : eval.heap.Heap) {m n : Nat} (h : m ≤ n) :
    kidsSum heap m ≤ kidsSum heap n := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [kidsSum_succ]; omega

theorem kidsAt_le (heap : eval.heap.Heap) {p n : Nat} (h : p < n) :
    (kidsAt heap p).length ≤ kidsSum heap n := by
  have := kidsSum_mono heap (show p + 1 ≤ n by omega)
  rw [kidsSum_succ] at this
  omega

theorem kidsAt_of {heap : eval.heap.Heap} {p : Nat} {c : eval.heap.Cell}
    (hc : heap.cells.val[p]? = some c) : kidsAt heap p = cellKids heap c := by
  unfold kidsAt; rw [hc]

/-- A cell holds only older cells: the heap invariant (`WfHeap`, its second part) read for
`kids`. -/
theorem kidsAt_lt {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    {p x : Nat} (hx : x ∈ kidsAt heap p) : x < p := by
  unfold kidsAt at hx
  split at hx
  · rename_i c hc
    apply hw.2.1 p c hc x
    cases c <;> first | exact hx | simp [cellKids] at hx
  · simp at hx

/-- The cell of a cell that stands for something, and its kids, in an extension of the heap. -/
theorem kids_transfer {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {H : eval.heap.Heap} (he : HeapExtends heap H)
    {p : Nat} {c : eval.heap.Cell} (hc : heap.cells.val[p]? = some c) :
    H.cells.val[p]? = some c ∧ cellKids H c = kidsAt heap p := by
  refine ⟨he.cell hc, ?_⟩
  unfold kidsAt
  rw [hc]
  simp only
  cases c
  case PathPush | Radical | Pair => rfl
  all_goals exact cellParts_extend he (hw.inv.index.spans hc)

/-! ## The room of one cell -/

/-- The number of cells that each cell below `n` whose kids `kids` reads holds, plus `e`, fits in a
`usize`: the room of `kid_count` (`e = 0`) and of the vectors of `build` (`e = 2`) for one cell. -/
def KidsFit (heap : eval.heap.Heap) (n e : Nat) : Prop :=
  ∀ j < n, ∀ c, heap.cells.val[j]? = some c → KidsOk heap c →
    (cellKids heap c).length + e ≤ Usize.max

theorem kidsFit_mono {heap : eval.heap.Heap} {n n' e e' : Nat} (h : KidsFit heap n e)
    (hn : n' ≤ n) (he : e' ≤ e) : KidsFit heap n' e' :=
  fun j hj c hc hk => (Nat.add_le_add_left he _).trans (h j (by omega) c hc hk)

/-- The old room of the renamer (on `kidsSum`) gives the room of each cell. -/
theorem kidsFit_of_kidsSum {heap : eval.heap.Heap} {n e : Nat}
    (h : kidsSum heap n + e ≤ Usize.max) : KidsFit heap n e := by
  intro j hj c hc _
  have := kidsAt_le heap hj
  rw [kidsAt_of hc] at this
  omega

theorem spanOf_length_le {α : Type} (xs : List (alloc.vec.Vec α)) (s : eval.heap.Span) :
    (spanOf xs s).length ≤ s.len.val := by
  unfold spanOf
  split
  · simp only [List.length_take]; omega
  · simp

private theorem cellKids_le_of_span {bound : Nat} {heap : eval.heap.Heap} (hs : CellsSmall heap) {j : Nat} {c : eval.heap.Cell}
    (hc : heap.cells.val[j]? = some c) (hk : KidsOk heap c)
    (keyed : ∀ r v, c = .Keyed r v → v.len.val ≤ bound) :
    (cellKids heap c).length ≤ 2^30 + bound := by
  have hsm := hs c (List.mem_of_getElem? hc)
  cases c <;> simp only [KidsOk] at hk
  case List sp =>
    have h1 := spanOf_length_le heap.ids.val sp
    simp only [cellKids, cellParts, CellSmall, spanIds, List.length_map] at hsm ⊢
    omega
  case Keyed r v =>
    have := keyed r v rfl
    have h1 := spanOf_length_le heap.rows.val r
    have h2 := spanOf_length_le heap.ids.val v
    simp only [cellKids, cellParts, CellSmall, spanIds, List.length_map,
      List.length_append] at hsm ⊢
    omega
  case Instance d p sp =>
    have h1 := spanOf_length_le heap.args.val sp
    simp only [cellKids, cellParts, CellSmall, List.length_map, List.length_cons] at hsm ⊢
    omega
  all_goals simp [cellKids, cellParts]
  all_goals omega

theorem cellKids_le {heap : eval.heap.Heap} (hs : CellsSmall heap) {j : Nat} {c : eval.heap.Cell}
    (hc : heap.cells.val[j]? = some c) (hk : KidsOk heap c) :
    (cellKids heap c).length ≤ 2^30 + 2^51 := by
  apply cellKids_le_of_span hs hc hk
  rintro r v rfl
  exact (hs _ (List.mem_of_getElem? hc)).2

/-- On a 64-bit platform a small heap (`CellsSmall`) gives the room of each cell: a cell holds at
most `2^30 + 2^51` cells. -/
theorem kidsFit_of_small {heap : eval.heap.Heap} (h64 : Usize.max = 2 ^ 64 - 1)
    (hs : CellsSmall heap) (n : Nat) : KidsFit heap n 2 := by
  intro j _ c hc hk
  have := cellKids_le hs hc hk
  omega

/-- The values of a keyed list occupy a single admitted ID chunk. -/
theorem kidsFit_of_stepRoom {heap : eval.heap.Heap} (room : HeapStepRoom heap)
    (hs : CellsSmall heap) (n : Nat) : KidsFit heap n 2 := by
  rcases room with wide | ⟨slack, ids, -, -⟩
  · rcases System.Platform.numBits_eq with h32 | h64
    · have h2 : UScalarTy.Usize.numBits = 32 := h32
      have : Usize.max = 2 ^ 32 - 1 := by simp [Usize.max, Usize.numBits, h2]
      unfold HeapRoom at wide
      omega
    · have h2 : UScalarTy.Usize.numBits = 64 := h64
      exact kidsFit_of_small (by simp [Usize.max, Usize.numBits, h2]) hs n
  intro j hj c hc hk
  have bound : (cellKids heap c).length ≤ 2^30 + 2^28 := by
    apply cellKids_le_of_span hs hc hk
    rintro r v rfl
    exact Lists.span_len_of_chunks ids hk.2
  omega

/-! ## `kid_count` and `kid_at` -/

/-- `kid_count`: the number of cells that a cell holds (`cellKids`), for a cell whose kids `kids`
reads and whose number of kids fits in a `usize`. -/
theorem kid_count_spec (heap : eval.heap.Heap) (id : Usize) {c : eval.heap.Cell}
    (hc : heap.cells.val[id.val]? = some c) (hk : KidsOk heap c)
    (hroom : (cellKids heap c).length ≤ Usize.max) :
    eval.query.canon.kid_count heap id ⦃ n => n.val = (cellKids heap c).length ⦄ := by
  unfold eval.query.canon.kid_count
  rw [vec_index_ok hc, bind_ok]
  cases c <;> simp only [KidsOk] at hk
  all_goals try (simp [cellKids, cellParts]; done)
  case List sp =>
    step with ids_of_spec heap sp hk as ⟨sl, hsl⟩
    simp [hsl, cellKids, cellParts, spanIds]
  case Keyed r v =>
    simp only [cellKids, cellParts, spanIds, List.length_append, List.length_map] at hroom
    step with rows_of_spec heap r hk.1 as ⟨rs, hrs⟩
    step with ids_of_spec heap v hk.2 as ⟨sl, hsl⟩
    step as ⟨n, hn⟩
    simp [hn, hrs, hsl, cellKids, cellParts, spanIds]
  case Instance d p sp =>
    simp only [cellKids, cellParts, List.length_cons, List.length_map] at hroom
    step with args_of_spec heap sp hk as ⟨ag, hag⟩
    step as ⟨n, hn⟩
    simp [hn, hag, cellKids, cellParts]
    omega

/-- `kid_at`: the cell at the index `k` of the cells that a cell holds (`cellKids`). -/
theorem kid_at_spec (heap : eval.heap.Heap) (id k : Usize) {c : eval.heap.Cell}
    (hc : heap.cells.val[id.val]? = some c) (hk : KidsOk heap c)
    (hkl : k.val < (cellKids heap c).length) :
    eval.query.canon.kid_at heap id k ⦃ x => (cellKids heap c)[k.val]? = some x.val ⦄ := by
  unfold eval.query.canon.kid_at
  rw [vec_index_ok hc, bind_ok]
  cases c <;> simp only [KidsOk] at hk
  all_goals simp only [cellKids, cellParts, List.length_nil, List.length_cons, List.length_map,
    List.length_append, spanIds] at hkl ⊢
  all_goals try omega
  case Range a b =>
    by_cases h0 : k = 0#usize
    · subst h0; simp
    · have h1 : k.val = 1 := by
        have : k.val ≠ 0 := fun h => h0 (by scalar_tac)
        omega
      simp [h0, h1]
  case List sp =>
    step with ids_of_spec heap sp hk as ⟨sl, hsl⟩
    have hl : k.val < sl.val.length := by rw [hsl]; simpa using hkl
    obtain ⟨x, hx⟩ : ∃ x, sl.val[k.val]? = some x := ⟨_, List.getElem?_eq_getElem hl⟩
    rw [slice_index_ok hx, spec_ok, ← hsl, List.getElem?_map, hx]
    rfl
  case Inst j =>
    have h0 : k.val = 0 := by omega
    simp [h0]
  case Keyed r v =>
    step with rows_of_spec heap r hk.1 as ⟨rs, hrs⟩
    have hrl : (spanOf heap.rows.val r).length = rs.val.length := by rw [hrs]
    by_cases hlt : k < Slice.len rs
    · have hlt' : k.val < rs.val.length := by simpa using hlt
      simp only [hlt, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, rs.val[k.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [slice_index_ok hx, bind_ok, spec_ok,
        List.getElem?_append_left (by simp only [List.length_map]; omega), List.getElem?_map,
        ← hrs, hx]
      rfl
    · have hge : rs.val.length ≤ k.val := by
        have : ¬ k.val < rs.val.length := by simpa using hlt
        omega
      simp only [hlt, ↓reduceIte]
      step with ids_of_spec heap v hk.2 as ⟨sl, hsl⟩
      step as ⟨i2, hi2⟩
      have hi2' : i2.val = k.val - rs.val.length := by first | omega | scalar_tac
      have hl : i2.val < sl.val.length := by
        rw [hsl]; omega
      obtain ⟨x, hx⟩ : ∃ x, sl.val[i2.val]? = some x := ⟨_, List.getElem?_eq_getElem hl⟩
      rw [slice_index_ok hx, spec_ok,
        List.getElem?_append_right (by simp only [List.length_map]; omega), List.getElem?_map,
        List.length_map, hrl, ← hi2', ← hsl, hx]
      rfl
  case Ready v =>
    have h0 : k.val = 0 := by omega
    simp [h0]
  case Pending e f =>
    have h0 : k.val = 0 := by omega
    simp [h0]
  case Instance d p sp =>
    by_cases h0 : k = 0#usize
    · subst h0; simp
    · have hk0 : k.val ≠ 0 := fun h => h0 (by scalar_tac)
      simp only [h0, ↓reduceIte]
      step with args_of_spec heap sp hk as ⟨ag, hag⟩
      step as ⟨i, hi⟩
      have hi' : i.val = k.val - 1 := by omega
      have hl : i.val < ag.val.length := by rw [hag]; omega
      obtain ⟨a, ha⟩ : ∃ a, ag.val[i.val]? = some a := ⟨_, List.getElem?_eq_getElem hl⟩
      rw [slice_index_ok ha, bind_ok, spec_ok]
      obtain ⟨k', hk'⟩ : ∃ k', k.val = k' + 1 := ⟨k.val - 1, by omega⟩
      rw [hk', List.getElem?_cons_succ, List.getElem?_map, ← hag,
        show k' = i.val by omega, ha]
      rfl
  case FrameRoot j o =>
    have h0 : k.val = 0 := by omega
    simp [h0]
  case Frame j o b p =>
    by_cases h0 : k = 0#usize
    · subst h0; simp
    · by_cases h1 : k = 1#usize
      · subst h1; simp
      · have h2 : k.val = 2 := by
          have a : k.val ≠ 0 := fun h => h0 (by scalar_tac)
          have b : k.val ≠ 1 := fun h => h1 (by scalar_tac)
          omega
        simp [h0, h1, h2]

/-! ## Paths of cells that strictly decrease -/

/-- A list of cells that strictly decrease, all at most `b`, has at most `b + 1` cells. -/
theorem pairwise_length_le :
    ∀ {l : List Nat} {b : Nat}, l.Pairwise (fun x y => y < x) → (∀ x ∈ l, x ≤ b) →
      l.length ≤ b + 1
  | [], _, _, _ => by simp
  | x :: xs, b, hp, hb => by
    rw [List.pairwise_cons] at hp
    have hx := hb x (by simp)
    cases xs with
    | nil => simp
    | cons y ys =>
      have hy := hp.1 y (by simp)
      have := pairwise_length_le (b := x - 1) hp.2 (fun z hz => by
        have := hp.1 z hz; omega)
      simp only [List.length_cons] at this ⊢
      omega

end Lemma.Link.QueryCanon
