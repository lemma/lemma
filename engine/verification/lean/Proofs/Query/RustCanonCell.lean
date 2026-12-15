module
public import Proofs.Machine.History
public import Proofs.Query.RustCanonWalk
public import Proofs.Query.RoomLedger
import all Aeneas.Data.List.List

/-! Part C4 of goal 5, `Renamer::cell` and `Renamer::place` of `engine/src/core/eval/query/canon.rs`: the
swap of a cell, by a walk in depth over the cells not yet swapped, memoised.

The walk keeps only its path: the cells from the cell to the one on top, each with the index of its
next kid (`path`, `next`). Each cell of the path is a kid of the one before it, at the index before
its next one, and not in the memo; the kids before that index are in the memo (`FramesTo`), and so
are those of the top before its next index. A cell holds only older cells, so the path strictly
decreases (`framesTo_lt`) and holds at most `id + 1` cells: the room of each push is the cell
count. A turn either moves past a kid the memo has, pushes a kid the memo has not, or, once every
kid of the top is in the memo, builds the top (`build_spec`), adds it to the memo and pops it. The
measure, the cells up to the cell that the memo has not, then the cells the path could still hold,
then the kids of the path still to look at, decreases. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryCanon

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren

/-! ## The cells the memo has not -/

/-- The number of cells below `n` that the memo of a swap has not. -/
def missing (r : eval.query.canon.Renamer) (s : eval.query.canon.Swap) (n : Nat) : Nat :=
  ((List.range n).filter fun j => (memoGet r s j).isNone).length

theorem missing_succ (r : eval.query.canon.Renamer) (s : eval.query.canon.Swap) (n : Nat) :
    missing r s (n + 1) = missing r s n + (if (memoGet r s n).isNone then 1 else 0) := by
  unfold missing
  rw [List.range_succ, List.filter_append]
  cases h : (memoGet r s n).isNone <;> simp [h]

theorem missing_eq {r r' : eval.query.canon.Renamer} {s : eval.query.canon.Swap} :
    ∀ {n : Nat}, (∀ j < n, memoGet r' s j = memoGet r s j) → missing r' s n = missing r s n
  | 0, _ => rfl
  | n + 1, h => by
    rw [missing_succ, missing_succ, h n (by omega), missing_eq (fun j hj => h j (by omega))]

theorem missing_le (r : eval.query.canon.Renamer) (s : eval.query.canon.Swap) (n : Nat) :
    missing r s n ≤ n :=
  (List.length_filter_le _ _).trans (by simp)

theorem missing_pos {r : eval.query.canon.Renamer} {s : eval.query.canon.Swap} {t n : Nat}
    (ht : memoGet r s t = none) (hn : t < n) : 1 ≤ missing r s n := by
  unfold missing
  apply List.length_pos_of_mem (a := t)
  simp [ht, hn]

/-- Adding the cell `t` to the memo lowers the number by one. -/
theorem missing_add {r r' : eval.query.canon.Renamer} {s : eval.query.canon.Swap} {t : Nat}
    (hsame : ∀ j, j ≠ t → memoGet r' s j = memoGet r s j) (hn : memoGet r s t = none)
    (hs : memoGet r' s t ≠ none) : ∀ n, t < n → missing r' s n + 1 = missing r s n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [missing_succ, missing_succ]
    by_cases e : n = t
    · subst e
      have h1 : missing r' s n = missing r s n :=
        missing_eq fun j hj => hsame j (by omega)
      rw [h1, hn]
      cases hx : memoGet r' s n
      · exact absurd hx hs
      · simp
    · rw [hsame n e, ← missing_add hsame hn hs n (by omega)]
      omega

/-- The memo after `KeyTable::insert` of the key of a swap and a cell. -/
theorem memoGet_insert {r : eval.query.canon.Renamer} {s : eval.query.canon.Swap} {top x : Usize}
    {p : Bool × eval.table.KeyTable}
    (h : Inserted r.memo (if s.a ≤ s.b then (s.a, s.b, top) else (s.b, s.a, top)) x p) (j : Nat) :
    memoGet { memo := p.2 } s j = (memoGet r s j).or (if top.val = j then some x.val else none) := by
  unfold memoGet memoKey
  rw [keyGet_inserted h]
  by_cases hab : s.a ≤ s.b
  · have h' : s.a.val ≤ s.b.val := by scalar_tac
    simp [hab, h']
  · have h' : ¬ s.a.val ≤ s.b.val := by scalar_tac
    simp [hab, h']

/-! ## Reaching cells -/

/-- The cell `j` is the cell `i` or, at any depth, a cell that `kids` gives for it. -/
inductive Reach (heap : eval.heap.Heap) : Nat → Nat → Prop where
  | refl (i : Nat) : Reach heap i i
  | step {i k j : Nat} {c : eval.heap.Cell} (hc : heap.cells.val[i]? = some c)
      (hk : k ∈ cellKids heap c) (hr : Reach heap k j) : Reach heap i j

theorem reach_snoc {heap : eval.heap.Heap} {i m k : Nat} {c : eval.heap.Cell} (h : Reach heap i m)
    (hc : heap.cells.val[m]? = some c) (hk : k ∈ cellKids heap c) : Reach heap i k := by
  revert hc hk
  induction h with
  | refl => intro hc hk; exact .step hc hk (.refl _)
  | step hc' hk' _ ih => intro hc hk; exact .step hc' hk' (ih hc hk)

/-- A kid of a cell, as `kidsAt` gives it, then any cell it reaches. -/
theorem reach_kid {heap : eval.heap.Heap} {i u j : Nat} (hk : u ∈ kidsAt heap i)
    (hr : Reach heap u j) : Reach heap i j := by
  unfold kidsAt at hk
  split at hk
  · rename_i c hc
    exact .step hc hk hr
  · simp at hk

/-- A cell reaches only cells at most itself: a cell holds only older cells. -/
theorem reach_le {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    {i j : Nat} (h : Reach heap i j) : j ≤ i := by
  induction h with
  | refl => exact le_refl _
  | step hc hk _ ih =>
    have := kidsAt_lt hw (show _ ∈ kidsAt heap _ by rw [kidsAt_of hc]; exact hk)
    omega

/-- The keys of the cells that the cell `id` reaches are at most `Kp` long. -/
def PathsLe (heap : eval.heap.Heap) (id Kp : Nat) : Prop :=
  ∀ j, Reach heap id j → ∀ k, PathRep heap j k → k.length ≤ Kp

/-- A cell reaches only cells at most itself, whose keys are no longer than their ids. -/
theorem pathsLe_self {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (id : Nat) : PathsLe heap id id :=
  fun _ hr _ hk => (pathRep_length_le hw hk).trans (reach_le hw hr)

/-! ## The cells the memo has not, among those the cell reaches -/

/-- A filter that drops one member more. -/
theorem filter_length_add {l : List Nat} {f g : Nat → Bool} {t : Nat} (hnd : l.Nodup)
    (ht : t ∈ l) (hfg : ∀ j ∈ l, j ≠ t → f j = g j) (hf : f t = false) (hg : g t = true) :
    (l.filter f).length + 1 = (l.filter g).length := by
  induction l with
  | nil => simp at ht
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    by_cases e : a = t
    · subst e
      have hc : l.filter f = l.filter g := List.filter_congr fun j hj =>
        hfg j (List.mem_cons_of_mem _ hj) (fun h => hnd.1 (h ▸ hj))
      simp [hf, hg, hc]
    · have ht' : t ∈ l := by
        rcases List.mem_cons.mp ht with h | h
        · exact absurd h.symm e
        · exact h
      have ha := hfg a (by simp) e
      have := ih hnd.2 ht' (fun j hj hjt => hfg j (List.mem_cons_of_mem _ hj) hjt)
      cases hga : g a <;> simp [ha, hga, this]

open Classical in
/-- The number of cells that the cell `id` reaches (in `H0`) and the memo of a swap has not. -/
noncomputable def missingR (r : eval.query.canon.Renamer) (s : eval.query.canon.Swap)
    (H0 : eval.heap.Heap) (id : Nat) : Nat :=
  ((List.range (id + 1)).filter fun j => decide (Reach H0 id j) && (memoGet r s j).isNone).length

theorem missingR_le (r : eval.query.canon.Renamer) (s : eval.query.canon.Swap)
    (H0 : eval.heap.Heap) (id : Nat) : missingR r s H0 id ≤ id + 1 :=
  (List.length_filter_le _ _).trans (by simp)

theorem missingR_pos {r : eval.query.canon.Renamer} {s : eval.query.canon.Swap}
    {H0 : eval.heap.Heap} {id t : Nat} (ht : Reach H0 id t) (htid : t ≤ id)
    (hn : memoGet r s t = none) : 1 ≤ missingR r s H0 id := by
  unfold missingR
  apply List.length_pos_of_mem (a := t)
  simp [ht, hn]
  omega

/-- Adding a cell that the cell reaches to the memo lowers the number by one. -/
theorem missingR_add {r r' : eval.query.canon.Renamer} {s : eval.query.canon.Swap}
    {H0 : eval.heap.Heap} {id t : Nat}
    (hsame : ∀ j, j ≠ t → memoGet r' s j = memoGet r s j) (hn : memoGet r s t = none)
    (hs : memoGet r' s t ≠ none) (ht : Reach H0 id t) (htid : t ≤ id) :
    missingR r' s H0 id + 1 = missingR r s H0 id := by
  unfold missingR
  refine filter_length_add List.nodup_range (by simp; omega) (fun j _ hj => by rw [hsame j hj])
    ?_ ?_
  · cases h : memoGet r' s t
    · exact absurd h hs
    · simp
  · simp [ht, hn]

/-! ## The keys of the memo -/

/-- The key of the memo of a swap and a cell, as numbers. -/
theorem key_vals (s : eval.query.canon.Swap) (top : Usize) :
    ((if s.a ≤ s.b then (s.a, s.b, top) else (s.b, s.a, top)).1.val,
      (if s.a ≤ s.b then (s.a, s.b, top) else (s.b, s.a, top)).2.1.val,
      (if s.a ≤ s.b then (s.a, s.b, top) else (s.b, s.a, top)).2.2.val) = memoKey s top.val := by
  unfold memoKey
  by_cases h : s.a ≤ s.b
  · have h' : s.a.val ≤ s.b.val := by scalar_tac
    simp [h, h']
  · have h' : ¬ s.a.val ≤ s.b.val := by scalar_tac
    simp [h, h']

/-- A table with an entry of a key has a value for it. -/
theorem keyGet_of_mem {t : eval.table.KeyTable} {e : eval.table.KeyEntry}
    (he : e ∈ t.entries.val) : keyGet t e.key.1.val e.key.2.1.val e.key.2.2.val ≠ none := by
  unfold keyGet
  intro h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  exact h e he (by simp)

/-- Adding the swap of a cell the memo has not adds one entry, of its key. -/
theorem inserted_absent {kt : eval.table.KeyTable} {s : eval.query.canon.Swap} {top x : Usize}
    {p : Bool × eval.table.KeyTable} (hn : memoGet { memo := kt } s top.val = none)
    (hins : Inserted kt (if s.a ≤ s.b then (s.a, s.b, top) else (s.b, s.a, top)) x p) :
    p.2.entries.val.length = kt.entries.val.length + 1 ∧
      RoomLedger.tableKeys p.2 = RoomLedger.tableKeys kt ++ [memoKey s top.val] := by
  obtain ⟨added, t'⟩ := p
  rcases hins with ⟨-, -, he⟩ | ⟨-, ⟨e, he, hek⟩, -⟩
  · simp only at he ⊢
    refine ⟨by simp [he], ?_⟩
    rw [← key_vals s top]
    simp [RoomLedger.tableKeys, he]
  · exfalso
    have h1 := keyGet_of_mem he
    rw [hek, keyGet_key] at h1
    exact h1 hn

/-! ## The loop of `cell` -/

/-- What the loop of `cell` keeps of the heap and the memo, from the heap `H0` and the memo `r0`
it starts with: each cell the memo has not adds at most `B` cells and one entry. -/
def CellGrows (nodes : List ir.program.Node) (H0 : eval.heap.Heap)
    (r0 : eval.query.canon.Renamer) (s : eval.query.canon.Swap) (id B : Nat)
    (r : eval.query.canon.Renamer) (H : eval.heap.Heap) : Prop :=
  HeapExtends H0 H ∧ WfHeap nodes H ∧ RenamerRep nodes H r ∧
    (∀ a b i v, keyGet r0.memo a b i = some v → keyGet r.memo a b i = some v) ∧
    H.cells.val.length + missing r s (id + 1) * B ≤
      H0.cells.val.length + missing r0 s (id + 1) * B ∧
    r.memo.entries.val.length + missing r s (id + 1) ≤
      r0.memo.entries.val.length + missing r0 s (id + 1) ∧
    NewKidsLe H0 H (kidsSum H0 (id + 1)) ∧ (CellsSmall H0 → CellsSmall H)

/-- The ledger of the loop of `cell` (route B), from the heap `H0` and the memo `r0` it starts
with: each entry added to the memo adds at most `B` cells, an entry is added for a cell that the
cell `id` reaches and the memo had not, and every key added is the key of such a cell. -/
def CellLedger (H0 : eval.heap.Heap) (r0 : eval.query.canon.Renamer)
    (s : eval.query.canon.Swap) (id B : Nat) (r : eval.query.canon.Renamer) (H : eval.heap.Heap) :
    Prop :=
  H.cells.val.length + r0.memo.entries.val.length * B ≤
    H0.cells.val.length + r.memo.entries.val.length * B ∧
  r.memo.entries.val.length + missingR r s H0 id ≤
    r0.memo.entries.val.length + missingR r0 s H0 id ∧
  ∀ x ∈ RoomLedger.tableKeys r.memo, x ∈ RoomLedger.tableKeys r0.memo ∨
    ∃ j, Reach H0 id j ∧ x = memoKey s j

/-- The memo after adding the swap of a cell is a memo of the renamer. -/
theorem renamerRep_insert {nodes : List ir.program.Node} {H : eval.heap.Heap}
    {r : eval.query.canon.Renamer} (hr : RenamerRep nodes H r) {s : eval.query.canon.Swap}
    {Ra Rb : Key} (ha : PathRep H s.a.val Ra) (hb : PathRep H s.b.val Rb)
    (hinc : Incomparable Ra Rb) {top x : Usize} {p : Bool × eval.table.KeyTable}
    (hins : Inserted r.memo (if s.a ≤ s.b then (s.a, s.b, top) else (s.b, s.a, top)) x p)
    (hwk : WfKeyTable p.2) (hcr : CellRenamed nodes H (swapK Ra Rb) top.val x.val) :
    RenamerRep nodes H { memo := p.2 } := by
  refine ⟨hwk, fun a b i j hk => ?_⟩
  simp only at hk
  rw [keyGet_inserted hins] at hk
  cases hold : keyGet r.memo a b i with
  | some v =>
    rw [hold] at hk
    simp only [Option.some_or, Option.some.injEq] at hk
    subst hk
    exact hr.2 a b i v hold
  | none =>
    rw [hold] at hk
    simp only [Option.none_or] at hk
    by_cases hab : s.a ≤ s.b
    · simp only [hab, ↓reduceIte] at hk
      split at hk
      · rename_i hkey
        obtain ⟨e1, e2, e3⟩ := hkey
        simp only [Option.some.injEq] at hk
        subst e1 e2 e3 hk
        exact ⟨by scalar_tac, Ra, Rb, ha, hb, hinc, hcr⟩
      · simp at hk
    · simp only [hab, ↓reduceIte] at hk
      split at hk
      · rename_i hkey
        obtain ⟨e1, e2, e3⟩ := hkey
        simp only [Option.some.injEq] at hk
        subst e1 e2 e3 hk
        refine ⟨by scalar_tac, Rb, Ra, hb, ha, incomparable_comm hinc, ?_⟩
        rw [← swapK_comm hinc]
        exact hcr
      · simp at hk

theorem cellResize_take {α : Type} (l : List α) (n : Nat) (a : α) (h : n ≤ l.length) :
    l.resize n a = l.take n := by
  simp [List.resize, Nat.sub_eq_zero_of_le h]

theorem inserted_length {t : eval.table.KeyTable} {key : Usize × Usize × Usize} {value : Usize}
    {p : Bool × eval.table.KeyTable} (h : Inserted t key value p) :
    p.2.entries.val.length ≤ t.entries.val.length + 1 := by
  obtain ⟨added, t'⟩ := p
  rcases h with ⟨-, -, he⟩ | ⟨-, -, ht⟩
  · simp [he]
  · simp [ht]

/-! ## The path of the walk -/

/-- The kids at the indexes below `m` of a list of cells are in the memo. -/
def MemoHas (r : eval.query.canon.Renamer) (s : eval.query.canon.Swap) (ks : List Nat) (m : Nat) :
    Prop :=
  ∀ k < m, ∀ j, ks[k]? = some j → memoGet r s j ≠ none

/-- A cell of the path with the index of its next kid: it stands for something, the index is at
most its number of kids, and the memo has not the cell. -/
def WNode (nodes : List ir.program.Node) (H0 : eval.heap.Heap) (r : eval.query.canon.Renamer)
    (s : eval.query.canon.Swap) (f : Nat × Nat) : Prop :=
  Stands nodes H0 f.1 ∧ f.2 ≤ (kidsAt H0 f.1).length ∧ memoGet r s f.1 = none

/-- A cell of the path below the top: the next cell of the path `u` is its kid before its next
index, and the memo has its kids before that one. -/
def NodeLink (nodes : List ir.program.Node) (H0 : eval.heap.Heap) (r : eval.query.canon.Renamer)
    (s : eval.query.canon.Swap) (f : Nat × Nat) (u : Nat) : Prop :=
  WNode nodes H0 r s f ∧ 0 < f.2 ∧ (kidsAt H0 f.1)[f.2 - 1]? = some u ∧
    MemoHas r s (kidsAt H0 f.1) (f.2 - 1)

/-- The cells of the path below the top `u`, each linked to the next. -/
def FramesTo (nodes : List ir.program.Node) (H0 : eval.heap.Heap) (r : eval.query.canon.Renamer)
    (s : eval.query.canon.Swap) : List (Nat × Nat) → Nat → Prop
  | [], _ => True
  | [f], u => NodeLink nodes H0 r s f u
  | f :: g :: rest, u => NodeLink nodes H0 r s f g.1 ∧ FramesTo nodes H0 r s (g :: rest) u

section Frames

variable {nodes : List ir.program.Node} {H0 : eval.heap.Heap} {s : eval.query.canon.Swap}

theorem framesTo_snoc {r : eval.query.canon.Renamer} :
    ∀ {pre : List (Nat × Nat)} {x : Nat × Nat} {u : Nat}, FramesTo nodes H0 r s pre x.1 →
      NodeLink nodes H0 r s x u → FramesTo nodes H0 r s (pre ++ [x]) u
  | [], _, _, _, h => h
  | [_], _, _, h1, h => ⟨h1, h⟩
  | _ :: g :: rest, _, _, ⟨h1, h2⟩, h => ⟨h1, framesTo_snoc (pre := g :: rest) h2 h⟩

theorem framesTo_snoc_inv {r : eval.query.canon.Renamer} :
    ∀ {pre : List (Nat × Nat)} {x : Nat × Nat} {u : Nat},
      FramesTo nodes H0 r s (pre ++ [x]) u →
      FramesTo nodes H0 r s pre x.1 ∧ NodeLink nodes H0 r s x u
  | [], _, _, h => ⟨trivial, h⟩
  | [_], _, _, ⟨h1, h⟩ => ⟨h1, h⟩
  | _ :: g :: rest, _, _, ⟨h1, h2⟩ => by
    obtain ⟨a, b⟩ := framesTo_snoc_inv (pre := g :: rest) h2
    exact ⟨⟨h1, a⟩, b⟩


theorem framesTo_nodes {r : eval.query.canon.Renamer} :
    ∀ {pre : List (Nat × Nat)} {u : Nat}, FramesTo nodes H0 r s pre u →
      ∀ f ∈ pre, WNode nodes H0 r s f
  | [], _, _, _, hf => absurd hf (by simp)
  | [_], _, h, f, hf => by
    rw [List.mem_singleton] at hf; subst hf; exact h.1
  | _ :: g :: rest, _, ⟨h1, h2⟩, f, hf => by
    rw [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact h1.1
    · exact framesTo_nodes (pre := g :: rest) h2 f hf

theorem nodeLink_mono {r r' : eval.query.canon.Renamer}
    (hm : ∀ j, memoGet r s j ≠ none → memoGet r' s j ≠ none) {f : Nat × Nat} {u : Nat}
    (hf : memoGet r' s f.1 = none) (h : NodeLink nodes H0 r s f u) :
    NodeLink nodes H0 r' s f u :=
  ⟨⟨h.1.1, h.1.2.1, hf⟩, h.2.1, h.2.2.1, fun k hk j hj => hm j (h.2.2.2 k hk j hj)⟩

theorem framesTo_mono {r r' : eval.query.canon.Renamer}
    (hm : ∀ j, memoGet r s j ≠ none → memoGet r' s j ≠ none) :
    ∀ {pre : List (Nat × Nat)} {u : Nat}, (∀ f ∈ pre, memoGet r' s f.1 = none) →
      FramesTo nodes H0 r s pre u → FramesTo nodes H0 r' s pre u
  | [], _, _, h => h
  | [_], _, hn, h => nodeLink_mono hm (hn _ (by simp)) h
  | _ :: g :: rest, _, hn, ⟨h1, h2⟩ =>
    ⟨nodeLink_mono hm (hn _ (by simp)) h1,
      framesTo_mono hm (pre := g :: rest) (fun f hf => hn f (by simp [hf])) h2⟩

/-- The path strictly decreases: a cell holds only older cells. -/
theorem framesTo_lt (hw : WfHeap nodes H0) {r : eval.query.canon.Renamer} :
    ∀ {pre : List (Nat × Nat)} {u : Nat}, FramesTo nodes H0 r s pre u →
      (pre.map (·.1) ++ [u]).Pairwise (fun x y => y < x)
  | [], _, _ => by simp
  | [f], u, h => by
    have := kidsAt_lt hw (List.mem_of_getElem? h.2.2.1)
    simp [this]
  | f :: g :: rest, u, ⟨h1, h2⟩ => by
    have ih := framesTo_lt hw (pre := g :: rest) h2
    have hg : g.1 < f.1 := kidsAt_lt hw (List.mem_of_getElem? h1.2.2.1)
    simp only [List.map_cons, List.cons_append] at ih ⊢
    rw [List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro y hy
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hg
    · exact lt_trans ((List.pairwise_cons.mp ih).1 y hy) hg

/-- A list that strictly decreases from `id` holds at most `id + 1` cells, all at most `id`. -/
theorem head_bound {L : List Nat} {id : Nat} (hp : L.Pairwise (fun x y => y < x))
    (hh : L.head? = some id) : (∀ x ∈ L, x ≤ id) ∧ L.length ≤ id + 1 := by
  have hb : ∀ x ∈ L, x ≤ id := by
    cases L with
    | nil => simp at hh
    | cons a l =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_refl _
      · exact ((List.pairwise_cons.mp hp).1 x hx).le
  exact ⟨hb, pairwise_length_le hp hb⟩

/-- The first cell of the path reaches every cell of it. -/
theorem framesTo_reach {r : eval.query.canon.Renamer} :
    ∀ {f : Nat × Nat} {pre : List (Nat × Nat)} {u : Nat}, FramesTo nodes H0 r s (f :: pre) u →
      Reach H0 f.1 u
  | _, [], _, h => reach_kid (List.mem_of_getElem? h.2.2.1) (.refl _)
  | _, g :: rest, _, ⟨h1, h2⟩ =>
    reach_kid (List.mem_of_getElem? h1.2.2.1) (framesTo_reach (f := g) (pre := rest) h2)

/-- The cell reaches the top of its path. -/
theorem cellPath_reach {r : eval.query.canon.Renamer} {pre : List (Nat × Nat)} {t id : Nat}
    (hhead : (pre.map (·.1) ++ [t]).head? = some id) (hF : FramesTo nodes H0 r s pre t) :
    Reach H0 id t := by
  cases pre with
  | nil =>
    have : t = id := by simpa using hhead
    subst this
    exact .refl _
  | cons f rest =>
    have : f.1 = id := by simpa using hhead
    subst this
    exact framesTo_reach hF

end Frames

/-- The frames of a path: the cells and the indexes of their next kids. -/
def framesOf (path next : alloc.vec.Vec Usize) : List (Nat × Nat) :=
  List.zip (path.val.map (·.val)) (next.val.map (·.val))

theorem zip_map_fst_snd : ∀ (l : List (Nat × Nat)), List.zip (l.map (·.1)) (l.map (·.2)) = l
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, List.zip_cons_cons, zip_map_fst_snd l]

/-- The kids of the path still to look at. -/
def restOf (H0 : eval.heap.Heap) (fs : List (Nat × Nat)) : Nat :=
  (fs.map fun f => (kidsAt H0 f.1).length - f.2).sum

theorem restOf_snoc (H0 : eval.heap.Heap) (fs : List (Nat × Nat)) (f : Nat × Nat) :
    restOf H0 (fs ++ [f]) = restOf H0 fs + ((kidsAt H0 f.1).length - f.2) := by
  simp [restOf]

/-- The state of the loop of `cell`: no path once the memo has the cell; else a path from the
cell whose top is `(t, k)` and whose cells below are `pre`. -/
def CellPath (nodes : List ir.program.Node) (H0 : eval.heap.Heap) (s : eval.query.canon.Swap)
    (id : Nat) (r : eval.query.canon.Renamer) (path next : alloc.vec.Vec Usize) : Prop :=
  (path.val = [] ∧ next.val = [] ∧ memoGet r s id ≠ none) ∨
  ∃ pre t k, path.val.map (·.val) = pre.map (·.1) ++ [t] ∧
    next.val.map (·.val) = pre.map (·.2) ++ [k] ∧ (pre.map (·.1) ++ [t]).head? = some id ∧
    FramesTo nodes H0 r s pre t ∧ WNode nodes H0 r s (t, k) ∧ MemoHas r s (kidsAt H0 t) k

/-- The measure of the loop of `cell`: the cells up to the cell that the memo has not, then the
cells the path could still hold, then the kids of the path still to look at. -/
def walkMeasure (H0 : eval.heap.Heap) (s : eval.query.canon.Swap) (id : Nat)
    (q : eval.table.KeyTable × eval.heap.Heap × alloc.vec.Vec Usize × alloc.vec.Vec Usize) : Nat :=
  missing { memo := q.1 } s (id + 1) * (kidsSum H0 (id + 1) + 2) +
    (kidsSum H0 (id + 1) + 1) * (id + 1 - q.2.2.1.val.length) + restOf H0 (framesOf q.2.2.1 q.2.2.2)

theorem framesOf_eq {path next : alloc.vec.Vec Usize} {pre : List (Nat × Nat)} {t k : Nat}
    (hp : path.val.map (·.val) = pre.map (·.1) ++ [t])
    (hn : next.val.map (·.val) = pre.map (·.2) ++ [k]) : framesOf path next = pre ++ [(t, k)] := by
  unfold framesOf
  rw [hp, hn, show pre.map (·.1) ++ [t] = (pre ++ [(t, k)]).map (·.1) by simp,
    show pre.map (·.2) ++ [k] = (pre ++ [(t, k)]).map (·.2) by simp, zip_map_fst_snd]

theorem walk_index_usize {T : Type} {v : alloc.vec.Vec T} {i : Usize} {x : T}
    (h : v.val[i.val]? = some x) : alloc.vec.Vec.index_usize v i = ok x := by
  simp [alloc.vec.Vec.index_usize, h]

theorem walk_idx_mut {T : Type} {v : alloc.vec.Vec T} (i : Usize) {x : T}
    (h : v.val[i.val]? = some x) : alloc.vec.Vec.index_mut_usize v i = ok (x, v.set i) := by
  simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, h]

/-- The last of a list whose values end in `t`. -/
theorem last_of_map {v : alloc.vec.Vec Usize} {l : List Nat} {t : Nat}
    (h : v.val.map (·.val) = l ++ [t]) :
    v.val.length = l.length + 1 ∧ ∃ x : Usize, v.val[l.length]? = some x ∧ x.val = t := by
  have hl : v.val.length = l.length + 1 := by
    have := congrArg List.length h; simpa using this
  refine ⟨hl, v.val[l.length]'(by omega), List.getElem?_eq_getElem _, ?_⟩
  have := congrArg (·[l.length]?) h
  simp only [List.getElem?_map, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.getElem?_cons_zero] at this
  rw [List.getElem?_eq_getElem (by omega)] at this
  simpa using this

theorem set_last_map {v : alloc.vec.Vec Usize} {l : List Nat} {k : Nat} (i x : Usize)
    (h : v.val.map (·.val) = l ++ [k]) (hi : i.val = l.length) :
    (v.set i x).val.map (·.val) = l ++ [x.val] := by
  rw [alloc.vec.Vec.set_val_eq, List.map_set, h, hi]
  simp

theorem take_last_map {v : alloc.vec.Vec Usize} {l : List Nat} {k : Nat}
    (h : v.val.map (·.val) = l ++ [k]) : (v.val.take l.length).map (·.val) = l := by
  rw [List.map_take, h]
  simp

theorem stands_lt {nodes : List ir.program.Node} {H0 : eval.heap.Heap} {p : Nat}
    (h : Stands nodes H0 p) : p < H0.cells.val.length := by
  rcases h with ⟨_, b⟩ | ⟨_, b⟩ | ⟨_, b⟩ | ⟨_, b⟩ | ⟨_, b⟩ <;> exact b.lt

/-- The key of an old cell in an extension of the heap is its key in the heap. -/
theorem pathRep_back {nodes : List ir.program.Node} {H0 H1 : eval.heap.Heap}
    (he : HeapExtends H0 H1) {t : Nat} (hs : Stands nodes H0 t)
    {k : Key} (hp : PathRep H1 t k) : PathRep H0 t k := by
  obtain ⟨c0, hc0⟩ : ∃ c, H0.cells.val[t]? = some c :=
    ⟨_, List.getElem?_eq_getElem (stands_lt hs)⟩
  have hc1 := he.cell hc0
  by_cases hk : cellKind c0 = 0
  · obtain ⟨k0, hk0⟩ := path_of_stands hc0 hk hs
    rw [Lists.pathFun hp _ (heapExtends_path he hk0)]
    exact hk0
  · exfalso
    cases hp with
    | nil h => rw [hc1] at h; cases h; exact hk rfl
    | push h _ _ => rw [hc1] at h; cases h; exact hk rfl

abbrev CellCursor := eval.table.KeyTable × eval.heap.Heap × alloc.vec.Vec Usize × alloc.vec.Vec Usize
abbrev CellEnd := eval.table.KeyTable × eval.heap.Heap

def CellEvent (nodes : List ir.program.Node) (s : eval.query.canon.Swap)
    (z : CellCursor) (step : ControlFlow CellCursor CellEnd) : Prop :=
  match step with
  | .done t => t = (z.1,z.2.1)
  | .cont u => (u.1 = z.1 ∧ u.2.1 = z.2.1 ∧ z.2.2.1.val.length ≤ u.2.2.1.val.length) ∨
    ∃ top : Usize, ∃ c x key added,
      z.2.1.cells.val[top.val]? = some c ∧ Stands nodes z.2.1 top.val ∧
      (∀ j ∈ cellKids z.2.1 c, ∃ y, memoGet {memo := z.1} s j = some y) ∧
      eval.query.canon.Renamer.build {memo := z.1} z.2.1 s top = ok (x,{memo := z.1},u.2.1) ∧
      (∃ op, SelectedBuild {memo := z.1} z.2.1 s top c op ∧ BuildRun nodes z.2.1 s top x u.2.1 op) ∧
      z.1.insert key x = ok (added,u.1) ∧ z.2.2.1.val.length = u.2.2.1.val.length + 1

abbrev CellTrace (nodes : List ir.program.Node) (h : eval.heap.Heap) (r : eval.query.canon.Renamer)
    (s : eval.query.canon.Swap) (id B : Nat) :=
  Lemma.Machine.History (fun (t,H,p,n) => eval.query.canon.Renamer.cell_loop.body s t H p n)
    (fun z step => CellGrows nodes h r s id B {memo := z.1} z.2.1 ∧
      CellLedger h r s id B {memo := z.1} z.2.1 ∧
      CellPath nodes h s id {memo := z.1} z.2.2.1 z.2.2.2 ∧ CellEvent nodes s z step)

/-- The loop of `cell`: once it is done the memo has the cell, and the heap and the memo grow as
`CellGrows` says. The room of the path is the cell count; each cell up to the cell needs only that
its kids fit (`KidsFit`). -/
theorem cell_loop_spec {nodes : List ir.program.Node} {H0 : eval.heap.Heap}
    (hw0 : WfHeap nodes H0) (hwe : WfExprs nodes) {r0 : eval.query.canon.Renamer}
    {s : eval.query.canon.Swap} {Ra Rb : Key} (ha : PathRep H0 s.a.val Ra)
    (hb : PathRep H0 s.b.val Rb) (hinc : Incomparable Ra Rb) {id : Nat}
    (hs : Stands nodes H0 id) (hroomK : KidsFit H0 (id + 1) 2) {Kp : Nat}
    (hKp : PathsLe H0 id Kp)
    (hroomC : H0.cells.val.length + missingR r0 s H0 id * (Kp + max Ra.length Rb.length + 1) + 1 ≤
      Usize.max)
    (hroomM : r0.memo.entries.val.length + missingR r0 s H0 id + 1 ≤ Usize.max)
    (kt : eval.table.KeyTable) (H : eval.heap.Heap) (path next : alloc.vec.Vec Usize)
    (hg : CellGrows nodes H0 r0 s id (Kp + max Ra.length Rb.length + 1) { memo := kt } H)
    (hl : CellLedger H0 r0 s id (Kp + max Ra.length Rb.length + 1) { memo := kt } H)
    (hst : CellPath nodes H0 s id { memo := kt } path next) :
    eval.query.canon.Renamer.cell_loop kt H s path next ⦃ res =>
      CellTrace nodes H0 r0 s id (Kp + max Ra.length Rb.length + 1) (kt,H,path,next) res ∧
      CellGrows nodes H0 r0 s id (Kp + max Ra.length Rb.length + 1) { memo := res.1 } res.2 ∧
      CellLedger H0 r0 s id (Kp + max Ra.length Rb.length + 1) { memo := res.1 } res.2 ∧
      memoGet { memo := res.1 } s id ≠ none ⦄ := by
  unfold eval.query.canon.Renamer.cell_loop
  apply Lemma.Machine.history (measure := walkMeasure H0 s id)
    (inv := fun q =>
      CellGrows nodes H0 r0 s id (Kp + max Ra.length Rb.length + 1) { memo := q.1 } q.2.1 ∧
      CellLedger H0 r0 s id (Kp + max Ra.length Rb.length + 1) { memo := q.1 } q.2.1 ∧
      CellPath nodes H0 s id { memo := q.1 } q.2.2.1 q.2.2.2)
  · rintro ⟨kt1, H1, P1, N1⟩ ⟨hg1, hl1, hst1⟩
    simp only at hg1 hl1 hst1 ⊢
    have frame := And.intro hg1 (And.intro hl1 hst1)
    unfold eval.query.canon.Renamer.cell_loop.body
    have hemp : alloc.vec.Vec.is_empty P1 = ok (decide (P1.length = 0)) := rfl
    rw [hemp, bind_ok]
    rcases hst1 with ⟨he, -, hm⟩ | ⟨pre, t, k, hP, hN, hhead, hF, hT, hMT⟩
    · have hd : decide (P1.length = 0) = true := by simp [alloc.vec.Vec.length, he]
      simp only [hd, ↓reduceIte, spec_ok]
      exact ⟨⟨frame.1,frame.2.1,frame.2.2,rfl⟩,hg1, hl1, hm⟩
    obtain ⟨hPl, tx, htx, htxv⟩ := last_of_map hP
    obtain ⟨hNl, kx, hkx, hkxv⟩ := last_of_map hN
    simp only [List.length_map] at hPl hNl htx hkx
    have hd : decide (P1.length = 0) = false := by simp [alloc.vec.Vec.length, hPl]
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    have hg1' := hg1
    obtain ⟨he1, hw1, hr1, hgrow1, hcells1, hent1, hnk1, hcs1⟩ := hg1
    simp only at hcells1 hent1
    step as ⟨i, hi⟩
    have hi' : i.val = pre.length := by scalar_tac
    rw [walk_index_usize (show P1.val[i.val]? = some tx by rw [hi']; exact htx), bind_ok,
      walk_index_usize (show N1.val[i.val]? = some kx by rw [hi']; exact hkx), bind_ok]
    -- the path
    have hpw := framesTo_lt hw0 hF
    obtain ⟨hbnd, hlen⟩ := head_bound hpw hhead
    have htid : t ≤ id := hbnd t (by simp)
    have hTs : Stands nodes H0 t := hT.1
    have hTk : k ≤ (kidsAt H0 t).length := hT.2.1
    have hTm : memoGet { memo := kt1 } s t = none := hT.2.2
    obtain ⟨c0, hc0⟩ : ∃ c, H0.cells.val[t]? = some c :=
      ⟨_, List.getElem?_eq_getElem (stands_lt hTs)⟩
    obtain ⟨hc1, hk1⟩ := kids_transfer hw0 he1 hc0
    rw [← htxv] at hc1
    have hTs1 : Stands nodes H1 tx.val := htxv ▸ stands_extend he1 hTs
    obtain ⟨hko1, -⟩ := stands_kids hw1 hTs1 hc1
    obtain ⟨hko0, hkst0⟩ := stands_kids hw0 hTs hc0
    have hka0 : kidsAt H0 t = cellKids H0 c0 := kidsAt_of hc0
    have hfit := hroomK t (by omega) c0 hc0 hko0
    rw [← hka0] at hfit
    have hK : (kidsAt H0 t).length ≤ kidsSum H0 (id + 1) := kidsAt_le H0 (by omega)
    refine spec_bind (kid_count_spec H1 tx hc1 hko1 (by rw [hk1]; omega)) ?_
    intro cnt hcnt
    rw [hk1] at hcnt
    have hmeas0 : walkMeasure H0 s id (kt1, H1, P1, N1) =
        missing { memo := kt1 } s (id + 1) * (kidsSum H0 (id + 1) + 2) +
          (kidsSum H0 (id + 1) + 1) * (id + 1 - (pre.length + 1)) + restOf H0 pre +
          ((kidsAt H0 t).length - k) := by
      simp only [walkMeasure, framesOf_eq hP hN, restOf_snoc, hPl]
      omega
    by_cases hlt : kx < cnt
    · have hlt' : k < (kidsAt H0 t).length := by
        have : kx.val < cnt.val := by scalar_tac
        omega
      simp only [hlt, ↓reduceIte]
      step as ⟨i2, hi2⟩
      rw [walk_idx_mut i (show N1.val[i.val]? = some kx by rw [hi']; exact hkx), bind_ok]
      refine spec_bind (kid_at_spec H1 tx kx hc1 hko1 (by rw [hk1, hkxv]; omega)) ?_
      intro kid hkid
      rw [hk1, hkxv] at hkid
      have hkidlt : kid.val < t := kidsAt_lt hw0 (List.mem_of_getElem? hkid)
      refine spec_bind (renamer_key_spec s kid) ?_
      rintro tk rfl
      refine spec_bind (get_spec kt1 _ hr1.1) ?_
      intro o ho
      have hkk := keyGet_key { memo := kt1 } s kid
      simp only at hkk
      rw [hkk] at ho
      have hNs : (N1.set i i2).val.map (·.val) = pre.map (·.2) ++ [k + 1] := by
        have hi2v : i2.val = k + 1 := by omega
        rw [set_last_map i i2 hN (by simpa using hi'), hi2v]
      have hTn : WNode nodes H0 { memo := kt1 } s (t, k + 1) := ⟨hTs, by simp; omega, hTm⟩
      cases o with
      | none =>
        have hmn : memoGet { memo := kt1 } s kid.val = none := by simpa using ho.symm
        simp only [Option.isNone_none, ↓reduceIte]
        have hlink : NodeLink nodes H0 { memo := kt1 } s (t, k + 1) kid.val :=
          ⟨hTn, by simp, by simpa using hkid, by simpa using hMT⟩
        have hF2 := framesTo_snoc (x := (t, k + 1)) hF hlink
        have hpw2 := framesTo_lt hw0 hF2
        have hhead2 : ((pre ++ [(t, k + 1)]).map (·.1) ++ [kid.val]).head? = some id := by
          rw [show (pre ++ [(t, k + 1)]).map (·.1) ++ [kid.val] =
            (pre.map (·.1) ++ [t]) ++ [kid.val] by simp, List.head?_append, hhead]
          rfl
        have hlen2 : pre.length + 2 ≤ id + 1 := by
          have := (head_bound hpw2 hhead2).2
          simpa using this
        have hidN : id < H0.cells.val.length := stands_lt hs
        have hcap : H0.cells.val.length ≤ Usize.max := H0.cells.property
        refine spec_bind (alloc.vec.Vec.push_spec P1 kid (by omega)) ?_
        intro P2 hP2
        refine spec_bind (alloc.vec.Vec.push_spec (N1.set i i2) 0#usize (by simp; omega)) ?_
        intro N2 hN2
        simp only [spec_ok]
        have hP2m : P2.val.map (·.val) = (pre ++ [(t, k + 1)]).map (·.1) ++ [kid.val] := by
          rw [hP2, List.map_append, hP]; simp
        have hN2m : N2.val.map (·.val) = (pre ++ [(t, k + 1)]).map (·.2) ++ [0] := by
          rw [hN2, List.map_append, hNs]; simp
        have hkidS : Stands nodes H0 kid.val :=
          (hkst0 kid.val (by rw [← hka0]; exact List.mem_of_getElem? hkid)).1
        have hKk : (kidsAt H0 kid.val).length ≤ kidsSum H0 (id + 1) := kidsAt_le H0 (by omega)
        refine ⟨frame.1,frame.2.1,frame.2.2,.inl ⟨rfl,rfl,by simp [hP2]⟩,hg1', hl1, Or.inr ⟨pre ++ [(t, k + 1)], kid.val, 0, hP2m, hN2m, hhead2, hF2,
          ⟨hkidS, by simp, hmn⟩, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩, ?_⟩
        have hm2 : walkMeasure H0 s id (kt1, H1, P2, N2) =
            missing { memo := kt1 } s (id + 1) * (kidsSum H0 (id + 1) + 2) +
              (kidsSum H0 (id + 1) + 1) * (id + 1 - (pre.length + 1 + 1)) + restOf H0 pre +
              ((kidsAt H0 t).length - (k + 1)) + (kidsAt H0 kid.val).length := by
          unfold walkMeasure
          rw [framesOf_eq hP2m hN2m, restOf_snoc, restOf_snoc]
          simp only [hP2, List.length_append, List.length_singleton, hPl]
          omega
        rw [hm2, hmeas0]
        have e : (kidsSum H0 (id + 1) + 1) * (id + 1 - (pre.length + 1)) =
            (kidsSum H0 (id + 1) + 1) * (id + 1 - (pre.length + 1 + 1)) +
              (kidsSum H0 (id + 1) + 1) := by
          rw [show id + 1 - (pre.length + 1) = (id + 1 - (pre.length + 1 + 1)) + 1 by omega,
            Nat.mul_succ]
        omega
      | some x =>
        have hms : memoGet { memo := kt1 } s kid.val ≠ none := by
          intro h; rw [h] at ho; simp at ho
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨frame.1,frame.2.1,frame.2.2,.inl ⟨rfl,rfl,le_rfl⟩,hg1', hl1, Or.inr ⟨pre, t, k + 1, hP, hNs, hhead, hF, hTn, ?_⟩, ?_⟩
        · intro k' hk' j hj
          by_cases e : k' = k
          · subst e; rw [hkid] at hj; cases hj; exact hms
          · exact hMT k' (by omega) j hj
        · have hm2 : walkMeasure H0 s id (kt1, H1, P1, N1.set i i2) =
              missing { memo := kt1 } s (id + 1) * (kidsSum H0 (id + 1) + 2) +
                (kidsSum H0 (id + 1) + 1) * (id + 1 - (pre.length + 1)) + restOf H0 pre +
                ((kidsAt H0 t).length - (k + 1)) := by
            simp only [walkMeasure, framesOf_eq hP hNs, restOf_snoc, hPl]
            omega
          rw [hm2, hmeas0]
          omega
    · have hk_eq : k = (kidsAt H0 t).length := by
        have : ¬ kx.val < cnt.val := fun h => hlt (by scalar_tac)
        omega
      simp only [hlt, ↓reduceIte]
      have hkids : ∀ j ∈ cellKids H1 c0, ∃ x, memoGet { memo := kt1 } s j = some x := by
        intro j hj
        rw [hk1] at hj
        obtain ⟨k', hk', hj'⟩ := List.getElem_of_mem hj
        have := hMT k' (by omega) j (by rw [List.getElem?_eq_getElem hk', hj'])
        exact Option.ne_none_iff_exists'.mp this
      obtain ⟨hlc1, hle1, hlk1⟩ := hl1
      simp only at hlc1 hle1 hlk1
      have hreach : Reach H0 id t := cellPath_reach hhead hF
      have hmR1 := missingR_pos (r := { memo := kt1 }) hreach htid hTm
      have hstep : kt1.entries.val.length + 1 ≤ r0.memo.entries.val.length + missingR r0 s H0 id := by
        omega
      have hBr := Nat.mul_le_mul_right (Kp + max Ra.length Rb.length + 1) hstep
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hBr
      have hp1 := heapExtends_path he1 ha
      have hp2 := heapExtends_path he1 hb
      have hKt : ∀ k, PathRep H1 tx.val k → k.length ≤ Kp := fun k hk =>
        hKp t hreach k (pathRep_back he1 hTs (by rw [← htxv]; exact hk))
      refine spec_bind (QueryWorld.with_call (build_kp_spec hw1 hwe hr1 hp1 hp2 tx hc1 hTs1 hkids
        (by rw [hk1]; omega) hKt (by omega))) ?_
      rintro ⟨x, r2, H2⟩ ⟨buildCall,hr2, he2, hw2, hcr, hlen2, hnk2, hcs2, operation⟩
      simp only at hr2 he2 hw2 hcr hlen2 hnk2 hcs2
      subst r2
      simp only [uncurry_apply_pair]
      refine spec_bind (renamer_key_spec s tx) ?_
      rintro tk rfl
      refine spec_bind (QueryWorld.with_call (insert_spec kt1 _ x hr1.1 (fun _ => by omega))) ?_
      rintro ⟨added, kt2⟩ ⟨insCall,hins, hwk⟩
      simp only [uncurry_apply_pair]
      obtain ⟨P3, hP3, hP3v⟩ := spec_imp_exists
        (alloc.vec.Vec.resize_spec core.clone.CloneUsize P1 i 0#usize (by rfl))
      rw [hP3, bind_ok]
      obtain ⟨N3, hN3, hN3v⟩ := spec_imp_exists
        (alloc.vec.Vec.resize_spec core.clone.CloneUsize N1 i 0#usize (by rfl))
      rw [hN3, bind_ok, spec_ok]
      rw [cellResize_take _ _ _ (by omega), hi'] at hP3v hN3v
      have hP3m : P3.val.map (·.val) = pre.map (·.1) := by
        rw [hP3v]; simpa using take_last_map hP
      have hN3m : N3.val.map (·.val) = pre.map (·.2) := by
        rw [hN3v]; simpa using take_last_map hN
      have hins' := keyGet_inserted hins
      simp only at hins'
      have hmg := memoGet_insert (r := { memo := kt1 }) hins
      simp only at hmg
      have hsame : ∀ j, j ≠ t → memoGet { memo := kt2 } s j = memoGet { memo := kt1 } s j := by
        intro j hj
        rw [hmg, htxv]
        simp [Ne.symm hj]
      have hhas : memoGet { memo := kt2 } s t = some x.val := by
        rw [hmg, htxv, hTm]; simp
      have hmono : ∀ j, memoGet { memo := kt1 } s j ≠ none → memoGet { memo := kt2 } s j ≠ none := by
        intro j hj
        by_cases e : j = t
        · rw [e, hhas]; simp
        · rw [hsame j e]; exact hj
      have hmiss := missing_add hsame hTm (by rw [hhas]; simp) (id + 1) (by omega)
      have hK2 : missing { memo := kt1 } s (id + 1) * (kidsSum H0 (id + 1) + 2) =
          missing { memo := kt2 } s (id + 1) * (kidsSum H0 (id + 1) + 2) +
            (kidsSum H0 (id + 1) + 2) := by
        rw [← hmiss, Nat.succ_mul]
      have hBm : missing { memo := kt1 } s (id + 1) * (Kp + max Ra.length Rb.length + 1) =
          missing { memo := kt2 } s (id + 1) * (Kp + max Ra.length Rb.length + 1) +
            (Kp + max Ra.length Rb.length + 1) := by
        rw [← hmiss, Nat.succ_mul]
      have hle := inserted_length hins
      simp only at hle
      obtain ⟨hlen3, hkeys3⟩ := inserted_absent (by rw [htxv]; exact hTm) hins
      simp only at hlen3 hkeys3
      have hmR2 := missingR_add (H0 := H0) (id := id) hsame hTm (by rw [hhas]; simp) hreach htid
      have hsucc : (kt1.entries.val.length + 1) * (Kp + max Ra.length Rb.length + 1) =
          kt1.entries.val.length * (Kp + max Ra.length Rb.length + 1) +
            (Kp + max Ra.length Rb.length + 1) := Nat.succ_mul _ _
      have he12 := heapExtends_trans he1 he2
      have hgt : ∀ f ∈ pre, t < f.1 := by
        intro f hf
        have := (List.pairwise_append.mp hpw).2.2 f.1 (List.mem_map_of_mem hf) t (by simp)
        exact this
      have hnone : ∀ f ∈ pre, memoGet { memo := kt2 } s f.1 = none := by
        intro f hf
        have hn : f.1 ≠ t := by have := hgt f hf; omega
        rw [hsame _ hn]
        exact (framesTo_nodes hF f hf).2.2
      have hlen' : pre.length + 1 ≤ id + 1 := by simpa using hlen
      have hP3l : P3.val.length = pre.length := by
        have := congrArg List.length hP3m; simpa using this
      have hm3 : walkMeasure H0 s id (kt2, H2, P3, N3) =
          missing { memo := kt2 } s (id + 1) * (kidsSum H0 (id + 1) + 2) +
            (kidsSum H0 (id + 1) + 1) * (id + 1 - pre.length) + restOf H0 pre := by
        unfold walkMeasure framesOf
        simp only
        rw [hP3m, hN3m, zip_map_fst_snd, hP3l]
      have e : (kidsSum H0 (id + 1) + 1) * (id + 1 - pre.length) =
          (kidsSum H0 (id + 1) + 1) * (id + 1 - (pre.length + 1)) + (kidsSum H0 (id + 1) + 1) := by
        rw [show id + 1 - pre.length = (id + 1 - (pre.length + 1)) + 1 by omega, Nat.mul_succ]
      refine ⟨frame.1,frame.2.1,frame.2.2,.inr
        ⟨tx,c0,x,_,added,hc1,hTs1,hkids,buildCall,operation,insCall,by simp only; omega⟩,
        ⟨he12, hw2, renamerRep_insert (renamerRep_extend he2 hr1)
        (heapExtends_path he12 ha) (heapExtends_path he12 hb) hinc hins hwk hcr, ?_, ?_, ?_,
        newKidsLe_trans hw1 he2 hnk1 (newKidsLe_mono hnk2 (by rw [hk1]; exact hK)),
        fun h0 => hcs2 (hcs1 h0)⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro a b i v h
        rw [hins', hgrow1 a b i v h]
        simp
      · simp only
        omega
      · simp only
        omega
      · simp only
        rw [hlen3, hsucc]
        omega
      · simp only
        rw [hlen3]
        omega
      · simp only
        intro x hx
        rw [hkeys3] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hlk1 x hx
        · rw [List.mem_singleton] at hx
          exact Or.inr ⟨t, hreach, by rw [hx, htxv]⟩
      · rcases List.eq_nil_or_concat pre with rfl | ⟨pre2, f, hpre⟩
        · left
          have ht : t = id := by simpa using hhead
          refine ⟨by simpa using hP3m, by simpa using hN3m, ?_⟩
          rw [← ht, hhas]; simp
        · right
          rw [List.concat_eq_append] at hpre
          subst hpre
          obtain ⟨hF2, hlink⟩ := framesTo_snoc_inv hF
          have hfm : memoGet { memo := kt2 } s f.1 = none := hnone f (by simp)
          refine ⟨pre2, f.1, f.2, by rw [hP3m]; simp, by rw [hN3m]; simp, ?_,
            framesTo_mono hmono (fun g hg => hnone g (by simp [hg])) hF2,
            ⟨hlink.1.1, hlink.1.2.1, hfm⟩, ?_⟩
          · rw [← hhead]
            cases pre2 <;> simp
          · intro k' hk' j hj
            by_cases e : k' = f.2 - 1
            · subst e
              rw [hlink.2.2.1] at hj
              cases hj
              rw [hhas]; simp
            · exact hmono j (hlink.2.2.2 k' (by omega) j hj)
      · rw [hm3, hmeas0, hk_eq, Nat.sub_self]
        omega
  · exact ⟨hg, hl, hst⟩

/-! ## `Renamer::cell` and `Renamer::place` -/

/-- **`Renamer::cell`, route B**: the cell renamed by the swap of the roots, with a memo that keeps
every entry it had. Each entry it adds to the memo is the key of a cell that the cell reaches and
the memo had not (`missingR`), and adds at most `Kp + max |Ra| |Rb| + 1` cells, for `Kp` a bound on
the keys the cell reaches (`PathsLe`); each cell added holds at most as many cells as the cells up
to the cell hold (`kids`). The room is that of the entries it may add: the cells and the memo
entries, nothing of the load. Each cell up to the cell needs only that its kids fit
(`KidsFit`). -/
theorem cell_ledger_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    (hwe : WfExprs nodes) {r : eval.query.canon.Renamer} (hr : RenamerRep nodes heap r)
    {s : eval.query.canon.Swap} {Ra Rb : Key} (ha : PathRep heap s.a.val Ra)
    (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb) (id : Usize)
    (hs : Stands nodes heap id.val)
    (hroomK : KidsFit heap (id.val + 1) 2) {Kp : Nat} (hKp : PathsLe heap id.val Kp)
    (hroomC : heap.cells.val.length +
      missingR r s heap id.val * (Kp + max Ra.length Rb.length + 1) + 1 ≤ Usize.max)
    (hroomM : r.memo.entries.val.length + missingR r s heap id.val + 1 ≤ Usize.max) :
    eval.query.canon.Renamer.cell r heap s id ⦃ res =>
      (∃ P N, CellTrace nodes heap r s id.val (Kp + max Ra.length Rb.length + 1)
        (r.memo,heap,P,N) (res.2.1.memo,res.2.2)) ∧
      HeapExtends heap res.2.2 ∧ WfHeap nodes res.2.2 ∧ RenamerRep nodes res.2.2 res.2.1 ∧
      (∀ a b i v, keyGet r.memo a b i = some v → keyGet res.2.1.memo a b i = some v) ∧
      CellRenamed nodes res.2.2 (swapK Ra Rb) id.val res.1.val ∧
      res.2.2.cells.val.length + r.memo.entries.val.length * (Kp + max Ra.length Rb.length + 1) ≤
        heap.cells.val.length + res.2.1.memo.entries.val.length * (Kp + max Ra.length Rb.length + 1) ∧
      res.2.1.memo.entries.val.length ≤ r.memo.entries.val.length + missingR r s heap id.val ∧
      (∀ x ∈ RoomLedger.tableKeys res.2.1.memo, x ∈ RoomLedger.tableKeys r.memo ∨
        ∃ j, Reach heap id.val j ∧ x = memoKey s j) ∧
      NewKidsLe heap res.2.2 (kidsSum heap (id.val + 1)) ∧ (CellsSmall heap → CellsSmall res.2.2) ⦄ := by
  unfold eval.query.canon.Renamer.cell
  refine spec_bind (renamer_key_spec s id) ?_
  rintro tk rfl
  refine spec_bind (get_spec r.memo _ hr.1) ?_
  intro o ho
  rw [keyGet_key r s id] at ho
  have hl0 : CellLedger heap r s id.val (Kp + max Ra.length Rb.length + 1) { memo := r.memo } heap :=
    ⟨le_refl _, le_refl _, fun _ hx => Or.inl hx⟩
  have hg0 : CellGrows nodes heap r s id.val (Kp + max Ra.length Rb.length + 1)
      { memo := r.memo } heap :=
    ⟨heapExtends_refl _, hw, hr, fun _ _ _ _ h => h, le_refl _, le_refl _, newKidsLe_refl _ _,
      fun h => h⟩
  refine spec_bind (Pₘ := fun pn => CellPath nodes heap s id.val { memo := r.memo } pn.1 pn.2)
    ?_ ?_
  · cases o with
    | none =>
      have hmn : memoGet r s id.val = none := by simpa using ho.symm
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      refine spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) id
        (by simp [alloc.vec.Vec.new]; scalar_tac)) ?_
      intro P hP
      refine spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) 0#usize
        (by simp [alloc.vec.Vec.new]; scalar_tac)) ?_
      intro N hN
      simp only [spec_ok]
      right
      refine ⟨[], id.val, 0, by simp [hP, alloc.vec.Vec.new], by simp [hN, alloc.vec.Vec.new],
        rfl, trivial, ⟨hs, by simp, hmn⟩, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | some x =>
      have hms : memoGet r s id.val ≠ none := by
        intro h; rw [h] at ho; simp at ho
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact Or.inl ⟨rfl, rfl, hms⟩
  rintro ⟨P, N⟩ hpn
  simp only at hpn
  refine spec_bind (cell_loop_spec hw hwe ha hb hinc hs hroomK hKp hroomC hroomM r.memo heap P N hg0
    hl0 hpn) ?_
  rintro ⟨kt1, H1⟩ ⟨run,⟨he1, hw1, hr1, hgrow, -, -, hnk, hcs⟩, ⟨hlc, hle, hlk⟩, hm⟩
  simp only at he1 hw1 hr1 hgrow hnk hcs hlc hle hlk hm
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hm
  refine spec_bind (renamer_get_spec hr1.1 s id hj) ?_
  intro x hx
  simp only [spec_ok]
  refine ⟨⟨P,N,run⟩,he1, hw1, hr1, hgrow, ?_, hlc, by omega, hlk, hnk, hcs⟩
  rw [hx]
  exact memoGet_renamed hr1 (heapExtends_path he1 ha) (heapExtends_path he1 hb) hj

/-- `Renamer::cell`: the cell renamed by the swap of the roots, with a memo that keeps every entry
it had; each cell up to the cell adds at most `id + |Ra| + |Rb| + 1` cells and one entry, and each
cell added holds at most as many cells as the cells up to the cell hold (`kids`). The room of the
walk is the cell count; each cell up to the cell needs only that its kids fit (`KidsFit`).
Transitional (load-relative): `cell_ledger_spec` with `Kp := id` (`pathsLe_self`) and
`missingR ≤ id + 1`; it goes once layer 2 no longer reads it. -/
theorem cell_kids_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    (hwe : WfExprs nodes) {r : eval.query.canon.Renamer} (hr : RenamerRep nodes heap r)
    {s : eval.query.canon.Swap} {Ra Rb : Key} (ha : PathRep heap s.a.val Ra)
    (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb) (id : Usize)
    (hs : Stands nodes heap id.val)
    (hroomK : KidsFit heap (id.val + 1) 2)
    (hroomC : heap.cells.val.length + (id.val + 1) * (id.val + Ra.length + Rb.length + 1) + 1 ≤
      Usize.max)
    (hroomM : r.memo.entries.val.length + id.val + 2 ≤ Usize.max) :
    eval.query.canon.Renamer.cell r heap s id ⦃ res =>
      HeapExtends heap res.2.2 ∧ WfHeap nodes res.2.2 ∧ RenamerRep nodes res.2.2 res.2.1 ∧
      (∀ a b i v, keyGet r.memo a b i = some v → keyGet res.2.1.memo a b i = some v) ∧
      CellRenamed nodes res.2.2 (swapK Ra Rb) id.val res.1.val ∧
      res.2.2.cells.val.length ≤
        heap.cells.val.length + (id.val + 1) * (id.val + Ra.length + Rb.length + 1) ∧
      res.2.1.memo.entries.val.length ≤ r.memo.entries.val.length + id.val + 1 ∧
      NewKidsLe heap res.2.2 (kidsSum heap (id.val + 1)) ∧ (CellsSmall heap → CellsSmall res.2.2) ⦄ := by
  have hmR := missingR_le r s heap id.val
  let F := id.val + max Ra.length Rb.length + 1
  have hB := Nat.mul_le_mul_right F hmR
  have hwide := Nat.mul_le_mul_left (id.val + 1)
    (show F ≤ id.val + Ra.length + Rb.length + 1 by dsimp [F]; omega)
  refine spec_mono (cell_ledger_spec hw hwe hr ha hb hinc id hs hroomK (pathsLe_self hw id.val)
    (by change heap.cells.val.length + missingR r s heap id.val * F + 1 ≤ _; omega) (by omega)) ?_
  rintro q ⟨-,h1, h2, h3, h4, h5, hc, he, -, hk, hs'⟩
  change _ + _ * F ≤ _ + _ * F at hc
  have hE := Nat.mul_le_mul_right F he
  rw [Nat.add_mul] at hE
  exact ⟨h1, h2, h3, h4, h5, by omega, by omega, hk, hs'⟩

/-- `Renamer::cell`: the cell renamed by the swap of the roots, with a memo that keeps every entry
it had; each cell up to the cell adds at most `id + |Ra| + |Rb| + 1` cells and one entry. -/
theorem cell_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    (hwe : WfExprs nodes) {r : eval.query.canon.Renamer} (hr : RenamerRep nodes heap r)
    {s : eval.query.canon.Swap} {Ra Rb : Key} (ha : PathRep heap s.a.val Ra)
    (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb) (id : Usize)
    (hs : Stands nodes heap id.val)
    (hroomK : KidsFit heap (id.val + 1) 2)
    (hroomC : heap.cells.val.length + (id.val + 1) * (id.val + Ra.length + Rb.length + 1) + 1 ≤
      Usize.max)
    (hroomM : r.memo.entries.val.length + id.val + 2 ≤ Usize.max) :
    eval.query.canon.Renamer.cell r heap s id ⦃ res =>
      HeapExtends heap res.2.2 ∧ WfHeap nodes res.2.2 ∧ RenamerRep nodes res.2.2 res.2.1 ∧
      (∀ a b i v, keyGet r.memo a b i = some v → keyGet res.2.1.memo a b i = some v) ∧
      CellRenamed nodes res.2.2 (swapK Ra Rb) id.val res.1.val ∧
      res.2.2.cells.val.length ≤
        heap.cells.val.length + (id.val + 1) * (id.val + Ra.length + Rb.length + 1) ∧
      res.2.1.memo.entries.val.length ≤ r.memo.entries.val.length + id.val + 1 ∧
      (CellsSmall heap → CellsSmall res.2.2) ⦄ :=
  spec_mono (cell_kids_spec hw hwe hr ha hb hinc id hs hroomK hroomC hroomM) fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2⟩

/-- `Renamer::place`: the place with its frame renamed by the swap of the roots (`rP`). -/
theorem place_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    (hwe : WfExprs nodes) {r : eval.query.canon.Renamer} (hr : RenamerRep nodes heap r)
    {s : eval.query.canon.Swap} {Ra Rb : Key} (ha : PathRep heap s.a.val Ra)
    (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb) {p : eval.outcome.Place}
    {π : Place} (hp : PlaceRep nodes heap p π)
    (hroomK : KidsFit heap (p.frame.val + 1) 2)
    (hroomC : heap.cells.val.length + (p.frame.val + 1) * (p.frame.val + Ra.length + Rb.length + 1)
      + 1 ≤ Usize.max)
    (hroomM : r.memo.entries.val.length + p.frame.val + 2 ≤ Usize.max) :
    eval.query.canon.Renamer.place r heap s p ⦃ res =>
      HeapExtends heap res.2.2 ∧ WfHeap nodes res.2.2 ∧ RenamerRep nodes res.2.2 res.2.1 ∧
      (∀ a b i v, keyGet r.memo a b i = some v → keyGet res.2.1.memo a b i = some v) ∧
      PlaceRep nodes res.2.2 res.1 (rP (swapK Ra Rb) π) ∧
      res.2.2.cells.val.length ≤
        heap.cells.val.length + (p.frame.val + 1) * (p.frame.val + Ra.length + Rb.length + 1) ∧
      res.2.1.memo.entries.val.length ≤ r.memo.entries.val.length + p.frame.val + 1 ∧
      (CellsSmall heap → CellsSmall res.2.2) ⦄ := by
  unfold eval.query.canon.Renamer.place
  have hs : Stands nodes heap p.frame.val := Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hp.1⟩)))
  refine spec_bind (cell_spec hw hwe hr ha hb hinc p.frame hs hroomK hroomC hroomM) ?_
  rintro ⟨i, r1, H1⟩ ⟨he1, hw1, hr1, hgrow, hcr, hcells, hent, hcs⟩
  simp only at he1 hw1 hr1 hgrow hcr hcells hent hcs
  simp only [uncurry_apply_pair, spec_ok]
  exact ⟨he1, hw1, hr1, hgrow, ⟨renamed_frame hcr (heapExtends_frame he1 hp.1), hp.2⟩, hcells,
    hent, hcs⟩

/-- **`Renamer::place`, route B**: the place with its frame renamed by the swap of the roots
(`rP`), as `cell_ledger_spec` counts it. -/
theorem place_ledger_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) {r : eval.query.canon.Renamer}
    (hr : RenamerRep nodes heap r) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π)
    (hroomK : KidsFit heap (p.frame.val + 1) 2) {Kp : Nat} (hKp : PathsLe heap p.frame.val Kp)
    (hroomC : heap.cells.val.length +
      missingR r s heap p.frame.val * (Kp + max Ra.length Rb.length + 1) + 1 ≤ Usize.max)
    (hroomM : r.memo.entries.val.length + missingR r s heap p.frame.val + 1 ≤ Usize.max) :
    eval.query.canon.Renamer.place r heap s p ⦃ res =>
      HeapExtends heap res.2.2 ∧ WfHeap nodes res.2.2 ∧ RenamerRep nodes res.2.2 res.2.1 ∧
      (∀ a b i v, keyGet r.memo a b i = some v → keyGet res.2.1.memo a b i = some v) ∧
      PlaceRep nodes res.2.2 res.1 (rP (swapK Ra Rb) π) ∧
      res.2.2.cells.val.length + r.memo.entries.val.length * (Kp + max Ra.length Rb.length + 1) ≤
        heap.cells.val.length + res.2.1.memo.entries.val.length * (Kp + max Ra.length Rb.length + 1) ∧
      res.2.1.memo.entries.val.length ≤ r.memo.entries.val.length + missingR r s heap p.frame.val ∧
      (∀ x ∈ RoomLedger.tableKeys res.2.1.memo, x ∈ RoomLedger.tableKeys r.memo ∨
        ∃ j, Reach heap p.frame.val j ∧ x = memoKey s j) ∧
      (CellsSmall heap → CellsSmall res.2.2) ⦄ := by
  unfold eval.query.canon.Renamer.place
  have hs : Stands nodes heap p.frame.val := Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hp.1⟩)))
  refine spec_bind (cell_ledger_spec hw hwe hr ha hb hinc p.frame hs hroomK hKp hroomC hroomM) ?_
  rintro ⟨i, r1, H1⟩ ⟨-,he1, hw1, hr1, hgrow, hcr, hcells, hent, hkeys, -, hcs⟩
  simp only at he1 hw1 hr1 hgrow hcr hcells hent hkeys hcs
  simp only [uncurry_apply_pair, spec_ok]
  exact ⟨he1, hw1, hr1, hgrow, ⟨renamed_frame hcr (heapExtends_frame he1 hp.1), hp.2⟩, hcells,
    hent, hkeys, hcs⟩

end Lemma.Link.QueryCanon
