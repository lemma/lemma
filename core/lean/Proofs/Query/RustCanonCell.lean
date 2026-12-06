module
public import Proofs.Query.RustCanonBuild
import all Aeneas.Data.List.List

/-! Part C4 of goal 5, `Renamer::cell` and `Renamer::place` of `core/src/eval/query/canon.rs`: the
swap of a cell, with an explicit stack, memoised.

The stack is the cell, then groups of cells: each group is some of the cells that the last cell
before it holds, in order (`GroupsOk`), so the stack is no longer than one more than the number of
cells that the cells up to the cell hold (`groupsOk_length`). A cell is popped only when the memo
has it, and the memo has a cell once every cell it holds is in the memo (`build_spec`). Each turn
either pops a cell of the memo, pushes cells the memo has not, each earlier than the top, or adds the
top to the memo; so the measure, the number of cells up to the cell that the memo has not, then
whether the top is in the memo, then the length of the stack or the top, decreases. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryCanon

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren

/-! ## The stack -/

/-- The cells that the cell `p` of a heap holds, as `kids` gives them. -/
def kidsAt (heap : eval.heap.Heap) (p : Nat) : List Nat :=
  match heap.cells.val[p]? with
  | some c => cellKids heap c
  | none => []

/-- The number of cells that the cells below `n` hold. -/
def kidsSum (heap : eval.heap.Heap) (n : Nat) : Nat :=
  ((List.range n).map fun j => (kidsAt heap j).length).sum

/-- The groups of the stack after the cell `p`: each is not empty and some of the cells that the
last cell before it holds, in order. -/
def GroupsOk (heap : eval.heap.Heap) : Nat → List (List Nat) → Prop
  | _, [] => True
  | p, g :: gs => g ≠ [] ∧ g.Sublist (kidsAt heap p) ∧ GroupsOk heap (g.getLastD p) gs

/-- The top of the stack of the cell `p` and the groups. -/
def topOf : Nat → List (List Nat) → Nat
  | p, [] => p
  | p, g :: gs => topOf (g.getLastD p) gs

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

section Groups

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem kidsAt_lt (hw : WfHeap nodes heap) {p x : Nat} (hx : x ∈ kidsAt heap p) : x < p := by
  unfold kidsAt at hx
  split at hx
  · rename_i c hc
    apply hw.2.1 p c hc x
    cases c <;> first | exact hx | simp [cellKids] at hx
  · simp at hx

theorem getLastD_mem {g : List Nat} (hg : g ≠ []) (p : Nat) : g.getLastD p ∈ g := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hg]
  exact List.getLast_mem hg

/-- The cells of the groups are earlier than `p`, and stand for something when `p` does. -/
theorem groupsOk_mem (hw : WfHeap nodes heap) :
    ∀ {p : Nat} {gs : List (List Nat)}, GroupsOk heap p gs → Stands nodes heap p →
      ∀ x ∈ gs.flatten, x < p ∧ Stands nodes heap x
  | _, [], _, _, x, hx => by simp at hx
  | p, g :: gs, ⟨hne, hsub, hrest⟩, hs, x, hx => by
    have hkid : ∀ y ∈ g, y < p ∧ Stands nodes heap y := by
      intro y hy
      have hy' := hsub.subset hy
      refine ⟨kidsAt_lt hw hy', ?_⟩
      unfold kidsAt at hy'
      split at hy'
      · rename_i c hc
        exact ((stands_kids hw hs hc).2 y hy').1
      · simp at hy'
    have hl := hkid _ (getLastD_mem hne p)
    rw [List.flatten_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hkid x hx
    · obtain ⟨h1, h2⟩ := groupsOk_mem hw hrest hl.2 x hx
      exact ⟨by omega, h2⟩

/-- The groups hold no more cells than the cells up to `p` hold. -/
theorem groupsOk_length (hw : WfHeap nodes heap) :
    ∀ {p : Nat} {gs : List (List Nat)}, GroupsOk heap p gs →
      gs.flatten.length ≤ kidsSum heap (p + 1)
  | _, [], _ => by simp
  | p, g :: gs, ⟨hne, hsub, hrest⟩ => by
    have h1 := groupsOk_length hw hrest
    have hl : g.getLastD p < p := kidsAt_lt hw (hsub.subset (getLastD_mem hne p))
    have h2 := kidsSum_mono heap (show g.getLastD p + 1 ≤ p by omega)
    have h3 := hsub.length_le
    rw [List.flatten_cons, List.length_append, kidsSum_succ]
    omega

theorem groupsOk_append :
    ∀ {p : Nat} {gs : List (List Nat)} {g : List Nat},
      GroupsOk heap p (gs ++ [g]) ↔ GroupsOk heap p gs ∧ g ≠ [] ∧ g.Sublist (kidsAt heap (topOf p gs))
  | p, [], g => by simp [GroupsOk, topOf]
  | p, h :: gs, g => by
    simp only [List.cons_append, GroupsOk, topOf]
    rw [groupsOk_append]
    tauto

theorem topOf_append {p : Nat} {gs : List (List Nat)} {g : List Nat} :
    topOf p (gs ++ [g]) = g.getLastD (topOf p gs) := by
  induction gs generalizing p with
  | nil => rfl
  | cons h gs ih => exact ih

/-- The top of the stack is its last cell. -/
theorem topOf_last :
    ∀ {p : Nat} {gs : List (List Nat)}, GroupsOk heap p gs →
      (p :: gs.flatten).getLast? = some (topOf p gs)
  | p, [], _ => rfl
  | p, g :: gs, ⟨hne, _, hrest⟩ => by
    obtain ⟨g', a, rfl⟩ := (List.eq_nil_or_concat g).resolve_left hne
    have e1 : (g'.concat a).getLastD p = a := by simp
    have ih := topOf_last hrest
    rw [e1] at ih
    simp only [topOf, e1, List.flatten_cons, ← ih]
    rw [show p :: (g'.concat a ++ gs.flatten) = (p :: g') ++ (a :: gs.flatten) by simp,
      List.getLast?_append, ih]
    rfl

end Groups

/-! ## The inner loop of `cell` -/

/-- The cells a cell holds that the memo of a swap does not have. -/
def missingKids (r : eval.query.canon.Renamer) (s : eval.query.canon.Swap) (ks : List Usize) :
    List Usize :=
  ks.filter fun j => (memoGet r s j.val).isNone

/-- The inner loop of `cell`: pushes the cells the memo does not have, and says whether there is
one. -/
theorem cell_loop0_loop0_spec {r : eval.query.canon.Renamer} (hw : WfKeyTable r.memo)
    (s : eval.query.canon.Swap) (stack ks : alloc.vec.Vec Usize)
    (hroom : stack.val.length + ks.val.length ≤ Usize.max) :
    eval.query.canon.Renamer.cell_loop0_loop0 r.memo s stack ks false 0#usize ⦃ res =>
      res.1.val = stack.val ++ missingKids r s ks.val ∧
      res.2 = decide (missingKids r s ks.val ≠ []) ⦄ := by
  unfold eval.query.canon.Renamer.cell_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Bool × Usize) => ks.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ ks.val.length ∧
      q.1.val = stack.val ++ missingKids r s (ks.val.take q.2.2.val) ∧
      q.2.1 = decide (missingKids r s (ks.val.take q.2.2.val) ≠ []))
  · rintro ⟨st, mi, k⟩ ⟨hk, hst, hmi⟩
    simp only at hk hst hmi ⊢
    unfold eval.query.canon.Renamer.cell_loop0_loop0.body
    by_cases hlt : k < alloc.vec.Vec.len ks
    · have hlt' : k.val < ks.val.length := by simpa using hlt
      simp only [hlt, ↓reduceIte]
      step as ⟨j, hj⟩
      refine spec_bind (renamer_key_spec s j) ?_
      rintro t rfl
      refine spec_bind (get_spec r.memo _ hw) ?_
      intro o ho
      rw [keyGet_key] at ho
      have htake : ks.val.take (k.val + 1) = ks.val.take k.val ++ [j] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt', hj]; rfl
      have hmk : missingKids r s (ks.val.take (k.val + 1)) = missingKids r s (ks.val.take k.val) ++
          (if (memoGet r s j.val).isNone then [j] else []) := by
        rw [htake]
        unfold missingKids
        cases h : (memoGet r s j.val).isNone <;> simp [List.filter_append, h]
      have hml : (missingKids r s (ks.val.take k.val)).length ≤ k.val := by
        unfold missingKids
        exact (List.length_filter_le _ _).trans (by simp)
      cases o with
      | none =>
        have hn : memoGet r s j.val = none := by simpa using ho.symm
        simp only [Option.isNone_none, ↓reduceIte]
        have hsl : st.val.length < Usize.max := by rw [hst]; simp; omega
        step as ⟨st1, hst1⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hst1, hst, hk1, hmk, hn]; simp
        · rw [hk1, hmk, hn]; simp
      | some x =>
        have hn : (memoGet r s j.val).isNone = false := by
          rw [← ho]; simp
        simp only [Option.isNone_some, Bool.false_eq_true,
          ↓reduceIte, bind_ok]
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hst, hk1, hmk, hn]; simp
        · rw [hmi, hk1, hmk, hn]; simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hks : k.val = ks.val.length := by
        have : ¬ k.val < ks.val.length := by simpa using hlt
        omega
      rw [hks, List.take_length] at hst hmi
      exact ⟨hst, hmi⟩
  · exact ⟨by simp, by simp [missingKids], by simp [missingKids]⟩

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

/-! ## Popping the stack -/

/-- Dropping the top of a stack of groups leaves a stack of groups. -/
theorem groupsOk_dropLast {heap : eval.heap.Heap} {p : Nat} {gs : List (List Nat)}
    (h : GroupsOk heap p gs) (hne : gs ≠ []) :
    ∃ gs', GroupsOk heap p gs' ∧ gs'.flatten = gs.flatten.dropLast := by
  obtain ⟨gs0, g, rfl⟩ := (List.eq_nil_or_concat gs).resolve_left hne
  rw [List.concat_eq_append, groupsOk_append] at h
  obtain ⟨h0, hg, hsub⟩ := h
  obtain ⟨g', a, rfl⟩ := (List.eq_nil_or_concat g).resolve_left hg
  rw [List.concat_eq_append] at hsub ⊢
  by_cases hg' : g' = []
  · subst hg'
    exact ⟨gs0, h0, by simp⟩
  · refine ⟨gs0 ++ [g'], groupsOk_append.mpr ⟨h0, hg', (List.sublist_append_left g' [a]).trans
      hsub⟩, ?_⟩
    simp [← List.append_assoc]

/-- The stack without its top: empty for the cell alone, else a stack of groups. -/
theorem stack_dropLast {heap : eval.heap.Heap} {p : Nat} {gs : List (List Nat)}
    (h : GroupsOk heap p gs) :
    (gs = [] ∧ (p :: gs.flatten).dropLast = []) ∨
      ∃ gs', GroupsOk heap p gs' ∧ (p :: gs.flatten).dropLast = p :: gs'.flatten := by
  by_cases hne : gs = []
  · subst hne
    exact Or.inl ⟨rfl, rfl⟩
  · right
    obtain ⟨gs', h', e⟩ := groupsOk_dropLast h hne
    refine ⟨gs', h', ?_⟩
    have hf : gs.flatten ≠ [] := by
      obtain ⟨g, gs1, rfl⟩ := List.exists_cons_of_ne_nil hne
      simp only [List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
      intro hg
      exact absurd hg h.1
    rw [List.dropLast_cons_of_ne_nil hf, e]

section Top

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- The top of a stack of groups is at most the cell, and stands for something when it does. -/
theorem topOf_props (hw : WfHeap nodes heap) {p : Nat} {gs : List (List Nat)}
    (h : GroupsOk heap p gs) (hs : Stands nodes heap p) :
    topOf p gs ≤ p ∧ Stands nodes heap (topOf p gs) := by
  have hm : topOf p gs ∈ p :: gs.flatten := List.mem_of_getLast? (topOf_last h)
  rcases List.mem_cons.mp hm with e | e
  · rw [e]; exact ⟨le_refl _, hs⟩
  · obtain ⟨h1, h2⟩ := groupsOk_mem hw h hs _ e
    exact ⟨h1.le, h2⟩

/-- The cell of a cell that stands for something, and its kids, in an extension of the heap. -/
theorem kids_transfer (hw : WfHeap nodes heap) {H : eval.heap.Heap} (he : HeapExtends heap H)
    {p : Nat} {c : eval.heap.Cell} (hc : heap.cells.val[p]? = some c) :
    H.cells.val[p]? = some c ∧ cellKids H c = kidsAt heap p := by
  refine ⟨he.cell hc, ?_⟩
  unfold kidsAt
  rw [hc]
  simp only
  cases c
  case PathPush => rfl
  all_goals exact cellParts_extend he (hw.inv.index.spans hc)

end Top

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

/-! ## The loop of `cell` -/

/-- The top of a stack, as a number. -/
def topV (st : alloc.vec.Vec Usize) : Nat := (st.val.map (·.val)).getLastD 0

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
    NewKidsLe H0 H (kidsSum H0 (id + 1))

/-- The stack of the loop of `cell`: empty once the memo has the cell, else the cell and groups. -/
def CellStack (H0 : eval.heap.Heap) (s : eval.query.canon.Swap) (id : Nat)
    (r : eval.query.canon.Renamer) (st : alloc.vec.Vec Usize) : Prop :=
  (st.val = [] ∧ memoGet r s id ≠ none) ∨
    ∃ gs, st.val.map (·.val) = id :: gs.flatten ∧ GroupsOk H0 id gs

/-- The second part of the measure: none for an empty stack, more than any top for a top the memo
has, else the top. -/
def secOf (s : eval.query.canon.Swap) (id : Nat) (r : eval.query.canon.Renamer)
    (st : alloc.vec.Vec Usize) : Nat :=
  if st.val = [] then 0
  else if (memoGet r s (topV st)).isSome then 1 + id + st.val.length else topV st

/-- The measure of the loop of `cell`. -/
def cellMeasure (s : eval.query.canon.Swap) (id : Nat)
    (q : eval.query.canon.Renamer × eval.heap.Heap × alloc.vec.Vec Usize) : Nat :=
  missing q.1 s (id + 1) * (id + Usize.max + 2) + secOf s id q.1 q.2.2

section CellLoop

variable {nodes : List ir.program.Node} {H0 : eval.heap.Heap}

theorem stands_lt {p : Nat} (h : Stands nodes H0 p) : p < H0.cells.val.length := by
  rcases h with ⟨_, b⟩ | ⟨_, b⟩ | ⟨_, b⟩ | ⟨_, b⟩ | ⟨_, b⟩ <;> exact b.lt

theorem topV_eq {st : alloc.vec.Vec Usize} {id : Nat} {gs : List (List Nat)}
    (hgs : st.val.map (·.val) = id :: gs.flatten) (hG : GroupsOk H0 id gs) :
    topV st = topOf id gs := by
  unfold topV
  rw [hgs, List.getLastD_eq_getLast?, topOf_last hG]
  rfl

theorem secOf_le (hw : WfHeap nodes H0) {s : eval.query.canon.Swap} {id : Nat}
    (hs : Stands nodes H0 id) {r : eval.query.canon.Renamer} {st : alloc.vec.Vec Usize}
    {gs : List (List Nat)} (hgs : st.val.map (·.val) = id :: gs.flatten) (hG : GroupsOk H0 id gs) :
    secOf s id r st ≤ 1 + id + st.val.length := by
  have := (topOf_props hw hG hs).1
  rw [← topV_eq hgs hG] at this
  unfold secOf
  split
  · omega
  · split <;> omega

/-- Popping the top that the memo has. -/
theorem pop_ok (hw : WfHeap nodes H0) {s : eval.query.canon.Swap} {id : Nat}
    (hs : Stands nodes H0 id) {r : eval.query.canon.Renamer} {st st2 : alloc.vec.Vec Usize}
    {gs : List (List Nat)} (hgs : st.val.map (·.val) = id :: gs.flatten) (hG : GroupsOk H0 id gs)
    (hst2 : st2.val = st.val.take (st.val.length - 1))
    (htop : memoGet r s (topOf id gs) ≠ none) :
    CellStack H0 s id r st2 ∧ secOf s id r st2 + 1 ≤ 1 + id + st.val.length := by
  have hl : st.val.length = gs.flatten.length + 1 := by
    have := congrArg List.length hgs
    simp only [List.length_map, List.length_cons] at this
    exact this
  have h2 : st2.val.map (·.val) = (id :: gs.flatten).dropLast := by
    rw [hst2, List.map_take, hgs, List.dropLast_eq_take]
    simp [hl]
  have hl2 : st2.val.length = gs.flatten.length := by
    rw [hst2, List.length_take, hl]; omega
  rcases stack_dropLast hG with ⟨rfl, he⟩ | ⟨gs', hG', he⟩
  · rw [he] at h2
    have h2' : st2.val = [] := by simpa using h2
    refine ⟨Or.inl ⟨h2', htop⟩, ?_⟩
    simp only [secOf, h2', ↓reduceIte]
    omega
  · rw [he] at h2
    refine ⟨Or.inr ⟨gs', h2, hG'⟩, ?_⟩
    have := secOf_le hw hs (s := s) (r := r) h2 hG'
    omega

end CellLoop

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

/-- The loop of `cell`: once it is done the memo has the cell, and the heap and the memo grow as
`CellGrows` says. -/
theorem cell_loop0_spec {nodes : List ir.program.Node} {H0 : eval.heap.Heap}
    (hw0 : WfHeap nodes H0) (hwe : WfExprs nodes) {r0 : eval.query.canon.Renamer}
    {s : eval.query.canon.Swap} {Ra Rb : Key} (ha : PathRep H0 s.a.val Ra)
    (hb : PathRep H0 s.b.val Rb) (hinc : Incomparable Ra Rb) {id : Nat}
    (hs : Stands nodes H0 id)
    (hroomS : 2 * kidsSum H0 (id + 1) + 2 ≤ Usize.max)
    (hroomC : H0.cells.val.length + (id + 1) * (id + Ra.length + Rb.length + 1) + 1 ≤ Usize.max)
    (hroomM : r0.memo.entries.val.length + id + 2 ≤ Usize.max)
    (r : eval.query.canon.Renamer) (H : eval.heap.Heap) (st : alloc.vec.Vec Usize)
    (hg : CellGrows nodes H0 r0 s id (id + Ra.length + Rb.length + 1) r H)
    (hst : CellStack H0 s id r st) :
    eval.query.canon.Renamer.cell_loop0 r H s st ⦃ res =>
      CellGrows nodes H0 r0 s id (id + Ra.length + Rb.length + 1) res.1 res.2 ∧
      memoGet res.1 s id ≠ none ⦄ := by
  unfold eval.query.canon.Renamer.cell_loop0
  apply loop.spec_decr_nat (measure := cellMeasure s id)
    (inv := fun q => CellGrows nodes H0 r0 s id (id + Ra.length + Rb.length + 1) q.1 q.2.1 ∧
      CellStack H0 s id q.1 q.2.2)
  · rintro ⟨r1, H1, st1⟩ ⟨hg1, hst1⟩
    simp only at hg1 hst1 ⊢
    unfold eval.query.canon.Renamer.cell_loop0.body
    have hemp : alloc.vec.Vec.is_empty st1 = ok (decide (st1.length = 0)) := rfl
    rw [hemp, bind_ok]
    by_cases he : st1.val = []
    · have hd : decide (st1.length = 0) = true := by simp [alloc.vec.Vec.length, he]
      simp only [hd, ↓reduceIte, spec_ok]
      rcases hst1 with ⟨-, hm⟩ | ⟨gs, hgs, -⟩
      · exact ⟨hg1, hm⟩
      · rw [he] at hgs; simp at hgs
    have hd : decide (st1.length = 0) = false := by simp [alloc.vec.Vec.length, he]
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨gs, hgs, hG⟩ : ∃ gs, st1.val.map (·.val) = id :: gs.flatten ∧ GroupsOk H0 id gs := by
      rcases hst1 with ⟨h, -⟩ | h
      · exact absurd h he
      · exact h
    have hg1' := hg1
    obtain ⟨he1, hw1, hr1, hgrow1, hcells1, hent1, hnk1⟩ := hg1
    have hlen1 : 1 ≤ st1.val.length := by
      cases h : st1.val with
      | nil => exact absurd h he
      | cons => simp
    have hl1 : st1.val.length = gs.flatten.length + 1 := by
      have := congrArg List.length hgs
      simp only [List.length_map, List.length_cons] at this
      exact this
    have hflat := groupsOk_length hw0 hG
    obtain ⟨hTle, hTs⟩ := topOf_props hw0 hG hs
    obtain ⟨c0, hc0⟩ : ∃ c, H0.cells.val[topOf id gs]? = some c :=
      ⟨_, List.getElem?_eq_getElem (stands_lt hTs)⟩
    obtain ⟨hc1, hk1⟩ := kids_transfer hw0 he1 hc0
    have hkl : (kidsAt H0 (topOf id gs)).length ≤ kidsSum H0 (id + 1) :=
      kidsAt_le H0 (show topOf id gs < id + 1 by omega)
    step as ⟨i, hi⟩
    step as ⟨top, htop⟩
    have htv : top.val = topOf id gs := by
      have h1 := topOf_last hG
      rw [← hgs, List.getLast?_eq_getElem?] at h1
      simp only [List.length_map, List.getElem?_map] at h1
      have hi' : i.val = st1.val.length - 1 := by simpa using hi
      have hx : st1.val[i.val]? = some top := by
        rw [htop]; exact List.getElem?_eq_getElem (by omega)
      rw [← hi', hx] at h1
      simpa using h1
    have hTv : topV st1 = topOf id gs := topV_eq hgs hG
    refine spec_bind (renamer_key_spec s top) ?_
    rintro t rfl
    refine spec_bind (get_spec r1.memo _ hr1.1) ?_
    intro o ho
    rw [keyGet_key, htv] at ho
    have hsec1 : secOf s id r1 st1 = if (memoGet r1 s (topOf id gs)).isSome then
        1 + id + st1.val.length else topOf id gs := by
      simp only [secOf, he, ↓reduceIte, hTv]
    cases o with
    | some x =>
      simp only [Option.isSome_some, ↓reduceIte]
      obtain ⟨st2, hst2, hst2v⟩ := spec_imp_exists
        (alloc.vec.Vec.resize_spec core.clone.CloneUsize st1 i 0#usize (by rfl))
      rw [hst2, bind_ok, spec_ok]
      have hm : memoGet r1 s (topOf id gs) = some x.val := by simpa using ho.symm
      have hi' : i.val = st1.val.length - 1 := by simpa using hi
      rw [cellResize_take _ _ _ (by omega), hi'] at hst2v
      obtain ⟨hS, hsec⟩ := pop_ok hw0 hs hgs hG hst2v (by rw [hm]; simp)
      refine ⟨hg1', hS, ?_⟩
      have h1 : secOf s id r1 st1 = 1 + id + st1.val.length := by
        rw [hsec1, hm]; simp
      show missing r1 s (id + 1) * (id + Usize.max + 2) + secOf s id r1 st2 <
        missing r1 s (id + 1) * (id + Usize.max + 2) + secOf s id r1 st1
      omega
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have hm : memoGet r1 s (topOf id gs) = none := by simpa using ho.symm
      have hTs1 : Stands nodes H1 top.val := htv ▸ stands_extend he1 hTs
      have hc1' : H1.cells.val[top.val]? = some c0 := htv ▸ hc1
      obtain ⟨hko, -⟩ := stands_kids hw1 hTs1 hc1'
      refine spec_bind (kids_spec H1 top hc1' hko (by rw [hk1]; omega)) ?_
      intro ks hks
      have hksl : ks.val.length = (kidsAt H0 (topOf id gs)).length := by
        rw [← hk1, ← hks]; simp
      refine spec_bind (cell_loop0_loop0_spec hr1.1 s st1 ks (by omega)) ?_
      rintro ⟨st2, mi⟩ ⟨hst2, hmi⟩
      simp only at hst2 hmi
      simp only [uncurry_apply_pair]
      have hmkv : List.Sublist ((missingKids r1 s ks.val).map (·.val)) (kidsAt H0 (topOf id gs)) := by
        rw [← hk1, ← hks]; exact (List.filter_sublist).map _
      have hlmax : st1.val.length ≤ Usize.max := st1.property
      have hsecT : secOf s id r1 st1 = topOf id gs := by
        rw [hsec1, hm]; simp
      cases mi with
      | true =>
        simp only [↓reduceIte, spec_ok]
        have hne : missingKids r1 s ks.val ≠ [] := by simpa using hmi
        have hgne : (missingKids r1 s ks.val).map (·.val) ≠ [] := by simpa using hne
        have hG2 := groupsOk_append.mpr ⟨hG, hgne, hmkv⟩
        have hgs2 : st2.val.map (·.val) =
            id :: (gs ++ [(missingKids r1 s ks.val).map (·.val)]).flatten := by
          rw [hst2, List.map_append, hgs]; simp
        refine ⟨hg1', Or.inr ⟨_, hgs2, hG2⟩, ?_⟩
        have hT2 : topV st2 = ((missingKids r1 s ks.val).map (·.val)).getLastD (topOf id gs) := by
          rw [topV_eq hgs2 hG2, topOf_append]
        have hmem := getLastD_mem hgne (topOf id gs)
        rw [← hT2] at hmem
        have hlt2 : topV st2 < topOf id gs := kidsAt_lt hw0 (hmkv.subset hmem)
        have hnone : memoGet r1 s (topV st2) = none := by
          obtain ⟨k, hk, hkv⟩ := List.mem_map.mp hmem
          unfold missingKids at hk
          rw [List.mem_filter] at hk
          rw [← hkv]
          simpa using hk.2
        have hst2ne : st2.val ≠ [] := by rw [hst2]; simp [he]
        have hsec2 : secOf s id r1 st2 = topV st2 := by
          simp [secOf, hst2ne, hnone]
        show missing r1 s (id + 1) * (id + Usize.max + 2) + secOf s id r1 st2 <
          missing r1 s (id + 1) * (id + Usize.max + 2) + secOf s id r1 st1
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmk0 : missingKids r1 s ks.val = [] := by simpa using hmi
        rw [hmk0, List.append_nil] at hst2
        have hkids : ∀ j ∈ cellKids H1 c0, ∃ x, memoGet r1 s j = some x := by
          intro j hj
          rw [← hks] at hj
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
          have hk' : k ∉ missingKids r1 s ks.val := by rw [hmk0]; simp
          unfold missingKids at hk'
          rw [List.mem_filter] at hk'
          cases h : memoGet r1 s k.val with
          | none => exact absurd ⟨hk, by simp [h]⟩ hk'
          | some y => exact ⟨y, rfl⟩
        have hm0 := missing_le r0 s (id + 1)
        have hm1 := missing_pos hm (show topOf id gs < id + 1 by omega)
        have hB1 := Nat.mul_le_mul_right (id + Ra.length + Rb.length + 1) hm0
        have hB2 := Nat.mul_le_mul_right (id + Ra.length + Rb.length + 1) hm1
        rw [Nat.one_mul] at hB2
        have hp1 := heapExtends_path he1 ha
        have hp2 := heapExtends_path he1 hb
        refine spec_bind (build_spec hw1 hwe hr1 hp1 hp2 top hc1' hTs1 hkids
          (by rw [hk1]; omega) (by rw [htv]; omega)) ?_
        rintro ⟨x, r2, H2⟩ ⟨hr2, he2, hw2, hcr, hlen2, hnk2⟩
        simp only at hr2 he2 hw2 hcr hlen2 hnk2
        subst r2
        simp only [uncurry_apply_pair]
        refine spec_bind (renamer_key_spec s top) ?_
        rintro t rfl
        refine spec_bind (insert_spec r1.memo _ x hr1.1 (fun _ => by omega)) ?_
        rintro ⟨added, kt⟩ ⟨hins, hwk⟩
        simp only [uncurry_apply_pair]
        step as ⟨i1, hi1⟩
        obtain ⟨st3, hst3, hst3v⟩ := spec_imp_exists
          (alloc.vec.Vec.resize_spec core.clone.CloneUsize st2 i1 0#usize (by rfl))
        rw [hst3, bind_ok, spec_ok]
        have hi1' : i1.val = st1.val.length - 1 := by simpa using hi1
        rw [cellResize_take _ _ _ (by rw [hst2]; omega), hi1', hst2] at hst3v
        have hins' := keyGet_inserted hins
        simp only at hins'
        have hmg := memoGet_insert (r := r1) hins
        simp only at hmg
        have hsame : ∀ j, j ≠ topOf id gs →
            memoGet { memo := kt } s j = memoGet r1 s j := by
          intro j hj
          rw [hmg, htv]
          simp [Ne.symm hj]
        have hhas : memoGet { memo := kt } s (topOf id gs) = some x.val := by
          rw [hmg, htv, hm]; simp
        have hmiss := missing_add hsame hm (by rw [hhas]; simp) (id + 1) (by omega)
        have hK : missing r1 s (id + 1) * (id + Usize.max + 2) =
            missing { memo := kt } s (id + 1) * (id + Usize.max + 2) + (id + Usize.max + 2) := by
          rw [← hmiss, Nat.succ_mul]
        have hBm : missing r1 s (id + 1) * (id + Ra.length + Rb.length + 1) =
            missing { memo := kt } s (id + 1) * (id + Ra.length + Rb.length + 1) +
              (id + Ra.length + Rb.length + 1) := by
          rw [← hmiss, Nat.succ_mul]
        have hle := inserted_length hins
        simp only at hle
        have he12 := heapExtends_trans he1 he2
        obtain ⟨hS, hsec⟩ := pop_ok hw0 hs hgs hG hst3v (by rw [hhas]; simp)
        refine ⟨⟨he12, hw2, renamerRep_insert (renamerRep_extend he2 hr1)
          (heapExtends_path he12 ha) (heapExtends_path he12 hb) hinc hins hwk hcr, ?_, ?_, ?_,
          newKidsLe_trans hw1 he2 hnk1 (newKidsLe_mono hnk2 (by rw [hk1]; exact hkl))⟩,
          hS, ?_⟩
        · intro a b i v h
          rw [hins', hgrow1 a b i v h]
          simp
        · rw [htv] at hlen2
          simp only
          omega
        · simp only
          omega
        · show missing { memo := kt } s (id + 1) * (id + Usize.max + 2) +
              secOf s id { memo := kt } st3 <
            missing r1 s (id + 1) * (id + Usize.max + 2) + secOf s id r1 st1
          omega
  · exact ⟨hg, hst⟩

/-! ## `Renamer::cell` and `Renamer::place` -/

/-- `Renamer::cell`: the cell renamed by the swap of the roots, with a memo that keeps every entry
it had; each cell up to the cell adds at most `id + |Ra| + |Rb| + 1` cells and one entry, and each
cell added holds at most as many cells as the cells up to the cell hold (`kids`). -/
theorem cell_kids_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    (hwe : WfExprs nodes) {r : eval.query.canon.Renamer} (hr : RenamerRep nodes heap r)
    {s : eval.query.canon.Swap} {Ra Rb : Key} (ha : PathRep heap s.a.val Ra)
    (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb) (id : Usize)
    (hs : Stands nodes heap id.val)
    (hroomS : 2 * kidsSum heap (id.val + 1) + 2 ≤ Usize.max)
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
      NewKidsLe heap res.2.2 (kidsSum heap (id.val + 1)) ⦄ := by
  unfold eval.query.canon.Renamer.cell
  step as ⟨st, hst⟩
  have hst' : st.val.map (·.val) = id.val :: ([] : List (List Nat)).flatten := by
    simp [hst, alloc.vec.Vec.new]
  refine spec_bind (cell_loop0_spec hw hwe ha hb hinc hs hroomS hroomC hroomM r heap st
    ⟨heapExtends_refl _, hw, hr, fun _ _ _ _ h => h, le_refl _, le_refl _, newKidsLe_refl _ _⟩
    (Or.inr ⟨[], hst', trivial⟩)) ?_
  rintro ⟨r1, H1⟩ ⟨⟨he1, hw1, hr1, hgrow, hcells, hent, hnk⟩, hm⟩
  simp only at he1 hw1 hr1 hgrow hcells hent hnk hm
  simp only [uncurry_apply_pair]
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hm
  refine spec_bind (renamer_get_spec hr1.1 s id hj) ?_
  intro x hx
  simp only [spec_ok]
  have hm0 := Nat.mul_le_mul_right (id.val + Ra.length + Rb.length + 1) (missing_le r s (id.val + 1))
  have hm1 := missing_le r s (id.val + 1)
  refine ⟨he1, hw1, hr1, hgrow, ?_, by omega, by omega, hnk⟩
  rw [hx]
  exact memoGet_renamed hr1 (heapExtends_path he1 ha) (heapExtends_path he1 hb) hj

/-- `Renamer::cell`: the cell renamed by the swap of the roots, with a memo that keeps every entry
it had; each cell up to the cell adds at most `id + |Ra| + |Rb| + 1` cells and one entry. -/
theorem cell_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    (hwe : WfExprs nodes) {r : eval.query.canon.Renamer} (hr : RenamerRep nodes heap r)
    {s : eval.query.canon.Swap} {Ra Rb : Key} (ha : PathRep heap s.a.val Ra)
    (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb) (id : Usize)
    (hs : Stands nodes heap id.val)
    (hroomS : 2 * kidsSum heap (id.val + 1) + 2 ≤ Usize.max)
    (hroomC : heap.cells.val.length + (id.val + 1) * (id.val + Ra.length + Rb.length + 1) + 1 ≤
      Usize.max)
    (hroomM : r.memo.entries.val.length + id.val + 2 ≤ Usize.max) :
    eval.query.canon.Renamer.cell r heap s id ⦃ res =>
      HeapExtends heap res.2.2 ∧ WfHeap nodes res.2.2 ∧ RenamerRep nodes res.2.2 res.2.1 ∧
      (∀ a b i v, keyGet r.memo a b i = some v → keyGet res.2.1.memo a b i = some v) ∧
      CellRenamed nodes res.2.2 (swapK Ra Rb) id.val res.1.val ∧
      res.2.2.cells.val.length ≤
        heap.cells.val.length + (id.val + 1) * (id.val + Ra.length + Rb.length + 1) ∧
      res.2.1.memo.entries.val.length ≤ r.memo.entries.val.length + id.val + 1 ⦄ :=
  spec_mono (cell_kids_spec hw hwe hr ha hb hinc id hs hroomS hroomC hroomM) fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- `Renamer::place`: the place with its frame renamed by the swap of the roots (`rP`). -/
theorem place_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    (hwe : WfExprs nodes) {r : eval.query.canon.Renamer} (hr : RenamerRep nodes heap r)
    {s : eval.query.canon.Swap} {Ra Rb : Key} (ha : PathRep heap s.a.val Ra)
    (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb) {p : eval.outcome.Place}
    {π : Place} (hp : PlaceRep nodes heap p π)
    (hroomS : 2 * kidsSum heap (p.frame.val + 1) + 2 ≤ Usize.max)
    (hroomC : heap.cells.val.length + (p.frame.val + 1) * (p.frame.val + Ra.length + Rb.length + 1)
      + 1 ≤ Usize.max)
    (hroomM : r.memo.entries.val.length + p.frame.val + 2 ≤ Usize.max) :
    eval.query.canon.Renamer.place r heap s p ⦃ res =>
      HeapExtends heap res.2.2 ∧ WfHeap nodes res.2.2 ∧ RenamerRep nodes res.2.2 res.2.1 ∧
      (∀ a b i v, keyGet r.memo a b i = some v → keyGet res.2.1.memo a b i = some v) ∧
      PlaceRep nodes res.2.2 res.1 (rP (swapK Ra Rb) π) ∧
      res.2.2.cells.val.length ≤
        heap.cells.val.length + (p.frame.val + 1) * (p.frame.val + Ra.length + Rb.length + 1) ∧
      res.2.1.memo.entries.val.length ≤ r.memo.entries.val.length + p.frame.val + 1 ⦄ := by
  unfold eval.query.canon.Renamer.place
  have hs : Stands nodes heap p.frame.val := Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hp.1⟩)))
  refine spec_bind (cell_spec hw hwe hr ha hb hinc p.frame hs hroomS hroomC hroomM) ?_
  rintro ⟨i, r1, H1⟩ ⟨he1, hw1, hr1, hgrow, hcr, hcells, hent⟩
  simp only at he1 hw1 hr1 hgrow hcr hcells hent
  simp only [uncurry_apply_pair, spec_ok]
  exact ⟨he1, hw1, hr1, hgrow, ⟨renamed_frame hcr (heapExtends_frame he1 hp.1), hp.2⟩, hcells,
    hent⟩

end Lemma.Link.QueryCanon
