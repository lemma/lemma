module
public import Proofs.Query.RustCanonCell
public import Proofs.QueryRenameOwn
import all Aeneas.Data.List.List

/-! Part C4 of goal 5, `all_below` of `core/src/eval/query/canon.rs`: whether every instance that a
cell holds, at any depth, is at a key below the root.

`all_below_spec` proves it exactly against a statement of the heap (`AllBelow`): every `Instance`
cell that the cell reaches through the cells that `kids` gives (`Reach`) has a key that the root
begins. The search is depth first with a table of the cells seen: a cell is popped, and the first
time it is seen its key is checked and the cells it holds are pushed. The measure is the number of
cells not seen, then the length of the stack. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryCanon

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren

/-! ## Reaching cells -/

/-- The cell `j` is the cell `i` or, at any depth, a cell that `kids` gives for it. -/
inductive Reach (heap : eval.heap.Heap) : Nat → Nat → Prop where
  | refl (i : Nat) : Reach heap i i
  | step {i k j : Nat} {c : eval.heap.Cell} (hc : heap.cells.val[i]? = some c)
      (hk : k ∈ cellKids heap c) (hr : Reach heap k j) : Reach heap i j

/-- An `Instance` cell has a key that the root `R` begins. -/
def InstBelow (heap : eval.heap.Heap) (R : Key) (j : Nat) : Prop :=
  ∀ d p sp, heap.cells.val[j]? = some (.Instance d p sp) → ∀ k, PathRep heap p.val k → R <+: k

/-- Every `Instance` cell that the cell `i` reaches has a key that the root `R` begins. -/
def AllBelow (heap : eval.heap.Heap) (R : Key) (i : Nat) : Prop :=
  ∀ j, Reach heap i j → InstBelow heap R j

section Reach

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem reach_snoc {i m k : Nat} {c : eval.heap.Cell} (h : Reach heap i m)
    (hc : heap.cells.val[m]? = some c) (hk : k ∈ cellKids heap c) : Reach heap i k := by
  revert hc hk
  induction h with
  | refl => intro hc hk; exact .step hc hk (.refl _)
  | step hc' hk' _ ih => intro hc hk; exact .step hc' hk' (ih hc hk)

theorem reach_stands (hw : WfHeap nodes heap) {i j : Nat} (h : Reach heap i j)
    (hs : Stands nodes heap i) : Stands nodes heap j := by
  induction h with
  | refl => exact hs
  | step hc hk _ ih => exact ih ((stands_kids hw hs hc).2 _ hk).1

/-- The key of an `Instance` cell that stands for something. -/
theorem stands_instance {j : Nat} (hs : Stands nodes heap j) {d p : Usize} {sp : eval.heap.Span}
    (hc : heap.cells.val[j]? = some (.Instance d p sp)) : ∃ k, PathRep heap p.val k := by
  rcases hs with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact (kind_ne h.kind ⟨_, hc, rfl⟩ (by simp [cellKind])).elim
  · exact (kind_ne h.kind ⟨_, hc, rfl⟩ (by simp [cellKind])).elim
  · exact (kind_ne h.kind ⟨_, hc, rfl⟩ (by simp [cellKind])).elim
  · cases h with
    | mk h' _ hp _ _ =>
      cases Lists.cell_eq hc h'
      exact ⟨_, hp⟩
  · exact (kind_ne h.kind ⟨_, hc, rfl⟩ (by simp [cellKind])).elim

end Reach

/-! ## Counting the cells not seen -/

/-- The sum of `f` over the cells below `n` that `p` holds of. -/
def wsum (f : Nat → Nat) (p : Nat → Bool) (n : Nat) : Nat :=
  (((List.range n).filter p).map f).sum

theorem wsum_succ (f : Nat → Nat) (p : Nat → Bool) (n : Nat) :
    wsum f p (n + 1) = wsum f p n + (if p n then f n else 0) := by
  unfold wsum
  rw [List.range_succ, List.filter_append]
  cases h : p n <;> simp [h]

theorem wsum_eq {f : Nat → Nat} {p p' : Nat → Bool} :
    ∀ {n : Nat}, (∀ j < n, p' j = p j) → wsum f p' n = wsum f p n
  | 0, _ => rfl
  | n + 1, h => by
    rw [wsum_succ, wsum_succ, h n (by omega), wsum_eq (fun j hj => h j (by omega))]

/-- Dropping the cell `t` from `p` lowers the sum by `f t`. -/
theorem wsum_drop {f : Nat → Nat} {p p' : Nat → Bool} {t : Nat}
    (hsame : ∀ j, j ≠ t → p' j = p j) (ht : p t = true) (ht' : p' t = false) :
    ∀ n, t < n → wsum f p' n + f t = wsum f p n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [wsum_succ, wsum_succ]
    by_cases e : n = t
    · subst e
      rw [wsum_eq (fun j hj => hsame j (by omega)), ht, ht']
      simp
    · rw [hsame n e, ← wsum_drop hsame ht ht' n (by omega)]
      omega

theorem wsum_le (f : Nat → Nat) (p : Nat → Bool) (n : Nat) :
    wsum f p n ≤ wsum f (fun _ => true) n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    rw [wsum_succ, wsum_succ]
    split <;> simp <;> omega

theorem kidsSum_eq (heap : eval.heap.Heap) (n : Nat) :
    wsum (fun j => (kidsAt heap j).length) (fun _ => true) n = kidsSum heap n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wsum_succ, kidsSum_succ, ih]; rfl

theorem wsum_one (n : Nat) : wsum (fun _ => 1) (fun _ => true) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wsum_succ, ih]; rfl

/-! ## The table of the cells seen -/

/-- Whether the table has no entry of the cell `j`. -/
def unseenAt (seen : eval.table.KeyTable) (j : Nat) : Bool := (keyGet seen j 0 0).isNone

theorem keyGet_none_iff (t : eval.table.KeyTable) (key : Usize × Usize × Usize) :
    keyGet t key.1.val key.2.1.val key.2.2.val = none ↔ ∀ e ∈ t.entries.val, e.key ≠ key := by
  rw [keyGet_eq, Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro h e he hk
    exact h e he ((keyIs_iff key e).mpr hk)
  · intro h e he hk
    exact h e he ((keyIs_iff key e).mp (by simpa using hk))

/-- `KeyTable::insert` of a cell: whether the table had no entry of it, and the table with one. -/
theorem seen_insert {seen : eval.table.KeyTable} {top : Usize} {p : Bool × eval.table.KeyTable}
    (h : Inserted seen (top, 0#usize, 0#usize) 0#usize p) :
    (p.1 = unseenAt seen top.val) ∧
    (∀ j, unseenAt p.2 j = (unseenAt seen j && decide (j ≠ top.val))) ∧
    p.2.entries.val.length = seen.entries.val.length + (if unseenAt seen top.val then 1 else 0) := by
  have hk := keyGet_inserted h
  have hn : keyGet seen top.val 0 0 = none ↔ ∀ e ∈ seen.entries.val, e.key ≠ (top, 0#usize, 0#usize) :=
    keyGet_none_iff seen (top, 0#usize, 0#usize)
  obtain ⟨added, t'⟩ := p
  rcases h with ⟨rfl, hnew, he⟩ | ⟨rfl, ⟨e, he, hek⟩, ht⟩
  · have hu : unseenAt seen top.val = true := by
      unfold unseenAt
      rw [hn.mpr hnew]
      rfl
    refine ⟨hu.symm, fun j => ?_, by simp [he, hu]⟩
    unfold unseenAt
    rw [hk]
    by_cases e : j = top.val
    · subst e
      simp [hn.mpr hnew]
    · simp [e, Ne.symm e]
  · have hu : unseenAt seen top.val = false := by
      unfold unseenAt
      have : keyGet seen top.val 0 0 ≠ none := fun h0 => hn.mp h0 e he hek
      cases h0 : keyGet seen top.val 0 0
      · exact absurd h0 this
      · rfl
    subst ht
    refine ⟨hu.symm, fun j => ?_, by simp [hu]⟩
    by_cases e : j = top.val
    · subst e
      simp [hu]
    · simp [e]

/-! ## The loop that pushes the cells a cell holds -/

theorem all_below_loop0_loop0_spec (stack ks : alloc.vec.Vec Usize)
    (hroom : stack.val.length + ks.val.length ≤ Usize.max) :
    eval.query.canon.all_below_loop0_loop0 stack ks 0#usize ⦃ res =>
      res.val = stack.val ++ ks.val ⦄ := by
  unfold eval.query.canon.all_below_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => ks.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ks.val.length ∧ q.1.val = stack.val ++ ks.val.take q.2.val)
  · rintro ⟨st, k⟩ ⟨hk, hst⟩
    simp only at hk hst ⊢
    unfold eval.query.canon.all_below_loop0_loop0.body
    by_cases hlt : k < alloc.vec.Vec.len ks
    · have hlt' : k.val < ks.val.length := by simpa using hlt
      simp only [hlt, ↓reduceIte]
      step as ⟨j, hj⟩
      have hsl : st.val.length < Usize.max := by rw [hst]; simp; omega
      step as ⟨st1, hst1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hst1, hst, hk1, List.take_add_one, List.getElem?_eq_getElem hlt', hj]
      simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hks : k.val = ks.val.length := by
        have : ¬ k.val < ks.val.length := by simpa using hlt
        omega
      rw [hst, hks, List.take_length]
  · exact ⟨by simp, by simp⟩

/-! ## The search -/

/-- What the search keeps: the cells seen and the cells of the stack are reached; the entries and
the stack are counted by the cells not seen; while every key so far is below the root, the cells
seen have keys below the root, the cells they hold are seen or on the stack, and so is the cell;
once a key is not, the cell is not all below. -/
def DfsInv (heap : eval.heap.Heap) (R : Key) (id : Nat)
    (q : eval.table.KeyTable × alloc.vec.Vec Usize × Bool) : Prop :=
  WfKeyTable q.1 ∧
  (∀ j, unseenAt q.1 j = false → j < heap.cells.val.length ∧ Reach heap id j) ∧
  (∀ x ∈ q.2.1.val, Reach heap id x.val) ∧
  q.1.entries.val.length + wsum (fun _ => 1) (unseenAt q.1) heap.cells.val.length =
    heap.cells.val.length ∧
  q.2.1.val.length + wsum (fun j => (kidsAt heap j).length) (unseenAt q.1) heap.cells.val.length ≤
    1 + kidsSum heap heap.cells.val.length ∧
  (q.2.2 = true →
    (∀ j, unseenAt q.1 j = false → InstBelow heap R j) ∧
    (∀ j, unseenAt q.1 j = false → ∀ c, heap.cells.val[j]? = some c → ∀ k ∈ cellKids heap c,
      unseenAt q.1 k = false ∨ ∃ x ∈ q.2.1.val, x.val = k) ∧
    (unseenAt q.1 id = false ∨ ∃ x ∈ q.2.1.val, x.val = id)) ∧
  (q.2.2 = false → ¬ AllBelow heap R id)

/-- The measure of the search: the cells not seen, then the length of the stack. -/
def dfsMeasure (heap : eval.heap.Heap) (q : eval.table.KeyTable × alloc.vec.Vec Usize × Bool) :
    Nat :=
  wsum (fun _ => 1) (unseenAt q.1) heap.cells.val.length * (Usize.max + 1) + q.2.1.val.length

section Dfs

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- A cell seen for the first time: its key is checked and the cells it holds are pushed. -/
theorem dfs_new (hw : WfHeap nodes heap) {id : Nat} (hs : Stands nodes heap id) {R : Key}
    {seen seen1 : eval.table.KeyTable} {stack stack1 stack2 : alloc.vec.Vec Usize} {top : Usize}
    {c : eval.heap.Cell} {ok2 : Bool}
    (hinv : DfsInv heap R id (seen, stack, true)) (hwk1 : WfKeyTable seen1)
    (hsplit : stack.val = stack1.val ++ [top]) (hu : unseenAt seen top.val = true)
    (hu1 : ∀ j, unseenAt seen1 j = (unseenAt seen j && decide (j ≠ top.val)))
    (hlen1 : seen1.entries.val.length = seen.entries.val.length + 1)
    (hc : heap.cells.val[top.val]? = some c)
    (hok2 : ok2 = true ↔ InstBelow heap R top.val)
    {ks : List Usize} (hks : ks.map (·.val) = cellKids heap c)
    (hst2 : stack2.val = stack1.val ++ ks) :
    DfsInv heap R id (seen1, stack2, ok2) ∧
      dfsMeasure heap (seen1, stack2, ok2) < dfsMeasure heap (seen, stack, true) := by
  obtain ⟨-, hseen, hstk, hent, hroom, hok, -⟩ := hinv
  simp only at hseen hstk hent hroom hok
  obtain ⟨hib, hcl, hid⟩ := hok trivial
  have hrt : Reach heap id top.val := hstk top (by rw [hsplit]; simp)
  have hN : top.val < heap.cells.val.length := stands_lt (reach_stands hw hrt hs)
  have hsame : ∀ j, j ≠ top.val → unseenAt seen1 j = unseenAt seen j := by
    intro j hj; rw [hu1]; simp [hj]
  have ht1 : unseenAt seen1 top.val = false := by rw [hu1]; simp
  have hw1 := wsum_drop (f := fun _ => 1) hsame hu ht1 _ hN
  have hwk := wsum_drop (f := fun j => (kidsAt heap j).length) hsame hu ht1 _ hN
  have hka : (kidsAt heap top.val).length = ks.length := by
    have e : kidsAt heap top.val = cellKids heap c := by unfold kidsAt; rw [hc]
    rw [e, ← hks]; simp
  have hl : stack.val.length = stack1.val.length + 1 := by rw [hsplit]; simp
  have hl2 : stack2.val.length = stack1.val.length + ks.length := by rw [hst2]; simp
  have hseen1 : ∀ j, unseenAt seen1 j = false → j = top.val ∨ unseenAt seen j = false := by
    intro j hj
    by_cases e : j = top.val
    · exact Or.inl e
    · rw [hsame j e] at hj; exact Or.inr hj
  have hks' : ∀ x ∈ ks, Reach heap id x.val := by
    intro x hx
    exact reach_snoc hrt hc (by rw [← hks]; exact List.mem_map_of_mem hx)
  have hmax : ks.length ≤ Usize.max := by
    have := stack2.property
    simp only [hl2] at this
    omega
  refine ⟨⟨hwk1, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj
    rcases hseen1 j hj with rfl | hj
    · exact ⟨hN, hrt⟩
    · exact hseen j hj
  · intro x hx
    simp only at hx
    rw [hst2, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hstk x (by rw [hsplit]; simp [hx])
    · exact hks' x hx
  · simp only
    omega
  · simp only
    omega
  · intro hok2t
    simp only
    have hib' : InstBelow heap R top.val := hok2.mp hok2t
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rcases hseen1 j hj with rfl | hj
      · exact hib'
      · exact hib j hj
    · intro j hj c' hc' k hk
      rw [hst2]
      rcases hseen1 j hj with rfl | hj
      · cases Lists.cell_eq hc hc'
        right
        rw [← hks] at hk
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
        exact ⟨x, by simp [hx], rfl⟩
      · rcases hcl j hj c' hc' k hk with hk' | ⟨x, hx, rfl⟩
        · by_cases e : k = top.val
          · left; rw [e]; exact ht1
          · left; rw [hsame k e]; exact hk'
        · rw [hsplit, List.mem_append] at hx
          rcases hx with hx | hx
          · right; exact ⟨x, by simp [hx], rfl⟩
          · left
            simp only [List.mem_singleton] at hx
            rw [hx]; exact ht1
    · rcases hid with hid | ⟨x, hx, rfl⟩
      · left
        by_cases e : id = top.val
        · rw [e]; exact ht1
        · rw [hsame id e]; exact hid
      · rw [hsplit, List.mem_append] at hx
        rcases hx with hx | hx
        · right; exact ⟨x, by simp [hst2, hx], rfl⟩
        · left
          simp only [List.mem_singleton] at hx
          rw [hx]; exact ht1
  · intro hf hall
    simp only at hf
    rw [hf] at hok2
    exact absurd (hok2.mpr (hall _ hrt)) (by simp)
  · unfold dfsMeasure
    simp only
    have e : wsum (fun _ => 1) (unseenAt seen) heap.cells.val.length * (Usize.max + 1) =
        wsum (fun _ => 1) (unseenAt seen1) heap.cells.val.length * (Usize.max + 1) +
          (Usize.max + 1) := by
      rw [← hw1, Nat.succ_mul]
    omega

/-- A cell seen before: it is dropped. -/
theorem dfs_old {id : Nat} {R : Key} {seen seen1 : eval.table.KeyTable}
    {stack stack1 : alloc.vec.Vec Usize} {top : Usize}
    (hinv : DfsInv heap R id (seen, stack, true)) (hwk1 : WfKeyTable seen1)
    (hsplit : stack.val = stack1.val ++ [top]) (hu : unseenAt seen top.val = false)
    (hu1 : ∀ j, unseenAt seen1 j = (unseenAt seen j && decide (j ≠ top.val)))
    (hlen1 : seen1.entries.val.length = seen.entries.val.length) :
    DfsInv heap R id (seen1, stack1, true) ∧
      dfsMeasure heap (seen1, stack1, true) < dfsMeasure heap (seen, stack, true) := by
  have hf : unseenAt seen1 = unseenAt seen := by
    funext j
    rw [hu1]
    by_cases e : j = top.val
    · subst e; simp [hu]
    · simp [e]
  obtain ⟨-, hseen, hstk, hent, hroom, hok, -⟩ := hinv
  simp only at hseen hstk hent hroom hok
  obtain ⟨hib, hcl, hid⟩ := hok trivial
  have hl : stack.val.length = stack1.val.length + 1 := by rw [hsplit]; simp
  have hmem : ∀ x ∈ stack.val, x ∈ stack1.val ∨ unseenAt seen x.val = false := by
    intro x hx
    rw [hsplit, List.mem_append] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · simp only [List.mem_singleton] at hx
      rw [hx]; exact Or.inr hu
  refine ⟨⟨hwk1, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [hf]; exact hseen
  · intro x hx; exact hstk x (by rw [hsplit]; simp [hx])
  · simp only [hf]; omega
  · simp only [hf]; omega
  · intro _
    simp only [hf]
    refine ⟨hib, ?_, ?_⟩
    · intro j hj c hc k hk
      rcases hcl j hj c hc k hk with h | ⟨x, hx, rfl⟩
      · exact Or.inl h
      · rcases hmem x hx with h | h
        · exact Or.inr ⟨x, h, rfl⟩
        · exact Or.inl h
    · rcases hid with h | ⟨x, hx, rfl⟩
      · exact Or.inl h
      · rcases hmem x hx with h | h
        · exact Or.inr ⟨x, h, rfl⟩
        · exact Or.inl h
  · intro h; simp at h
  · unfold dfsMeasure
    simp only [hf]
    omega

/-- With an empty stack, every cell the cell reaches is seen. -/
theorem dfs_closed {id : Nat} {seen : eval.table.KeyTable}
    (hcl : ∀ j, unseenAt seen j = false → ∀ c, heap.cells.val[j]? = some c →
      ∀ k ∈ cellKids heap c, unseenAt seen k = false)
    (hid : unseenAt seen id = false) : ∀ j, Reach heap id j → unseenAt seen j = false := by
  intro j h
  induction h with
  | refl => exact hid
  | step hc hk _ ih => exact ih (hcl _ hid _ hc _ hk)

end Dfs

section Loop

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- `kids` then the loop that pushes them. -/
theorem push_case {P : ControlFlow (eval.table.KeyTable × alloc.vec.Vec Usize × Bool) Bool → Prop}
    (top : Usize) {c : eval.heap.Cell} (hc : heap.cells.val[top.val]? = some c)
    (hko : KidsOk heap c) (stack1 : alloc.vec.Vec Usize)
    (hroom : stack1.val.length + (cellKids heap c).length + 1 ≤ Usize.max)
    (seen1 : eval.table.KeyTable) (ok2 : Bool)
    (h : ∀ (stack2 : alloc.vec.Vec Usize) (ks : List Usize), ks.map (·.val) = cellKids heap c →
      stack2.val = stack1.val ++ ks → P (cont (seen1, stack2, ok2))) :
    (do
      let ks ← eval.query.canon.kids heap top
      let stack2 ← eval.query.canon.all_below_loop0_loop0 stack1 ks 0#usize
      ok (cont (seen1, stack2, ok2))) ⦃ P ⦄ := by
  refine spec_bind (kids_spec heap top hc hko (by omega)) ?_
  intro ks hks
  have hl : ks.val.length = (cellKids heap c).length := by rw [← hks]; simp
  refine spec_bind (all_below_loop0_loop0_spec stack1 ks (by omega)) ?_
  intro st2 hst2
  simp only [spec_ok]
  exact h st2 ks.val hks hst2

theorem instBelow_not {R : Key} {j : Nat} {c : eval.heap.Cell} (hc : heap.cells.val[j]? = some c)
    (hn : cellKind c ≠ 3) : InstBelow heap R j := by
  intro d p sp h
  rw [hc] at h
  cases h
  simp [cellKind] at hn

/-- The search of `all_below`. -/
theorem all_below_loop0_spec (hw : WfHeap nodes heap) {id : Nat} (hs : Stands nodes heap id)
    {R : Key} (pre : alloc.vec.Vec eval.heap.Seg) (hpre : List.Forall₂ SegRep pre.val R)
    (hroomK : kidsSum heap heap.cells.val.length + 1 ≤ Usize.max)
    (hroomN : heap.cells.val.length + 1 ≤ Usize.max)
    (seen : eval.table.KeyTable) (stack : alloc.vec.Vec Usize) (ok1 : Bool)
    (hinv : DfsInv heap R id (seen, stack, ok1)) :
    eval.query.canon.all_below_loop0 heap pre seen stack ok1 ⦃ b =>
      (b = true ↔ AllBelow heap R id) ⦄ := by
  unfold eval.query.canon.all_below_loop0
  apply loop.spec_decr_nat (measure := dfsMeasure heap) (inv := DfsInv heap R id)
  · rintro ⟨seen, st, ok1⟩ hinv
    unfold eval.query.canon.all_below_loop0.body
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      have := hinv.2.2.2.2.2.2 rfl
      simpa using this
    | true =>
      simp only [↓reduceIte]
      have hemp : alloc.vec.Vec.is_empty st = ok (decide (st.length = 0)) := rfl
      rw [hemp, bind_ok]
      have hinv' := hinv
      obtain ⟨hwk, hseen, hstk, hent, hroom, hok, -⟩ := hinv
      simp only at hwk hseen hstk hent hroom hok
      obtain ⟨hib, hcl, hid⟩ := hok trivial
      by_cases he : st.val = []
      · have hd : decide (st.length = 0) = true := by simp [alloc.vec.Vec.length, he]
        simp only [hd, ↓reduceIte, spec_ok, true_iff]
        have hcl' : ∀ j, unseenAt seen j = false → ∀ c, heap.cells.val[j]? = some c →
            ∀ k ∈ cellKids heap c, unseenAt seen k = false := by
          intro j hj c hc k hk
          rcases hcl j hj c hc k hk with h | ⟨x, hx, -⟩
          · exact h
          · rw [he] at hx; cases hx
        have hid' : unseenAt seen id = false := by
          rcases hid with h | ⟨x, hx, -⟩
          · exact h
          · rw [he] at hx; cases hx
        intro j hj
        exact hib j (dfs_closed hcl' hid' j hj)
      have hd : decide (st.length = 0) = false := by simp [alloc.vec.Vec.length, he]
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have hlen1 : 1 ≤ st.val.length := by
        cases h : st.val with
        | nil => exact absurd h he
        | cons => simp
      step as ⟨i, hi⟩
      step as ⟨top, htop⟩
      have hi' : i.val = st.val.length - 1 := by simpa using hi
      obtain ⟨st1, hst1, hst1v⟩ := spec_imp_exists
        (alloc.vec.Vec.resize_spec core.clone.CloneUsize st i 0#usize (by rfl))
      rw [hst1, bind_ok]
      rw [cellResize_take _ _ _ (by omega), hi'] at hst1v
      have hsplit : st.val = st1.val ++ [top] := by
        rw [hst1v]
        have hx : st.val[i.val]? = some top := by
          rw [htop]; exact List.getElem?_eq_getElem (by omega)
        rw [hi'] at hx
        have hl' : st.val.length - 1 < st.val.length := by omega
        conv_lhs => rw [← List.take_append_drop (st.val.length - 1) st.val]
        rw [List.drop_eq_getElem_cons hl',
          List.drop_eq_nil_of_le (show st.val.length ≤ st.val.length - 1 + 1 by omega)]
        rw [List.getElem?_eq_getElem hl'] at hx
        simp only [Option.some.injEq] at hx
        rw [hx]
      have hrt : Reach heap id top.val := hstk top (by rw [hsplit]; simp)
      have hts : Stands nodes heap top.val := reach_stands hw hrt hs
      have hN : top.val < heap.cells.val.length := stands_lt hts
      refine spec_bind (insert_spec seen (top, 0#usize, 0#usize) 0#usize hwk ?_) ?_
      · intro hnew
        have hn : keyGet seen top.val 0 0 = none ↔
            ∀ e ∈ seen.entries.val, e.key ≠ (top, 0#usize, 0#usize) :=
          keyGet_none_iff seen (top, 0#usize, 0#usize)
        have hu : unseenAt seen top.val = true := by
          unfold unseenAt
          rw [hn.mpr hnew]
          rfl
        have := wsum_drop (f := fun _ => 1) (p' := fun j => unseenAt seen j && decide (j ≠ top.val))
          (fun j hj => by simp [hj]) hu (by simp) _ hN
        omega
      rintro ⟨b1, seen1⟩ ⟨hins, hwk1⟩
      obtain ⟨hb1, hu1, hl1⟩ := seen_insert hins
      simp only at hb1 hu1 hl1
      simp only [uncurry_apply_pair]
      cases hb : unseenAt seen top.val with
      | false =>
        rw [hb] at hb1
        subst hb1
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        exact dfs_old hinv' hwk1 hsplit hb hu1 (by simpa [hb] using hl1)
      | true =>
        rw [hb] at hb1
        subst hb1
        simp only [↓reduceIte]
        obtain ⟨c, hc⟩ : ∃ c, heap.cells.val[top.val]? = some c :=
          ⟨_, List.getElem?_eq_getElem hN⟩
        have hix : alloc.vec.Vec.index_usize heap.cells top = ok c := by
          simpa [alloc.vec.Vec.index_slice_index] using vec_index_ok hc
        rw [hix, bind_ok]
        obtain ⟨hko, -⟩ := stands_kids hw hts hc
        have hwkt := wsum_drop (f := fun j => (kidsAt heap j).length)
          (p' := fun j => unseenAt seen j && decide (j ≠ top.val))
          (fun j hj => by simp [hj]) hb (by simp) _ hN
        have hka : kidsAt heap top.val = cellKids heap c := by unfold kidsAt; rw [hc]
        rw [hka] at hwkt
        have hkl : st1.val.length + (cellKids heap c).length + 1 ≤ Usize.max := by
          have : st.val.length = st1.val.length + 1 := by rw [hsplit]; simp
          have := wsum_le (fun j => (kidsAt heap j).length)
            (fun j => unseenAt seen j && decide (j ≠ top.val)) heap.cells.val.length
          rw [kidsSum_eq] at this
          omega
        have hnew := fun ok2 (hok2 : ok2 = true ↔ InstBelow heap R top.val)
          (stack2 : alloc.vec.Vec Usize) (ks : List Usize)
          (hks : ks.map (·.val) = cellKids heap c) (hst2 : stack2.val = st1.val ++ ks) =>
          dfs_new hw hs hinv' hwk1 hsplit hb hu1 (by simpa [hb] using hl1) hc hok2 hks hst2
        cases c
        all_goals simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
        case PathEnd | PathPush =>
          simp only [spec_ok]
          exact hnew true (iff_of_true rfl (instBelow_not hc (by simp [cellKind]))) st1 []
            (by simp [cellKids, cellParts]) (by simp)
        case Subject | Source | Violation => simp [KidsOk] at hko
        case Instance d p sp =>
          obtain ⟨k, hpk⟩ := stands_instance hts hc
          refine spec_bind (Pₘ := fun ok2 => ok2 = decide (R <+: k))
            (spec_bind (Encode.path_segments_spec heap hw p k hpk) fun v hv =>
              starts_with_spec (pre := alloc.vec.Vec.deref pre) (segs := alloc.vec.Vec.deref v)
                (by simpa [alloc.vec.Vec.deref] using hpre)
                (by simpa [alloc.vec.Vec.deref] using hv.1)) ?_
          intro ok2 hok2
          refine push_case top hc hko st1 hkl seen1 ok2 fun stack2 ks hks hst2 =>
            hnew ok2 ?_ stack2 ks hks hst2
          rw [hok2, decide_eq_true_iff]
          constructor
          · intro h d' p' sp' hc' k' hk'
            rw [hc] at hc'
            cases hc'
            rw [← Lists.pathFun hpk _ hk']
            exact h
          · intro h
            exact h d p sp hc k hpk
        all_goals
          exact push_case top hc hko st1 hkl seen1 true (fun stack2 ks hks hst2 =>
            hnew true (iff_of_true rfl (instBelow_not hc (by simp [cellKind]))) stack2 ks hks hst2)
  · exact hinv

/-- `all_below`: whether every `Instance` cell that the cell reaches has a key that the root
begins (`AllBelow`), for a cell that stands for something. -/
theorem all_below_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (id root : Usize) (hs : Stands nodes heap id.val) {R : Key}
    (hR : PathRep heap root.val R)
    (hroomK : kidsSum heap heap.cells.val.length + 1 ≤ Usize.max)
    (hroomN : heap.cells.val.length + 1 ≤ Usize.max) :
    eval.query.canon.all_below heap id root ⦃ b => (b = true ↔ AllBelow heap R id.val) ⦄ := by
  unfold eval.query.canon.all_below
  refine spec_bind (Encode.path_segments_spec heap hw root R hR) ?_
  rintro pre ⟨hpre, -⟩
  obtain ⟨seen, hseen, hse, hwk⟩ := spec_imp_exists new_spec
  rw [hseen, bind_ok]
  step as ⟨st, hst⟩
  have hstv : st.val = [id] := by simpa [alloc.vec.Vec.new] using hst
  have hun : unseenAt seen = fun _ => true := by
    funext j
    simp [unseenAt, keyGet_eq, hse]
  apply all_below_loop0_spec hw hs pre hpre hroomK hroomN seen st true
  refine ⟨hwk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hun] at hj
    cases hj
  · intro x hx
    rw [hstv, List.mem_singleton] at hx
    rw [hx]
    exact .refl _
  · simp only [hun, hse, List.length_nil, wsum_one]
    omega
  · simp only [hun, hstv, kidsSum_eq, List.length_singleton]
    omega
  · intro _
    refine ⟨?_, ?_, Or.inr ⟨id, by simp [hstv], rfl⟩⟩
    · intro j hj
      rw [hun] at hj
      cases hj
    · intro j hj
      rw [hun] at hj
      cases hj
  · intro h
    cases h

end Loop

/-! ## `AllBelow` and `oP (Below R R)`

`AllBelow` asks only for the keys. `oV` asks also that every table is `Distinct`, which
`all_below` does not check: a place below the root is all below (`allBelow_of_oP`), and the
converse holds for a place whose tables are distinct (`oP (fun _ => True) π`, `oP_iff_allBelow`). -/

section Bridge

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem allBelow_cell {R : Key} {i : Nat} {c : eval.heap.Cell}
    (hc : heap.cells.val[i]? = some c) :
    AllBelow heap R i ↔ InstBelow heap R i ∧ ∀ k ∈ cellKids heap c, AllBelow heap R k := by
  constructor
  · intro h
    exact ⟨h i (.refl _), fun k hk j hj => h j (.step hc hk hj)⟩
  · rintro ⟨h0, h1⟩ j hj
    cases hj with
    | refl => exact h0
    | step hc' hk hr =>
      cases Lists.cell_eq hc hc'
      exact h1 _ hk j hr

theorem allBelow_kids {R : Key} {i : Nat} {c : eval.heap.Cell}
    (hc : heap.cells.val[i]? = some c) (hn : cellKind c ≠ 3) :
    AllBelow heap R i ↔ ∀ k ∈ cellKids heap c, AllBelow heap R k := by
  rw [allBelow_cell hc]
  exact ⟨fun h => h.2, fun h => ⟨instBelow_not hc hn, h⟩⟩

/-- A cell of a key holds no instance. -/
theorem allBelow_path {R : Key} {p : Nat} {k : Key} (hp : PathRep heap p k) :
    AllBelow heap R p := by
  intro j hj
  cases hj with
  | refl =>
    obtain ⟨c, hc, hk⟩ := hp.kind
    exact instBelow_not hc (by rw [hk]; decide)
  | step hc hk _ =>
    cases hp with
    | nil h0 => cases Lists.cell_eq hc h0; simp [cellKids, cellParts] at hk
    | push h0 _ _ => cases Lists.cell_eq hc h0; simp [cellKids] at hk

/-- The values of a table laid out by its rows: the `Inst` cell of the instance of a row, or a
part of the key of a row. -/
theorem layout_cover {VS : List Nat} :
    ∀ (rs : List eval.heap.Row) (o : Nat), KeyedLayout heap o rs (VS.drop o) →
      ∀ x ∈ VS.drop o, ∃ r ∈ rs, heap.cells.val[x]? = some (.Inst r.instance) ∨
        x ∈ (VS.drop r.key_start.val).take r.key_len.val
  | [], o, hl, x, hx => by
    simp only [KeyedLayout] at hl
    rw [hl] at hx
    cases hx
  | r :: rs, o, hl, x, hx => by
    cases hd : VS.drop o with
    | nil =>
      rw [hd] at hl
      simp [KeyedLayout] at hl
    | cons v vs' =>
      rw [hd] at hl hx
      obtain ⟨hv, hst, hlen, hl'⟩ := hl
      have hd1 : VS.drop (o + 1) = vs' := by
        have : VS.drop (o + 1) = (VS.drop o).drop 1 := by simp [List.drop_drop]
        rw [this, hd]
        rfl
      have hd2 : VS.drop (o + 1 + r.key_len.val) = vs'.drop r.key_len.val := by
        rw [← hd1, List.drop_drop]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨r, List.mem_cons_self, Or.inl hv⟩
      · rw [← List.take_append_drop r.key_len.val vs', List.mem_append] at hx
        rcases hx with hx | hx
        · rw [← hd1, ← hst] at hx
          exact ⟨r, List.mem_cons_self, Or.inr hx⟩
        · rw [← hd2] at hx hl'
          obtain ⟨r', hr', h⟩ := layout_cover rs _ hl' x hx
          exact ⟨r', List.mem_cons_of_mem _ hr', h⟩

end Bridge

section Bridge

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem below_self (R k : Key) : Below R R k ↔ R <+: k := by simp [Below]

/-- A frame below the root is all below, and a frame whose tables are distinct is below the root
when it is all below. -/
theorem frame_allBelow (hw : WfHeap nodes heap) (R : Key) {i : Nat} {Φ : Frame}
    (h : FrameRep nodes heap i Φ) :
    (oF (Below R R) Φ → AllBelow heap R i) ∧
      (oF (fun _ => True) Φ → AllBelow heap R i → oF (Below R R) Φ) := by
  refine FrameRep.rec
    (motive_1 := fun i x _ => (oV (Below R R) x → AllBelow heap R i) ∧
      (oV (fun _ => True) x → AllBelow heap R i → oV (Below R R) x))
    (motive_2 := fun i x _ => (oT (Below R R) x → AllBelow heap R i) ∧
      (oT (fun _ => True) x → AllBelow heap R i → oT (Below R R) x))
    (motive_3 := fun i x _ => (oI (Below R R) x → AllBelow heap R i) ∧
      (oI (fun _ => True) x → AllBelow heap R i → oI (Below R R) x))
    (motive_4 := fun i x _ => (oF (Below R R) x → AllBelow heap R i) ∧
      (oF (fun _ => True) x → AllBelow heap R i → oF (Below R R) x))
    (motive_5 := fun xs al _ => (oArgs (Below R R) al → ∀ a ∈ xs, AllBelow heap R a.thunk.val) ∧
      (oArgs (fun _ => True) al → (∀ a ∈ xs, AllBelow heap R a.thunk.val) →
        oArgs (Below R R) al))
    (motive_6 := fun vs rs rl _ => (oRows (Below R R) rl →
        (∀ r ∈ rs, AllBelow heap R r.instance.val) ∧
        ∀ r ∈ rs, ∀ x ∈ (vs.drop r.key_start.val).take r.key_len.val, AllBelow heap R x) ∧
      (oRows (fun _ => True) rl → (∀ r ∈ rs, AllBelow heap R r.instance.val) →
        (∀ r ∈ rs, ∀ x ∈ (vs.drop r.key_start.val).take r.key_len.val, AllBelow heap R x) →
        oRows (Below R R) rl))
    (motive_7 := fun a b _ => (oTs (Below R R) b → ∀ x ∈ a, AllBelow heap R x) ∧
      (oTs (fun _ => True) b → (∀ x ∈ a, AllBelow heap R x) → oTs (Below R R) b))
    (motive_8 := fun a b _ => (oVs (Below R R) b → ∀ x ∈ a, AllBelow heap R x) ∧
      (oVs (fun _ => True) b → (∀ x ∈ a, AllBelow heap R x) → oVs (Below R R) b))
    ?k_bool ?k_num ?k_amt ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
    ?k_vCons h
  case k_bool =>
    intro i b h
    have e := allBelow_kids (R := R) h (by simp [cellKind])
    simp only [cellKids, cellParts, List.not_mem_nil, false_imp_iff, imp_true_iff,
      iff_true] at e
    exact ⟨fun _ => e, fun _ _ => by simp [oV]⟩
  case k_num =>
    intro i x r q h _ _ _
    have e := allBelow_kids (R := R) h (by simp [cellKind])
    simp only [cellKids, cellParts, List.not_mem_nil, false_imp_iff, imp_true_iff,
      iff_true] at e
    exact ⟨fun _ => e, fun _ _ => by simp [oV]⟩
  case k_amt =>
    intro i x r m q n h _ _ _ _
    have e := allBelow_kids (R := R) h (by simp [cellKind])
    simp only [cellKids, cellParts, List.not_mem_nil, false_imp_iff, imp_true_iff,
      iff_true] at e
    exact ⟨fun _ => e, fun _ _ => by simp [oV]⟩
  case k_text =>
    intro i s ps h _ _
    have e := allBelow_kids (R := R) h (by simp [cellKind])
    simp only [cellKids, cellParts, List.not_mem_nil, false_imp_iff, imp_true_iff,
      iff_true] at e
    exact ⟨fun _ => e, fun _ _ => by simp [oV]⟩
  case k_range =>
    intro i a b x y h _ _ ihx ihy
    have e := allBelow_kids (R := R) h (by simp [cellKind])
    simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at e
    simp only [oV_range]
    exact ⟨fun ⟨h1, h2⟩ => e.mpr ⟨ihx.1 h1, ihy.1 h2⟩,
      fun ⟨h1, h2⟩ hab => ⟨ihx.2 h1 (e.mp hab).1, ihy.2 h2 (e.mp hab).2⟩⟩
  case k_list =>
    intro i s ts h _ _ ih
    have e := allBelow_kids (R := R) h (by simp [cellKind])
    simp only [cellKids, cellParts] at e
    simp only [oV]
    exact ⟨fun h1 => e.mpr (ih.1 h1), fun h1 hab => ih.2 h1 (e.mp hab)⟩
  case k_inst =>
    intro i j I h _ ih
    have e := allBelow_kids (R := R) h (by simp [cellKind])
    simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at e
    simp only [oV_inst]
    exact ⟨fun h1 => e.mpr (ih.1 h1), fun h1 hab => ih.2 h1 (e.mp hab)⟩
  case k_keyed =>
    intro i s v rl h _ _ hr ih
    have e := allBelow_kids (R := R) h (by simp [cellKind])
    simp only [cellKids, cellParts, List.mem_append, List.mem_map] at e
    have hl : KeyedLayout heap 0 (spanOf heap.rows.val s) (spanIds heap v) := hw.inv.valid i _ h
    have hcov := layout_cover (VS := spanIds heap v) _ 0 (by simpa using hl)
    simp only [List.drop_zero] at hcov
    simp only [oV]
    constructor
    · rintro ⟨h1, -⟩
      obtain ⟨hri, hrk⟩ := ih.1 h1
      refine e.mpr fun k hk => ?_
      rcases hk with ⟨r, hr, rfl⟩ | hk
      · exact hri r hr
      · obtain ⟨r, hr, hx | hx⟩ := hcov k hk
        · rw [allBelow_kids hx (by simp [cellKind])]
          simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
          exact hri r hr
        · exact hrk r hr k hx
    · rintro ⟨h1, hd⟩ hab
      have hk := e.mp hab
      refine ⟨ih.2 h1 (fun r hr => hk _ (Or.inl ⟨r, hr, rfl⟩)) (fun r _ x hx => hk x (Or.inr ?_)),
        hd⟩
      exact (List.drop_subset _ _) ((List.take_subset _ _) hx)
  case k_ready =>
    intro i v x h _ ih
    have e := allBelow_kids (R := R) h (by simp [cellKind])
    simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at e
    simp only [oT_ready]
    exact ⟨fun h1 => e.mpr (ih.1 h1), fun h1 hab => ih.2 h1 (e.mp hab)⟩
  case k_pending =>
    intro i e' f x Φ h _ _ ih
    have e := allBelow_kids (R := R) h (by simp [cellKind])
    simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at e
    simp only [oT_pending]
    exact ⟨fun h1 => e.mpr (ih.1 h1), fun h1 hab => ih.2 h1 (e.mp hab)⟩
  case k_mk =>
    intro i d p s dl k al h _ hp _ _ ih
    have e := allBelow_cell (R := R) h
    simp only [cellKids, cellParts, List.mem_cons, List.mem_map, forall_eq_or_imp,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at e
    have hib : InstBelow heap R i ↔ R <+: k := by
      constructor
      · intro hb
        exact hb _ _ _ h k hp
      · intro hk d' p' s' hc' k' hk'
        rw [h] at hc'
        cases hc'
        rw [← Lists.pathFun hp _ hk']
        exact hk
    have hpa : AllBelow heap R p.val := allBelow_path hp
    simp only [oI_mk, below_self]
    rw [e, hib]
    have hargs : oArgs (Below R R) al ↔ ∀ a ∈ al, oT (Below R R) a.2 := oArgs_iff _ al
    have hargsT : oArgs (fun _ => True) al ↔ ∀ a ∈ al, oT (fun _ => True) a.2 := oArgs_iff _ al
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hpa, ih.1 (hargs.mpr h2)⟩
    · rintro ⟨-, h2⟩ ⟨h1, -, h3⟩
      exact ⟨h1, hargs.mp (ih.2 (hargsT.mpr h2) h3)⟩
  case k_root =>
    intro i j o I ol h _ _ ihj
    have e := allBelow_kids (R := R) h (by simp [cellKind])
    simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at e
    simp only [oF, oBs, and_true]
    exact ⟨fun h1 => e.mpr (ihj.1 h1), fun h1 hab => ihj.2 h1 (e.mp hab)⟩
  case k_cons =>
    intro i j p o b I bl ol t n e' h _ _ _ _ _ _ ihj iht ihp
    have e := allBelow_kids (R := R) h (by simp [cellKind])
    simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at e
    simp only [oF, oBs] at ihp ⊢
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact e.mpr ⟨ihj.1 h1, iht.1 h2, ihp.1 ⟨h1, h3⟩⟩
    · rintro ⟨h1, h2, h3⟩ hab
      obtain ⟨a1, a2, a3⟩ := e.mp hab
      have hI := ihj.2 h1 a1
      exact ⟨hI, iht.2 h2 a2, (ihp.2 ⟨h1, h3⟩ a3).2⟩
  case k_argsNil =>
    refine ⟨fun _ a ha => ?_, fun _ _ => by simp [oArgs]⟩
    cases ha
  case k_argsCons =>
    intro a xs l t rest _ _ _ iht ihr
    simp only [oArgs, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨h1, h2⟩ => ⟨iht.1 h1, ihr.1 h2⟩,
      fun ⟨h1, h2⟩ ⟨a1, a2⟩ => ⟨iht.2 h1 a1, ihr.2 h2 a2⟩⟩
  case k_rowsNil =>
    intro vs
    refine ⟨fun _ => ⟨fun r hr => ?_, fun r hr => ?_⟩, fun _ _ _ => by simp [oRows]⟩
    · cases hr
    · cases hr
  case k_rowsCons =>
    intro vs r xs I ks rest _ _ _ _ ihi ihk ihr
    simp only [oRows, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨a1, a2⟩ := ihr.1 h3
      exact ⟨⟨ihi.1 h1, a1⟩, ⟨ihk.1 h2, a2⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
      exact ⟨⟨ihi.2 h1 b1, ihk.2 h2 c1⟩, ihr.2 h3 b2 c2⟩
  case k_thNil =>
    refine ⟨fun _ x hx => ?_, fun _ _ => by simp [oTs]⟩
    cases hx
  case k_thCons =>
    intro a b l1 l2 _ _ ih1 ih2
    simp only [oTs, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨h1, h2⟩ => ⟨ih1.1 h1, ih2.1 h2⟩,
      fun ⟨h1, h2⟩ ⟨a1, a2⟩ => ⟨ih1.2 h1 a1, ih2.2 h2 a2⟩⟩
  case k_vNil =>
    refine ⟨fun _ x hx => ?_, fun _ _ => by simp [oVs]⟩
    cases hx
  case k_vCons =>
    intro a b l1 l2 _ _ ih1 ih2
    simp only [oVs, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨h1, h2⟩ => ⟨ih1.1 h1, ih2.1 h2⟩,
      fun ⟨h1, h2⟩ ⟨a1, a2⟩ => ⟨ih1.2 h1 a1, ih2.2 h2 a2⟩⟩

/-- A place below the root is all below: the premise of `world_rename` passes the check. -/
theorem allBelow_of_oP (hw : WfHeap nodes heap) {R : Key} {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) (h : oP (Below R R) π) : AllBelow heap R p.frame.val :=
  (frame_allBelow hw R hp.1).1 h

/-- For a place whose tables are distinct (`oP (fun _ => True) π`), all below is below the
root. -/
theorem oP_iff_allBelow (hw : WfHeap nodes heap) {R : Key} {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) (hd : oP (fun _ => True) π) :
    AllBelow heap R p.frame.val ↔ oP (Below R R) π :=
  ⟨(frame_allBelow hw R hp.1).2 hd, (frame_allBelow hw R hp.1).1⟩

end Bridge

end Lemma.Link.QueryCanon
