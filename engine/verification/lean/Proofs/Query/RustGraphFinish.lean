module
public import Proofs.Query.RustGraphCore
import all Aeneas.Data.List.List

/-! Part C5 of goal 5, `GraphBuilder::finish` of `engine/src/core/eval/query/graph.rs` (G9, proof plan 2.8):
the graph it returns is well formed and spells exactly the keys that the graph of the builder spells
(`finish_spec`), so exactly those that what the builder has been given spells
(`finish_spells`).

`finish` lists the nodes after and before each node, marks the nodes reached from the start
(`ahead`) and those from which an end is reached (`behind`) by two searches over a stack, numbers in
order the start and the nodes marked both ways, and keeps the edges between such nodes and the ends
reached. Each search ends with its marks closed under the edges (`Closed`): every node marked has
every node after it (before it) marked. That is all the proof needs: a key spelled from a node
reached from the start passes only nodes reached from the start from which an end is reached, so it
is spelled by the edges kept; and an edge or end kept is one of the builder, by a numbering that is
one to one. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable

/-- Keep the producer equation alongside its postcondition when a
subsequent pass consumes or discards the output. -/
theorem graphCall {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) :
    x ⦃ y => x = ok y ∧ P y ⦄ := by
  obtain ⟨y, call, post⟩ := spec_imp_exists h
  rw [call, spec_ok]
  exact ⟨rfl,post⟩

/-! ## Marks -/

/-- A list of lists of nodes, one per node, each below `n`. -/
def AdjOK (adj : List (alloc.vec.Vec Usize)) (n : Nat) : Prop :=
  adj.length = n ∧ ∀ (x : Nat) l, adj[x]? = some l → ∀ y ∈ l.val, y.val < n

/-- Every node in the list of the node `z` is marked. -/
def Closed (adj : List (alloc.vec.Vec Usize)) (m : List Bool) (z : Nat) : Prop :=
  ∀ l, adj[z]? = some l → ∀ y ∈ l.val, m[y.val]? = some true

/-- The marks `m'` keep those of `m`. -/
def Mono (m m' : List Bool) : Prop := ∀ (z : Nat), m[z]? = some true → m'[z]? = some true

theorem Mono.refl (m : List Bool) : Mono m m := fun _ h => h

theorem Mono.trans {m m' m'' : List Bool} (h1 : Mono m m') (h2 : Mono m' m'') : Mono m m'' :=
  fun z h => h2 z (h1 z h)

theorem Closed.mono {adj : List (alloc.vec.Vec Usize)} {m m' : List Bool} {z : Nat}
    (h : Closed adj m z) (hm : Mono m m') : Closed adj m' z :=
  fun l hl y hy => hm _ (h l hl y hy)

theorem count_set_true : ∀ (m : List Bool) (y : Nat), m[y]? = some false →
    (m.set y true).count false + 1 = m.count false
  | [], _, h => by simp at h
  | a :: m, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp
  | a :: m, y + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    have := count_set_true m y h
    simp only [List.set_cons_succ, List.count_cons]
    omega

theorem mono_set_true (m : List Bool) (y : Nat) : Mono m (m.set y true) := by
  intro z hz
  by_cases hzy : z = y
  · subst hzy
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hz).1]
  · rw [List.getElem?_set_ne (fun h => hzy h.symm)]
    exact hz

theorem set_true_self {m : List Bool} {y : Nat} (hy : y < m.length) :
    (m.set y true)[y]? = some true := by
  rw [List.getElem?_set_self hy]

/-- A node whose mark is not `true` in a list of the length is marked `false`. -/
theorem mark_cases {m : List Bool} {y : Nat} (hy : y < m.length) :
    m[y]? = some true ∨ m[y]? = some false := by
  rw [List.getElem?_eq_getElem hy]
  cases m[y] <;> simp

/-- What the search keeps: the marks have the length, every node on the stack is marked and below
`n`, every marked node is on the stack or closed (or is `x`, the node being visited), and the stack
is no longer than the marked nodes. -/
def DfsInv (adj : List (alloc.vec.Vec Usize)) (n : Nat) (m : List Bool) (st : List Usize)
    (x : Option Nat) : Prop :=
  m.length = n ∧ (∀ y ∈ st, m[y.val]? = some true ∧ y.val < n) ∧
    (∀ (z : Nat), m[z]? = some true → (∃ y ∈ st, y.val = z) ∨ x = some z ∨ Closed adj m z) ∧
    st.length + m.count false ≤ n

/-- Visiting a node marks every unmarked node in its list and pushes it. -/
theorem dfs_visit_step {adj : List (alloc.vec.Vec Usize)} {n : Nat}
    {m : List Bool} {st : List Usize} {x : Nat} (hI : DfsInv adj n m st (some x)) {y : Usize}
    (hy : y.val < n) (hyf : m[y.val]? = some false) :
    DfsInv adj n (m.set y.val true) (st ++ [y]) (some x) ∧
      (m.set y.val true).count false + 1 = m.count false := by
  obtain ⟨hl, hst, hcl, hc⟩ := hI
  have hcnt := count_set_true m y.val hyf
  refine ⟨⟨by simp [hl], fun z hz => ?_, fun z hz => ?_, by simp; omega⟩, hcnt⟩
  · rcases List.mem_append.mp hz with hz | hz
    · exact ⟨mono_set_true m y.val _ (hst z hz).1, (hst z hz).2⟩
    · simp only [List.mem_singleton] at hz
      subst hz
      exact ⟨set_true_self (by omega), hy⟩
  · by_cases hzy : z = y.val
    · subst hzy
      exact Or.inl ⟨y, by simp, rfl⟩
    · rw [List.getElem?_set_ne (fun h => hzy h.symm)] at hz
      rcases hcl z hz with ⟨w, hw, hwz⟩ | hx | hz'
      · exact Or.inl ⟨w, List.mem_append_left _ hw, hwz⟩
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (hz'.mono (mono_set_true m y.val)))

/-- Popping the last node of the stack: the rest of the stack, while visiting it. -/
theorem dfs_pop {adj : List (alloc.vec.Vec Usize)} {n : Nat} {m : List Bool} {st : List Usize}
    {x : Usize} (hI : DfsInv adj n m (st ++ [x]) none) : DfsInv adj n m st (some x.val) ∧
      m[x.val]? = some true ∧ x.val < n := by
  obtain ⟨hl, hst, hcl, hc⟩ := hI
  refine ⟨⟨hl, fun y hy => hst y (List.mem_append_left _ hy), fun z hz => ?_,
    by simp at hc; omega⟩, (hst x (by simp)).1, (hst x (by simp)).2⟩
  rcases hcl z hz with ⟨w, hw, hwz⟩ | h2 | h3
  · rcases List.mem_append.mp hw with hw | hw
    · exact Or.inl ⟨w, hw, hwz⟩
    · simp only [List.mem_singleton] at hw
      subst hw
      exact Or.inr (Or.inl (by rw [hwz]))
  · simp at h2
  · exact Or.inr (Or.inr h3)

/-- After visiting every node in the list of `x`, `x` is closed. -/
theorem dfs_visited {adj : List (alloc.vec.Vec Usize)} {n : Nat} {m : List Bool}
    {st : List Usize} {x : Nat} (hI : DfsInv adj n m st (some x)) (hx : Closed adj m x) :
    DfsInv adj n m st none := by
  obtain ⟨hl, hst, hcl, hc⟩ := hI
  refine ⟨hl, hst, fun z hz => ?_, hc⟩
  rcases hcl z hz with h1 | h2 | h3
  · exact Or.inl h1
  · simp only [Option.some.injEq] at h2
    subst h2
    exact Or.inr (Or.inr hx)
  · exact Or.inr (Or.inr h3)

/-- The stack split at its last node. -/
theorem stack_split {st : List Usize} (hn : 0 < st.length) :
    ∃ x, st[st.length - 1]? = some x ∧ st = st.take (st.length - 1) ++ [x] := by
  refine ⟨st[st.length - 1], List.getElem?_eq_getElem (by omega), ?_⟩
  have := List.take_append_drop (st.length - 1) st
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)] at this
  exact this.symm

/-! ## The two searches -/

theorem vec_len_lt {α : Type} (v : alloc.vec.Vec α) (j : Usize) (h : j < alloc.vec.Vec.len v) :
    j.val < v.val.length := by
  have := alloc.vec.Vec.len_val v
  simp only [alloc.vec.Vec.length] at this
  scalar_tac

theorem vec_len_ge {α : Type} (v : alloc.vec.Vec α) (j : Usize) (hj : j.val ≤ v.val.length)
    (h : ¬ j < alloc.vec.Vec.len v) : j.val = v.val.length := by
  have := alloc.vec.Vec.len_val v
  simp only [alloc.vec.Vec.length] at this
  scalar_tac

theorem take_succ_of {α : Type} {l : List α} {j : Nat} {y : α} (hy : l[j]? = some y) :
    l.take (j + 1) = l.take j ++ [y] := by
  rw [List.take_add_one, hy, Option.toList_some]

/-- The visit of a node in the search from the start: every node after it is marked. -/
theorem ahead_inner_spec (outs : alloc.vec.Vec (alloc.vec.Vec Usize)) {n : Nat}
    (hadj : AdjOK outs.val n) {x : Usize} {l : alloc.vec.Vec Usize}
    (hl : outs.val[x.val]? = some l) (ahead : alloc.vec.Vec Bool) (stack : alloc.vec.Vec Usize)
    {M : Nat} (hI : DfsInv outs.val n ahead.val stack.val (some x.val))
    (hM : 2 * ahead.val.count false + stack.val.length + 1 ≤ M) :
    eval.query.graph.GraphBuilder.finish_loop2_loop0 outs ahead stack x 0#usize ⦃ r =>
      DfsInv outs.val n r.1.val r.2.val none ∧ Mono ahead.val r.1.val ∧
      2 * r.1.val.count false + r.2.val.length + 1 ≤ M ⦄ := by
  unfold eval.query.graph.GraphBuilder.finish_loop2_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Bool × alloc.vec.Vec Usize × Usize =>
      l.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ l.val.length ∧ DfsInv outs.val n q.1.val q.2.1.val (some x.val) ∧
      Mono ahead.val q.1.val ∧ (∀ y ∈ l.val.take q.2.2.val, q.1.val[y.val]? = some true) ∧
      2 * q.1.val.count false + q.2.1.val.length + 1 ≤ M)
  · rintro ⟨a, st, j⟩ ⟨hj, hI', hmono, htk, hM'⟩
    dsimp only at hj hI' hmono htk hM' ⊢
    unfold eval.query.graph.GraphBuilder.finish_loop2_loop0.body
    rw [vec_index_ok hl, bind_ok]
    by_cases hlt : j < alloc.vec.Vec.len l
    · simp only [hlt, ↓reduceIte]
      have hlt' := vec_len_lt l j hlt
      obtain ⟨y, hy⟩ : ∃ y, l.val[j.val]? = some y := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hy, bind_ok]
      have hyn : y.val < n := hadj.2 x.val l hl y (List.mem_of_getElem? hy)
      have hal : y.val < a.val.length := by rw [hI'.1]; exact hyn
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      rcases mark_cases hal with hyt | hyf
      · rw [vec_index_ok hyt, bind_ok]
        simp only [↓reduceIte, bind_ok]
        show (do
          let j1 ← j + 1#usize
          ok (cont (a, st, j1))) ⦃ _ ⦄
        rw [hj1, bind_ok, spec_ok]
        dsimp only
        refine ⟨⟨by omega, hI', hmono, fun z hz => ?_, hM'⟩, by omega⟩
        rw [hj1', take_succ_of hy] at hz
        rcases List.mem_append.mp hz with hz | hz
        · exact htk z hz
        · simp only [List.mem_singleton] at hz; rw [hz]; exact hyt
      · rw [vec_index_ok hyf, bind_ok]
        show (do
          let p ← (do
            let r ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) a y
            let stack2 ← alloc.vec.Vec.push st y
            ok (r.2 true, stack2))
          let j1 ← j + 1#usize
          ok (cont (p.1, p.2, j1))) ⦃ _ ⦄
        rw [vec_index_mut_ok hyf, bind_ok]
        obtain ⟨hI2, hcnt⟩ := dfs_visit_step hI' hyn hyf
        have hstl : st.val.length < Usize.max := by
          have h1 := hI'.2.2.2
          have h2 : a.val.length ≤ Usize.max := a.property
          rw [hI'.1] at h2
          omega
        obtain ⟨st2, hst2, hst2v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec st y hstl)
        rw [hst2, bind_ok, bind_ok]
        rw [hj1, bind_ok, spec_ok]
        dsimp only
        simp only [alloc.vec.Vec.set_val_eq, hst2v]
        refine ⟨⟨by omega, hI2, hmono.trans (mono_set_true _ _), fun z hz => ?_, by
          simp only [List.length_append, List.length_singleton]; omega⟩, by omega⟩
        rw [hj1', take_succ_of hy] at hz
        rcases List.mem_append.mp hz with hz | hz
        · exact mono_set_true _ _ _ (htk z hz)
        · simp only [List.mem_singleton] at hz; rw [hz]; exact set_true_self hal
    · simp only [hlt, ↓reduceIte, spec_ok]
      have := vec_len_ge l j hj hlt
      rw [this, List.take_length] at htk
      exact ⟨dfs_visited hI' (fun l' hl' y hy => by rw [hl] at hl'; cases hl'; exact htk y hy),
        hmono, hM'⟩
  · exact ⟨by simp, hI, Mono.refl _, by simp, hM⟩

/-- The search from the start: its marks end closed under the edges, keeping the first. -/
theorem ahead_outer_spec (outs : alloc.vec.Vec (alloc.vec.Vec Usize)) {n : Nat}
    (hadj : AdjOK outs.val n) (ahead : alloc.vec.Vec Bool) (stack : alloc.vec.Vec Usize)
    (hI : DfsInv outs.val n ahead.val stack.val none) :
    eval.query.graph.GraphBuilder.finish_loop2 outs ahead stack ⦃ r =>
      r.1.val.length = n ∧ Mono ahead.val r.1.val ∧ r.2.val = [] ∧
      ∀ (z : Nat), r.1.val[z]? = some true → Closed outs.val r.1.val z ⦄ := by
  unfold eval.query.graph.GraphBuilder.finish_loop2
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Bool × alloc.vec.Vec Usize =>
      2 * q.1.val.count false + q.2.val.length)
    (inv := fun q => DfsInv outs.val n q.1.val q.2.val none ∧ Mono ahead.val q.1.val)
  · rintro ⟨a, st⟩ ⟨hI', hmono⟩
    dsimp only at hI' hmono ⊢
    unfold eval.query.graph.GraphBuilder.finish_loop2.body
    unfold alloc.vec.Vec.is_empty
    rw [bind_ok]
    by_cases hemp : st.length = 0
    · simp only [hemp, decide_true, ↓reduceIte, spec_ok]
      have hnil : st.val = [] := List.eq_nil_of_length_eq_zero hemp
      refine ⟨hI'.1, hmono, hnil, fun z hz => ?_⟩
      rcases hI'.2.2.1 z hz with ⟨y, hy, -⟩ | h2 | h3
      · rw [hnil] at hy; simp at hy
      · simp at h2
      · exact h3
    · simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hn : 0 < st.val.length := by
        have : st.length = st.val.length := rfl
        omega
      obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len st) (y := 1#usize)
        (by simp; omega)
      rw [hi, bind_ok]
      have hiv' : i.val = st.val.length - 1 := by simpa using hiv
      obtain ⟨x, hx, hsplit⟩ := stack_split hn
      rw [← hiv'] at hx
      rw [vec_index_ok hx, bind_ok]
      obtain ⟨st1, hst1, hst1v⟩ := spec_imp_exists
        (alloc.vec.Vec.resize_spec core.clone.CloneUsize st i 0#usize (by rfl))
      rw [hst1, bind_ok]
      have hst1v' : st1.val = st.val.take (st.val.length - 1) := by
        rw [hst1v, hiv']
        simp [List.resize, Nat.sub_eq_zero_of_le (show st.val.length - 1 ≤ st.val.length by omega)]
      rw [hsplit, ← hst1v'] at hI'
      obtain ⟨hI1, hxm, hxn⟩ := dfs_pop hI'
      obtain ⟨l, hl⟩ : ∃ l, outs.val[x.val]? = some l :=
        ⟨_, List.getElem?_eq_getElem (by rw [hadj.1]; exact hxn)⟩
      obtain ⟨r, hr, hrI, hrm, hrM⟩ := spec_imp_exists (ahead_inner_spec outs hadj hl a st1 hI1
        (M := 2 * a.val.count false + st.val.length) (by
          have : st.val.length = st1.val.length + 1 := by
            rw [hst1v']; simp; omega
          omega))
      show (do
        let r ← eval.query.graph.GraphBuilder.finish_loop2_loop0 outs a st1 x 0#usize
        ok (cont (r.1, r.2))) ⦃ _ ⦄
      rw [hr, bind_ok, spec_ok]
      exact ⟨⟨hrI, hmono.trans hrm⟩, by dsimp only; omega⟩
  · exact ⟨hI, Mono.refl _⟩

/-! ## The lists of the nodes after and before each node -/

/-- `finish`, loop 0: an empty list per node. -/
theorem lists_new_spec (n : Usize) :
    eval.query.graph.GraphBuilder.finish_loop0 n (alloc.vec.Vec.new (alloc.vec.Vec Usize))
      (alloc.vec.Vec.new (alloc.vec.Vec Usize)) 0#usize ⦃ r =>
      r.1.val = List.replicate n.val (alloc.vec.Vec.new Usize) ∧
      r.2.val = List.replicate n.val (alloc.vec.Vec.new Usize) ⦄ := by
  unfold eval.query.graph.GraphBuilder.finish_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec (alloc.vec.Vec Usize) ×
      Usize => n.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ n.val ∧
      q.1.val = List.replicate q.2.2.val (alloc.vec.Vec.new Usize) ∧
      q.2.1.val = List.replicate q.2.2.val (alloc.vec.Vec.new Usize))
  · rintro ⟨o, i', i⟩ ⟨hi, ho, hi'⟩
    dsimp only at hi ho hi' ⊢
    unfold eval.query.graph.GraphBuilder.finish_loop0.body
    by_cases hlt : i < n
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < n.val := by scalar_tac
      obtain ⟨o1, ho1, ho1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec o
        (alloc.vec.Vec.new Usize) (by rw [ho]; simp; scalar_tac))
      rw [ho1, bind_ok]
      obtain ⟨i1, hi1, hi1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec i'
        (alloc.vec.Vec.new Usize) (by rw [hi']; simp; scalar_tac))
      rw [hi1, bind_ok]
      obtain ⟨j, hj, hjv⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      rw [hj, bind_ok, spec_ok]
      dsimp only
      have hj' : j.val = i.val + 1 := by simpa using hjv
      refine ⟨⟨by omega, by rw [ho1v, ho, hj', List.replicate_succ'], by
        rw [hi1v, hi', hj', List.replicate_succ']⟩, by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = n.val := by scalar_tac
      rw [this] at ho hi'
      exact ⟨ho, hi'⟩
  · exact ⟨by simp, by simp, by simp⟩

/-- The list of a node holds exactly the nodes after (`out`) or before it along the first `e`
edges, and no more of them than `e`. -/
def AdjOf (es : List (Usize × Usize × Usize)) (out : Bool) (adj : List (alloc.vec.Vec Usize))
    (n e : Nat) : Prop :=
  adj.length = n ∧ ∀ (x : Nat) l, adj[x]? = some l → l.val.length ≤ e ∧ ∀ y : Usize, y ∈ l.val ↔
    ∃ ed ∈ es.take e, (if out then ed.1.val = x ∧ ed.2.2 = y else ed.2.2.val = x ∧ ed.1 = y)

theorem adjOf_push {es : List (Usize × Usize × Usize)} {out : Bool}
    {adj : List (alloc.vec.Vec Usize)} {n e : Nat} (h : AdjOf es out adj n e)
    {ed : Usize × Usize × Usize} (hed : es[e]? = some ed) {x y : Usize}
    (hxy : if out then x = ed.1 ∧ y = ed.2.2 else x = ed.2.2 ∧ y = ed.1)
    {l l' : alloc.vec.Vec Usize} (hl : adj[x.val]? = some l) (hl' : l'.val = l.val ++ [y]) :
    AdjOf es out (adj.set x.val l') n (e + 1) := by
  obtain ⟨hlen, hadj⟩ := h
  refine ⟨by simp [hlen], fun z m hm => ?_⟩
  rw [take_succ_of hed]
  by_cases hz : z = x.val
  · subst hz
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hl).1] at hm
    cases hm
    obtain ⟨hll, hmem⟩ := hadj x.val l hl
    refine ⟨by rw [hl']; simp; omega, fun w => ?_⟩
    rw [hl', List.mem_append, hmem w]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨d, hd, h1⟩ | rfl)
      · exact ⟨d, Or.inl hd, h1⟩
      · refine ⟨ed, Or.inr rfl, ?_⟩
        cases out <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxy ⊢ <;>
          exact ⟨by rw [hxy.1], hxy.2.symm⟩
    · rintro ⟨d, hd | rfl, h1⟩
      · exact Or.inl ⟨d, hd, h1⟩
      · right
        cases out <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxy h1 ⊢ <;>
          rw [← h1.2, hxy.2]
  · rw [List.getElem?_set_ne (fun h' => hz h'.symm)] at hm
    obtain ⟨hll, hmem⟩ := hadj z m hm
    refine ⟨by omega, fun w => ?_⟩
    rw [hmem w]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨d, hd, h1⟩; exact ⟨d, Or.inl hd, h1⟩
    · rintro ⟨d, hd | rfl, h1⟩
      · exact ⟨d, hd, h1⟩
      · exfalso
        cases out <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxy h1 <;>
          exact hz (by rw [← h1.1, hxy.1])

/-- `finish`, loop 1: the nodes after and before each node. -/
theorem lists_fill_spec (es : alloc.vec.Vec (Usize × Usize × Usize)) (n : Nat)
    (hes : ∀ e ∈ es.val, e.1.val < n ∧ e.2.2.val < n)
    (outs ins : alloc.vec.Vec (alloc.vec.Vec Usize))
    (ho : outs.val = List.replicate n (alloc.vec.Vec.new Usize))
    (hi : ins.val = List.replicate n (alloc.vec.Vec.new Usize)) :
    eval.query.graph.GraphBuilder.finish_loop1 es outs ins 0#usize ⦃ r =>
      AdjOf es.val true r.1.val n es.val.length ∧ AdjOf es.val false r.2.val n es.val.length ⦄ := by
  unfold eval.query.graph.GraphBuilder.finish_loop1
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec (alloc.vec.Vec Usize) ×
      Usize => es.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ es.val.length ∧ AdjOf es.val true q.1.val n q.2.2.val ∧
      AdjOf es.val false q.2.1.val n q.2.2.val)
  · rintro ⟨o, i', e⟩ ⟨he, ho', hi'⟩
    dsimp only at he ho' hi' ⊢
    unfold eval.query.graph.GraphBuilder.finish_loop1.body
    by_cases hlt : e < alloc.vec.Vec.len es
    · simp only [hlt, ↓reduceIte]
      have hlt' := vec_len_lt es e hlt
      obtain ⟨ed, hed⟩ : ∃ ed, es.val[e.val]? = some ed := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hed, bind_ok]
      obtain ⟨fr, p, t⟩ := ed
      show (do
        let r1 ← alloc.vec.Vec.index_mut
          (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Usize)) o fr
        let v2 ← alloc.vec.Vec.push r1.1 t
        let r3 ← alloc.vec.Vec.index_mut
          (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Usize)) i' t
        let v4 ← alloc.vec.Vec.push r3.1 fr
        let e1 ← e + 1#usize
        ok (cont (r1.2 v2, r3.2 v4, e1))) ⦃ _ ⦄
      have hft := hes _ (List.mem_of_getElem? hed)
      simp only at hft
      obtain ⟨l, hl⟩ : ∃ l, o.val[fr.val]? = some l :=
        ⟨_, List.getElem?_eq_getElem (by rw [ho'.1]; exact hft.1)⟩
      rw [vec_index_mut_ok hl, bind_ok]
      dsimp only
      have hll := (ho'.2 _ _ hl).1
      obtain ⟨l2, hl2, hl2v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec l t
        (by have := es.property; omega))
      rw [hl2, bind_ok]
      obtain ⟨m, hm⟩ : ∃ m, i'.val[t.val]? = some m :=
        ⟨_, List.getElem?_eq_getElem (by rw [hi'.1]; exact hft.2)⟩
      rw [vec_index_mut_ok hm, bind_ok]
      dsimp only
      have hml := (hi'.2 _ _ hm).1
      obtain ⟨m2, hm2, hm2v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec m fr
        (by have := es.property; omega))
      rw [hm2, bind_ok]
      obtain ⟨e1, he1, he1v⟩ := usize_add_ok (x := e) (y := 1#usize) (by simp; scalar_tac)
      rw [he1, bind_ok, spec_ok]
      dsimp only
      have he1' : e1.val = e.val + 1 := by simpa using he1v
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · simp only [alloc.vec.Vec.set_val_eq]
        rw [he1']
        exact adjOf_push ho' hed (by simp) hl hl2v
      · simp only [alloc.vec.Vec.set_val_eq]
        rw [he1']
        exact adjOf_push hi' hed (by simp) hm hm2v
    · simp only [hlt, ↓reduceIte, spec_ok]
      have := vec_len_ge es e he hlt
      rw [this] at ho' hi'
      exact ⟨ho', hi'⟩
  · refine ⟨by simp, ⟨by simp [ho], fun x l hl => ?_⟩, ⟨by simp [hi], fun x l hl => ?_⟩⟩
    · rw [ho, List.getElem?_replicate] at hl
      split at hl
      · rw [← Option.some.inj hl]; simp
      · cases hl
    · rw [hi, List.getElem?_replicate] at hl
      split at hl
      · rw [← Option.some.inj hl]; simp
      · cases hl

theorem adjOf_ok {es : List (Usize × Usize × Usize)} {out : Bool}
    {adj : List (alloc.vec.Vec Usize)} {n e : Nat} (h : AdjOf es out adj n e)
    (hes : ∀ d ∈ es, d.1.val < n ∧ d.2.2.val < n) : AdjOK adj n := by
  refine ⟨h.1, fun x l hl y hy => ?_⟩
  obtain ⟨d, hd, h1⟩ := ((h.2 x l hl).2 y).mp hy
  have := hes d (List.mem_of_mem_take hd)
  cases out <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;> rw [← h1.2] <;> omega

/-! ## The search towards the ends -/

/-- `finish`, loop 3: every end is marked and on the stack. -/
theorem ends_mark_spec (is : eval.query.table.IdSet) {n : Nat} {adj : List (alloc.vec.Vec Usize)}
    (hends : ∀ x ∈ is.items.val, x.val < n) (behind : alloc.vec.Vec Bool)
    (hb : behind.val = List.replicate n false) (stack : alloc.vec.Vec Usize) (hs : stack.val = []) :
    eval.query.graph.GraphBuilder.finish_loop3 is stack behind 0#usize ⦃ r =>
      r.1 = is.items ∧ DfsInv adj n r.2.2.val r.2.1.val none ∧
      ∀ x ∈ is.items.val, r.2.2.val[x.val]? = some true ⦄ := by
  unfold eval.query.graph.GraphBuilder.finish_loop3
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × alloc.vec.Vec Bool × Usize =>
      is.items.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ is.items.val.length ∧ DfsInv adj n q.2.1.val q.1.val none ∧
      (∀ (z : Nat), q.2.1.val[z]? = some true → ∃ y ∈ q.1.val, y.val = z) ∧
      ∀ x ∈ is.items.val.take q.2.2.val, q.2.1.val[x.val]? = some true)
  · rintro ⟨st, bh, j⟩ ⟨hj, hI, hon, htk⟩
    dsimp only at hj hI hon htk ⊢
    unfold eval.query.graph.GraphBuilder.finish_loop3.body
    by_cases hlt : j < alloc.vec.Vec.len is.items
    · simp only [hlt, ↓reduceIte]
      have hlt' := vec_len_lt is.items j hlt
      obtain ⟨x, hx⟩ : ∃ x, is.items.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hx, bind_ok]
      have hxn := hends x (List.mem_of_getElem? hx)
      have hbl : x.val < bh.val.length := by rw [hI.1]; exact hxn
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      rcases mark_cases hbl with hxt | hxf
      · rw [vec_index_ok hxt, bind_ok]
        simp only [↓reduceIte, bind_ok]
        show (do
          let j1 ← j + 1#usize
          ok (cont (st, bh, j1))) ⦃ _ ⦄
        rw [hj1, bind_ok, spec_ok]
        dsimp only
        refine ⟨⟨by omega, hI, hon, fun z hz => ?_⟩, by omega⟩
        rw [hj1', take_succ_of hx] at hz
        rcases List.mem_append.mp hz with hz | hz
        · exact htk z hz
        · simp only [List.mem_singleton] at hz; rw [hz]; exact hxt
      · rw [vec_index_ok hxf, bind_ok]
        show (do
          let p ← (do
            let r ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) bh x
            let stack2 ← alloc.vec.Vec.push st x
            ok (stack2, r.2 true))
          let j1 ← j + 1#usize
          ok (cont (p.1, p.2, j1))) ⦃ _ ⦄
        rw [vec_index_mut_ok hxf, bind_ok]
        obtain ⟨hl, hst, hcl, hc⟩ := hI
        have hcnt := count_set_true bh.val x.val hxf
        have hstl : st.val.length < Usize.max := by
          have h2 : bh.val.length ≤ Usize.max := bh.property
          rw [hl] at h2
          omega
        obtain ⟨st2, hst2, hst2v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec st x hstl)
        rw [hst2, bind_ok, bind_ok]
        rw [hj1, bind_ok, spec_ok]
        dsimp only
        simp only [alloc.vec.Vec.set_val_eq, hst2v]
        refine ⟨⟨by omega, ⟨by simp [hl], fun y hy => ?_, fun z hz => ?_, by simp; omega⟩,
          fun z hz => ?_, fun z hz => ?_⟩, by omega⟩
        · rcases List.mem_append.mp hy with hy | hy
          · exact ⟨mono_set_true _ _ _ (hst y hy).1, (hst y hy).2⟩
          · simp only [List.mem_singleton] at hy; subst hy; exact ⟨set_true_self hbl, hxn⟩
        · by_cases hzx : z = x.val
          · exact Or.inl ⟨x, by simp, hzx.symm⟩
          · rw [List.getElem?_set_ne (fun h' => hzx h'.symm)] at hz
            obtain ⟨y, hy, hyz⟩ := hon z hz
            exact Or.inl ⟨y, List.mem_append_left _ hy, hyz⟩
        · by_cases hzx : z = x.val
          · exact ⟨x, by simp, hzx.symm⟩
          · rw [List.getElem?_set_ne (fun h' => hzx h'.symm)] at hz
            obtain ⟨y, hy, hyz⟩ := hon z hz
            exact ⟨y, List.mem_append_left _ hy, hyz⟩
        · rw [hj1', take_succ_of hx] at hz
          rcases List.mem_append.mp hz with hz | hz
          · exact mono_set_true _ _ _ (htk z hz)
          · simp only [List.mem_singleton] at hz; rw [hz]; exact set_true_self hbl
    · simp only [hlt, ↓reduceIte, spec_ok]
      have := vec_len_ge is.items j hj hlt
      rw [this, List.take_length] at htk
      exact ⟨trivial, hI, htk⟩
  · refine ⟨by simp, ⟨by simp [hb], by simp [hs], fun z hz => ?_, by simp [hs, hb]⟩,
      fun z hz => ?_, by simp⟩
    · rw [hb, List.getElem?_replicate] at hz; split at hz <;> simp at hz
    · rw [hb, List.getElem?_replicate] at hz; split at hz <;> simp at hz

/-- The visit of a node in the search towards the ends: every node before it is marked. -/
theorem behind_inner_spec (ins : alloc.vec.Vec (alloc.vec.Vec Usize)) {n : Nat}
    (hadj : AdjOK ins.val n) {x : Usize} {l : alloc.vec.Vec Usize}
    (hl : ins.val[x.val]? = some l) (behind : alloc.vec.Vec Bool) (stack : alloc.vec.Vec Usize)
    {M : Nat} (hI : DfsInv ins.val n behind.val stack.val (some x.val))
    (hM : 2 * behind.val.count false + stack.val.length + 1 ≤ M) :
    eval.query.graph.GraphBuilder.finish_loop4_loop0 ins stack behind x 0#usize ⦃ r =>
      DfsInv ins.val n r.2.val r.1.val none ∧ Mono behind.val r.2.val ∧
      2 * r.2.val.count false + r.1.val.length + 1 ≤ M ⦄ := by
  unfold eval.query.graph.GraphBuilder.finish_loop4_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × alloc.vec.Vec Bool × Usize =>
      l.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ l.val.length ∧ DfsInv ins.val n q.2.1.val q.1.val (some x.val) ∧
      Mono behind.val q.2.1.val ∧ (∀ y ∈ l.val.take q.2.2.val, q.2.1.val[y.val]? = some true) ∧
      2 * q.2.1.val.count false + q.1.val.length + 1 ≤ M)
  · rintro ⟨st, a, j⟩ ⟨hj, hI', hmono, htk, hM'⟩
    dsimp only at hj hI' hmono htk hM' ⊢
    unfold eval.query.graph.GraphBuilder.finish_loop4_loop0.body
    rw [vec_index_ok hl, bind_ok]
    by_cases hlt : j < alloc.vec.Vec.len l
    · simp only [hlt, ↓reduceIte]
      have hlt' := vec_len_lt l j hlt
      obtain ⟨y, hy⟩ : ∃ y, l.val[j.val]? = some y := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hy, bind_ok]
      have hyn : y.val < n := hadj.2 x.val l hl y (List.mem_of_getElem? hy)
      have hal : y.val < a.val.length := by rw [hI'.1]; exact hyn
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      rcases mark_cases hal with hyt | hyf
      · rw [vec_index_ok hyt, bind_ok]
        simp only [↓reduceIte, bind_ok]
        show (do
          let j1 ← j + 1#usize
          ok (cont (st, a, j1))) ⦃ _ ⦄
        rw [hj1, bind_ok, spec_ok]
        dsimp only
        refine ⟨⟨by omega, hI', hmono, fun z hz => ?_, hM'⟩, by omega⟩
        rw [hj1', take_succ_of hy] at hz
        rcases List.mem_append.mp hz with hz | hz
        · exact htk z hz
        · simp only [List.mem_singleton] at hz; rw [hz]; exact hyt
      · rw [vec_index_ok hyf, bind_ok]
        show (do
          let p ← (do
            let r ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) a y
            let stack2 ← alloc.vec.Vec.push st y
            ok (stack2, r.2 true))
          let j1 ← j + 1#usize
          ok (cont (p.1, p.2, j1))) ⦃ _ ⦄
        rw [vec_index_mut_ok hyf, bind_ok]
        obtain ⟨hI2, hcnt⟩ := dfs_visit_step hI' hyn hyf
        have hstl : st.val.length < Usize.max := by
          have h1 := hI'.2.2.2
          have h2 : a.val.length ≤ Usize.max := a.property
          rw [hI'.1] at h2
          omega
        obtain ⟨st2, hst2, hst2v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec st y hstl)
        rw [hst2, bind_ok, bind_ok]
        rw [hj1, bind_ok, spec_ok]
        dsimp only
        simp only [alloc.vec.Vec.set_val_eq, hst2v]
        refine ⟨⟨by omega, hI2, hmono.trans (mono_set_true _ _), fun z hz => ?_, by
          simp only [List.length_append, List.length_singleton]; omega⟩, by omega⟩
        rw [hj1', take_succ_of hy] at hz
        rcases List.mem_append.mp hz with hz | hz
        · exact mono_set_true _ _ _ (htk z hz)
        · simp only [List.mem_singleton] at hz; rw [hz]; exact set_true_self hal
    · simp only [hlt, ↓reduceIte, spec_ok]
      have := vec_len_ge l j hj hlt
      rw [this, List.take_length] at htk
      exact ⟨dfs_visited hI' (fun l' hl' y hy => by rw [hl] at hl'; cases hl'; exact htk y hy),
        hmono, hM'⟩
  · exact ⟨by simp, hI, Mono.refl _, by simp, hM⟩

/-- The search towards the ends: its marks end closed under the edges backwards, keeping the
first. -/
theorem behind_outer_spec (ins : alloc.vec.Vec (alloc.vec.Vec Usize)) {n : Nat}
    (hadj : AdjOK ins.val n) (stack : alloc.vec.Vec Usize) (behind : alloc.vec.Vec Bool)
    (hI : DfsInv ins.val n behind.val stack.val none) :
    eval.query.graph.GraphBuilder.finish_loop4 ins stack behind ⦃ r =>
      r.val.length = n ∧ Mono behind.val r.val ∧
      ∀ (z : Nat), r.val[z]? = some true → Closed ins.val r.val z ⦄ := by
  unfold eval.query.graph.GraphBuilder.finish_loop4
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × alloc.vec.Vec Bool =>
      2 * q.2.val.count false + q.1.val.length)
    (inv := fun q => DfsInv ins.val n q.2.val q.1.val none ∧ Mono behind.val q.2.val)
  · rintro ⟨st, a⟩ ⟨hI', hmono⟩
    dsimp only at hI' hmono ⊢
    unfold eval.query.graph.GraphBuilder.finish_loop4.body
    unfold alloc.vec.Vec.is_empty
    rw [bind_ok]
    by_cases hemp : st.length = 0
    · simp only [hemp, decide_true, ↓reduceIte, spec_ok]
      have hnil : st.val = [] := List.eq_nil_of_length_eq_zero hemp
      refine ⟨hI'.1, hmono, fun z hz => ?_⟩
      rcases hI'.2.2.1 z hz with ⟨y, hy, -⟩ | h2 | h3
      · rw [hnil] at hy; simp at hy
      · simp at h2
      · exact h3
    · simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hn : 0 < st.val.length := by
        have : st.length = st.val.length := rfl
        omega
      obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len st) (y := 1#usize)
        (by simp; omega)
      rw [hi, bind_ok]
      have hiv' : i.val = st.val.length - 1 := by simpa using hiv
      obtain ⟨x, hx, hsplit⟩ := stack_split hn
      rw [← hiv'] at hx
      rw [vec_index_ok hx, bind_ok]
      obtain ⟨st1, hst1, hst1v⟩ := spec_imp_exists
        (alloc.vec.Vec.resize_spec core.clone.CloneUsize st i 0#usize (by rfl))
      rw [hst1, bind_ok]
      have hst1v' : st1.val = st.val.take (st.val.length - 1) := by
        rw [hst1v, hiv']
        simp [List.resize, Nat.sub_eq_zero_of_le (show st.val.length - 1 ≤ st.val.length by omega)]
      rw [hsplit, ← hst1v'] at hI'
      obtain ⟨hI1, hxm, hxn⟩ := dfs_pop hI'
      obtain ⟨l, hl⟩ : ∃ l, ins.val[x.val]? = some l :=
        ⟨_, List.getElem?_eq_getElem (by rw [hadj.1]; exact hxn)⟩
      obtain ⟨r, hr, hrI, hrm, hrM⟩ := spec_imp_exists (behind_inner_spec ins hadj hl a st1 hI1
        (M := 2 * a.val.count false + st.val.length) (by
          have : st.val.length = st1.val.length + 1 := by
            rw [hst1v']; simp; omega
          omega))
      show (do
        let r ← eval.query.graph.GraphBuilder.finish_loop4_loop0 ins st1 a x 0#usize
        ok (cont (r.1, r.2))) ⦃ _ ⦄
      rw [hr, bind_ok, spec_ok]
      exact ⟨⟨hrI, hmono.trans hrm⟩, by dsimp only; omega⟩
  · exact ⟨hI, Mono.refl _⟩

/-! ## Numbering the nodes kept -/

/-- A node is kept: the start, or a node marked both ways. -/
def Kept (ahead behind : List Bool) (z : Nat) : Prop :=
  z = 0 ∨ (ahead[z]? = some true ∧ behind[z]? = some true)

/-- `finish`, loop 7: no number yet. -/
theorem numbers_new_spec (n : Usize) :
    eval.query.graph.GraphBuilder.finish_loop5 n (alloc.vec.Vec.new (Option Usize)) ⦃ r =>
      r.val = List.replicate n.val none ⦄ := by
  unfold eval.query.graph.GraphBuilder.finish_loop5
  apply loop.spec_decr_nat (measure := fun q : alloc.vec.Vec (Option Usize) => n.val - q.val.length)
    (inv := fun q => q.val.length ≤ n.val ∧ q.val = List.replicate q.val.length none)
  · rintro nb ⟨hl, hr⟩
    revert hr
    unfold eval.query.graph.GraphBuilder.finish_loop5.body
    by_cases hlt : alloc.vec.Vec.len nb < n
    · simp only [hlt, ↓reduceIte]
      have hlt' : nb.val.length < n.val := by
        have := alloc.vec.Vec.len_val nb; simp [alloc.vec.Vec.length] at this; scalar_tac
      obtain ⟨nb1, hnb1, hnb1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec nb none
        (by scalar_tac))
      rw [hnb1, bind_ok, spec_ok]
      intro hr
      refine ⟨⟨by rw [hnb1v]; simp; omega, by rw [hnb1v, hr]; simp [List.replicate_succ']⟩, ?_⟩
      rw [hnb1v]; simp; omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : nb.val.length = n.val := by
        have := alloc.vec.Vec.len_val nb; simp [alloc.vec.Vec.length] at this; scalar_tac
      intro hr
      rw [hr, this]
  · exact ⟨by simp, by simp⟩

/-- What the numbering keeps, after the nodes below `x`: each kept node below `x` has a number, a
node with a number is kept and below `x`, the numbers are below `kept` and one to one, and the
start has the number 0. -/
def NumInv (ahead behind : List Bool) (n : Nat) (num : List (Option Usize)) (kept x : Nat) : Prop :=
  num.length = n ∧ kept ≤ x ∧
    (∀ z, z < x → Kept ahead behind z → ∃ m, num[z]? = some (some m)) ∧
    (∀ (z : Nat) m, num[z]? = some (some m) → z < x ∧ m.val < kept ∧ Kept ahead behind z) ∧
    (∀ (z z' : Nat) m m', num[z]? = some (some m) → num[z']? = some (some m') → m.val = m'.val →
      z = z') ∧
    (0 < x → num[0]? = some (some 0#usize))

theorem numInv_skip {ahead behind : List Bool} {n : Nat} {num : List (Option Usize)} {kept x : Nat}
    (h : NumInv ahead behind n num kept x) (hk : ¬ Kept ahead behind x) :
    NumInv ahead behind n num kept (x + 1) := by
  obtain ⟨hl, hkx, hall, hsome, hinj, h0⟩ := h
  refine ⟨hl, by omega, fun z hz hkz => ?_, fun z m hm => ?_, hinj, fun _ => ?_⟩
  · by_cases hzx : z = x
    · subst hzx; exact absurd hkz hk
    · exact hall z (by omega) hkz
  · obtain ⟨h1, h2, h3⟩ := hsome z m hm; exact ⟨by omega, h2, h3⟩
  · exact h0 (by have : x ≠ 0 := fun h' => hk (Or.inl h'); omega)

theorem numInv_keep {ahead behind : List Bool} {n : Nat} {num : List (Option Usize)} {kept x : Nat}
    (h : NumInv ahead behind n num kept x) (hx : x < n) (hk : Kept ahead behind x) {u : Usize}
    (hu : u.val = kept) : NumInv ahead behind n (num.set x (some u)) (kept + 1) (x + 1) := by
  obtain ⟨hl, hkx, hall, hsome, hinj, h0⟩ := h
  have hxl : x < num.length := by omega
  have hnx : num[x]? = some none := by
    rw [List.getElem?_eq_getElem hxl]
    cases hc : num[x] with
    | none => rfl
    | some m =>
      have := (hsome x m (by rw [List.getElem?_eq_getElem hxl, hc])).1
      omega
  have hget : ∀ (z : Nat), (num.set x (some u))[z]? = if z = x then some (some u) else num[z]? := by
    intro z
    by_cases hz : z = x
    · subst hz; rw [List.getElem?_set_self hxl]; simp
    · rw [List.getElem?_set_ne (fun h' => hz h'.symm)]; simp [hz]
  refine ⟨by simp [hl], by omega, fun z hz hkz => ?_, fun z m hm => ?_, fun z z' m m' hm hm' he => ?_,
    fun _ => ?_⟩
  · rw [hget]
    by_cases hzx : z = x
    · simp [hzx]
    · simp only [hzx, ↓reduceIte]; exact hall z (by omega) hkz
  · rw [hget] at hm
    by_cases hzx : z = x
    · simp only [hzx, ↓reduceIte, Option.some.injEq] at hm
      subst hm hzx
      exact ⟨by omega, by omega, hk⟩
    · simp only [hzx, ↓reduceIte] at hm
      obtain ⟨h1, h2, h3⟩ := hsome z m hm
      exact ⟨by omega, by omega, h3⟩
  · rw [hget] at hm hm'
    by_cases hzx : z = x <;> by_cases hzx' : z' = x
    · rw [hzx, hzx']
    · simp only [hzx, hzx', ↓reduceIte, Option.some.injEq] at hm hm'
      subst hm
      have := (hsome z' m' hm').2.1
      omega
    · simp only [hzx, hzx', ↓reduceIte, Option.some.injEq] at hm hm'
      subst hm'
      have := (hsome z m hm).2.1
      omega
    · simp only [hzx, hzx', ↓reduceIte] at hm hm'
      exact hinj z z' m m' hm hm' he
  · rw [hget]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [↓reduceIte, Option.some.injEq]
      exact usize_ext (by rw [hu]; simp; omega)
    · simp only [show (0 : Nat) ≠ x from fun h' => hx0 h'.symm, ↓reduceIte]
      exact h0 (by omega)

/-- `finish`, loop 8: the start and the nodes marked both ways are numbered in order. -/
theorem numbers_spec (n : Usize) (ahead behind : alloc.vec.Vec Bool)
    (ha : ahead.val.length = n.val) (hb : behind.val.length = n.val)
    (number : alloc.vec.Vec (Option Usize)) (hnum : number.val = List.replicate n.val none) :
    eval.query.graph.GraphBuilder.finish_loop6 n ahead behind number 0#usize 0#usize ⦃ r =>
      NumInv ahead.val behind.val n.val r.1.val r.2.val n.val ⦄ := by
  unfold eval.query.graph.GraphBuilder.finish_loop6
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec (Option Usize) × Usize × Usize => n.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ n.val ∧ NumInv ahead.val behind.val n.val q.1.val q.2.1.val q.2.2.val)
  · rintro ⟨nb, kept, x⟩ ⟨hx, hI⟩
    dsimp only at hx hI ⊢
    unfold eval.query.graph.GraphBuilder.finish_loop6.body
    by_cases hlt : x < n
    · simp only [hlt, ↓reduceIte]
      show (do
        let q ← (if x = 0#usize then do
            let r ← alloc.vec.Vec.index_mut
              (core.slice.index.SliceIndexUsizeSlice (Option Usize)) nb x
            let kept2 ← kept + 1#usize
            ok (r.2 (some kept), kept2)
          else do
            let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) ahead x
            if b then do
              let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) behind x
              if b1 then do
                let r ← alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexUsizeSlice (Option Usize)) nb x
                let kept2 ← kept + 1#usize
                ok (r.2 (some kept), kept2)
              else ok (nb, kept)
            else ok (nb, kept))
        let x1 ← x + 1#usize
        ok (cont (q.1, q.2, x1))) ⦃ _ ⦄
      have hlt' : x.val < n.val := by scalar_tac
      have hxl : x.val < nb.val.length := by rw [hI.1]; exact hlt'
      obtain ⟨x1, hx1, hx1v⟩ := usize_add_ok (x := x) (y := 1#usize) (by simp; scalar_tac)
      have hx1' : x1.val = x.val + 1 := by simpa using hx1v
      have hkeep : ∀ (u : Usize), u.val = kept.val → Kept ahead.val behind.val x.val →
          ∃ k1 : Usize, kept + 1#usize = ok k1 ∧ k1.val = kept.val + 1 := by
        intro u _ _
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := kept) (y := 1#usize)
          (by have := hI.2.1; simp; scalar_tac)
        exact ⟨k1, hk1, by simpa using hk1v⟩
      obtain ⟨o, ho⟩ : ∃ o, nb.val[x.val]? = some o := ⟨_, List.getElem?_eq_getElem hxl⟩
      by_cases hx0 : x = 0#usize
      · simp only [hx0, ↓reduceIte]
        have hx0' : x.val = 0 := by rw [hx0]; rfl
        rw [← hx0, vec_index_mut_ok ho, bind_ok]
        obtain ⟨k1, hk1, hk1v⟩ := hkeep kept rfl (Or.inl hx0')
        rw [hk1, bind_ok]
        simp only [bind_ok]
        rw [hx1, bind_ok, spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        simp only [alloc.vec.Vec.set_val_eq]
        rw [hk1v, hx1']
        exact numInv_keep hI hlt' (Or.inl hx0') rfl
      · simp only [hx0, ↓reduceIte]
        have hx0' : x.val ≠ 0 := fun h' => hx0 (usize_ext (by simpa using h'))
        obtain ⟨a, hav⟩ : ∃ a, ahead.val[x.val]? = some a :=
          ⟨_, List.getElem?_eq_getElem (by rw [ha]; exact hlt')⟩
        obtain ⟨c, hcv⟩ : ∃ c, behind.val[x.val]? = some c :=
          ⟨_, List.getElem?_eq_getElem (by rw [hb]; exact hlt')⟩
        rw [vec_index_ok hav, bind_ok]
        cases a
        · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          rw [hx1, bind_ok, spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          rw [hx1']
          exact numInv_skip hI (fun h' => by
            rcases h' with h' | h'
            · exact hx0' h'
            · rw [hav] at h'; simp at h')
        · simp only [↓reduceIte]
          rw [vec_index_ok hcv, bind_ok]
          cases c
          · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
            rw [hx1, bind_ok, spec_ok]
            dsimp only
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            rw [hx1']
            exact numInv_skip hI (fun h' => by
              rcases h' with h' | h'
              · exact hx0' h'
              · rw [hcv] at h'; simp at h')
          · simp only [↓reduceIte]
            rw [vec_index_mut_ok ho, bind_ok]
            obtain ⟨k1, hk1, hk1v⟩ := hkeep kept rfl (Or.inr ⟨hav, hcv⟩)
            rw [hk1, bind_ok]
            simp only [bind_ok]
            rw [hx1, bind_ok, spec_ok]
            dsimp only
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            simp only [alloc.vec.Vec.set_val_eq]
            rw [hk1v, hx1']
            exact numInv_keep hI hlt' (Or.inr ⟨hav, hcv⟩) rfl
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : x.val = n.val := by scalar_tac
      rw [this] at hI
      exact hI
  · refine ⟨by simp, by simp [hnum], by simp, fun z hz _ => absurd hz (Nat.not_lt_zero _),
      fun z m hm => ?_,
      fun z z' m m' hm => ?_, fun h' => by simp at h'⟩
    · rw [hnum, List.getElem?_replicate] at hm; split at hm <;> simp at hm
    · rw [hnum, List.getElem?_replicate] at hm; split at hm <;> simp at hm

/-! ## The edges and the ends kept -/

/-- An edge of the builder is kept: both its nodes are marked both ways. -/
def EdgeKept (ahead behind : List Bool) (e : Usize × Usize × Usize) : Prop :=
  ahead[e.1.val]? = some true ∧ behind[e.1.val]? = some true ∧
    ahead[e.2.2.val]? = some true ∧ behind[e.2.2.val]? = some true

/-- The edge of the graph that an edge of the builder gives, by the numbers of its nodes and its
part. -/
def EdgeOut (pats : List eval.query.graph.SegPat) (num : List (Option Usize))
    (e : Usize × Usize × Usize) (t : Usize × eval.query.graph.SegPat × Usize) : Prop :=
  num[e.1.val]? = some (some t.1) ∧ pats[e.2.1.val]? = some t.2.1 ∧
    num[e.2.2.val]? = some (some t.2.2)

/-- `finish`, loop 9: the edges between kept nodes, by their numbers. -/
theorem edges_kept_spec (pats : alloc.vec.Vec eval.query.graph.SegPat)
    (es : alloc.vec.Vec (Usize × Usize × Usize)) (ahead behind : alloc.vec.Vec Bool)
    (number : alloc.vec.Vec (Option Usize)) {n kept : Nat}
    (ha : ahead.val.length = n) (hb : behind.val.length = n)
    (hes : ∀ e ∈ es.val, e.1.val < n ∧ e.2.1.val < pats.val.length ∧ e.2.2.val < n)
    (hnum : NumInv ahead.val behind.val n number.val kept n) :
    eval.query.graph.GraphBuilder.finish_loop7 pats es ahead behind number
      (alloc.vec.Vec.new (Usize × eval.query.graph.SegPat × Usize)) 0#usize ⦃ r =>
      r.val.length ≤ es.val.length ∧ ∀ t, t ∈ r.val ↔ ∃ e ∈ es.val, EdgeKept ahead.val behind.val e ∧ EdgeOut pats.val number.val e t ⦄ := by
  unfold eval.query.graph.GraphBuilder.finish_loop7
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec (Usize × eval.query.graph.SegPat × Usize) × Usize =>
      es.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ es.val.length ∧ q.1.val.length ≤ q.2.val ∧ ∀ t, t ∈ q.1.val ↔
      ∃ e ∈ es.val.take q.2.val, EdgeKept ahead.val behind.val e ∧ EdgeOut pats.val number.val e t)
  · rintro ⟨out, e⟩ ⟨he, hol, hout⟩
    dsimp only at he hol hout ⊢
    unfold eval.query.graph.GraphBuilder.finish_loop7.body
    by_cases hlt : e < alloc.vec.Vec.len es
    · simp only [hlt, ↓reduceIte]
      have hlt' := vec_len_lt es e hlt
      obtain ⟨ed, hed⟩ : ∃ ed, es.val[e.val]? = some ed := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hed, bind_ok]
      obtain ⟨fr, p, t⟩ := ed
      show (do
        let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) ahead fr
        let edges1 ← if b then do
            let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) behind fr
            if b1 then do
              let b2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) ahead t
              if b2 then do
                let b3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) behind t
                if b3 then do
                  let o ← alloc.vec.Vec.index
                    (core.slice.index.SliceIndexUsizeSlice (Option Usize)) number fr
                  let o1 ← alloc.vec.Vec.index
                    (core.slice.index.SliceIndexUsizeSlice (Option Usize)) number t
                  _
                else ok out
              else ok out
            else ok out
          else ok out
        let e1 ← e + 1#usize
        ok (cont (edges1, e1))) ⦃ _ ⦄
      obtain ⟨hfn, hpn, htn⟩ := hes _ (List.mem_of_getElem? hed)
      simp only at hfn hpn htn
      have hnl := hnum.1
      obtain ⟨e1, he1, he1v⟩ := usize_add_ok (x := e) (y := 1#usize) (by simp; scalar_tac)
      have he1' : e1.val = e.val + 1 := by simpa using he1v
      -- the edge is kept or not
      have hskip : (¬ EdgeKept ahead.val behind.val (fr, p, t)) →
          (∀ t', t' ∈ out.val ↔ ∃ e' ∈ es.val.take e1.val, EdgeKept ahead.val behind.val e' ∧
            EdgeOut pats.val number.val e' t') := by
        intro hnk t'
        rw [hout t', he1', take_succ_of hed]
        constructor
        · rintro ⟨e', he', h1⟩; exact ⟨e', List.mem_append_left _ he', h1⟩
        · rintro ⟨e', he', h1, h2⟩
          rcases List.mem_append.mp he' with he' | he'
          · exact ⟨e', he', h1, h2⟩
          · simp only [List.mem_singleton] at he'; subst he'; exact absurd h1 hnk
      have mark : ∀ (v : alloc.vec.Vec Bool) (z : Nat), z < n → v.val.length = n →
          ∃ c, v.val[z]? = some c := fun v z hz hv => ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨c1, hc1⟩ := mark ahead fr.val hfn ha
      obtain ⟨c2, hc2⟩ := mark behind fr.val hfn hb
      obtain ⟨c3, hc3⟩ := mark ahead t.val htn ha
      obtain ⟨c4, hc4⟩ := mark behind t.val htn hb
      rw [vec_index_ok hc1, bind_ok]
      cases c1
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        rw [he1, bind_ok, spec_ok]
        dsimp only
        exact ⟨⟨by omega, by omega, hskip (fun h' => by simp [EdgeKept, hc1] at h')⟩, by omega⟩
      simp only [↓reduceIte]
      rw [vec_index_ok hc2, bind_ok]
      cases c2
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        rw [he1, bind_ok, spec_ok]
        dsimp only
        exact ⟨⟨by omega, by omega, hskip (fun h' => by simp [EdgeKept, hc2] at h')⟩, by omega⟩
      simp only [↓reduceIte]
      rw [vec_index_ok hc3, bind_ok]
      cases c3
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        rw [he1, bind_ok, spec_ok]
        dsimp only
        exact ⟨⟨by omega, by omega, hskip (fun h' => by simp [EdgeKept, hc3] at h')⟩, by omega⟩
      simp only [↓reduceIte]
      rw [vec_index_ok hc4, bind_ok]
      cases c4
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        rw [he1, bind_ok, spec_ok]
        dsimp only
        exact ⟨⟨by omega, by omega, hskip (fun h' => by simp [EdgeKept, hc4] at h')⟩, by omega⟩
      simp only [↓reduceIte]
      have hk : EdgeKept ahead.val behind.val (fr, p, t) := ⟨hc1, hc2, hc3, hc4⟩
      obtain ⟨a, hna⟩ := hnum.2.2.1 fr.val hfn (Or.inr ⟨hc1, hc2⟩)
      obtain ⟨b', hnb⟩ := hnum.2.2.1 t.val htn (Or.inr ⟨hc3, hc4⟩)
      rw [vec_index_ok hna, bind_ok, vec_index_ok hnb, bind_ok]
      simp only
      obtain ⟨sp, hsp⟩ : ∃ sp, pats.val[p.val]? = some sp := ⟨_, List.getElem?_eq_getElem hpn⟩
      rw [vec_index_ok hsp, bind_ok]
      obtain ⟨o1, ho1, ho1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out (a, sp, b')
        (by have := es.property; omega))
      rw [ho1, bind_ok, he1, bind_ok, spec_ok]
      dsimp only
      refine ⟨⟨by omega, by rw [ho1v]; simp; omega, fun t' => ?_⟩, by omega⟩
      rw [ho1v, List.mem_append, hout t', he1', take_succ_of hed]
      simp only [List.mem_singleton, List.mem_append]
      constructor
      · rintro (⟨e', he', h1⟩ | rfl)
        · exact ⟨e', Or.inl he', h1⟩
        · exact ⟨(fr, p, t), Or.inr rfl, hk, hna, hsp, hnb⟩
      · rintro ⟨e', he' | rfl, h1, h2⟩
        · exact Or.inl ⟨e', he', h1, h2⟩
        · right
          obtain ⟨h3, h4, h5⟩ := h2
          rw [hna] at h3; rw [hsp] at h4; rw [hnb] at h5
          simp only [Option.some.injEq] at h3 h4 h5
          rw [h3, h4, h5]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have := vec_len_ge es e he hlt
      rw [this, List.take_length] at hout
      exact ⟨hol.trans he, hout⟩
  · exact ⟨by simp, by simp, fun t => by simp⟩

/-- `finish`, loop 10: the ends reached from the start, by their numbers. -/
theorem ends_kept_count (items : alloc.vec.Vec Usize) (ahead behind : alloc.vec.Vec Bool)
    (number : alloc.vec.Vec (Option Usize)) {n kept : Nat}
    (ha : ahead.val.length = n) (hitems : ∀ x ∈ items.val, x.val < n ∧ behind.val[x.val]? = some true)
    (hnum : NumInv ahead.val behind.val n number.val kept n) :
    eval.query.graph.GraphBuilder.finish_loop8 items ahead number (alloc.vec.Vec.new Usize)
      0#usize ⦃ r => r.val.length ≤ items.val.length ∧ ∀ m, m ∈ r.val ↔
        ∃ x ∈ items.val, ahead.val[x.val]? = some true ∧ number.val[x.val]? = some (some m) ⦄ := by
  unfold eval.query.graph.GraphBuilder.finish_loop8
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => items.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ items.val.length ∧ q.1.val.length ≤ q.2.val ∧ ∀ m, m ∈ q.1.val ↔
      ∃ x ∈ items.val.take q.2.val, ahead.val[x.val]? = some true ∧
        number.val[x.val]? = some (some m))
  · rintro ⟨out, j⟩ ⟨hj, hol, hout⟩
    dsimp only at hj hol hout ⊢
    unfold eval.query.graph.GraphBuilder.finish_loop8.body
    by_cases hlt : j < alloc.vec.Vec.len items
    · simp only [hlt, ↓reduceIte]
      have hlt' := vec_len_lt items j hlt
      obtain ⟨x, hx⟩ : ∃ x, items.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hx, bind_ok]
      obtain ⟨hxn, hbx⟩ := hitems x (List.mem_of_getElem? hx)
      obtain ⟨c, hc⟩ : ∃ c, ahead.val[x.val]? = some c :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [vec_index_ok hc, bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        rw [hj1, bind_ok, spec_ok]
        dsimp only
        refine ⟨⟨by omega, by omega, fun m => ?_⟩, by omega⟩
        rw [hout m, hj1', take_succ_of hx]
        constructor
        · rintro ⟨y, hy, h1⟩; exact ⟨y, List.mem_append_left _ hy, h1⟩
        · rintro ⟨y, hy, h1, h2⟩
          rcases List.mem_append.mp hy with hy | hy
          · exact ⟨y, hy, h1, h2⟩
          · simp only [List.mem_singleton] at hy; subst hy; rw [hc] at h1; simp at h1
      · simp only [↓reduceIte]
        obtain ⟨a, hna⟩ := hnum.2.2.1 x.val hxn (Or.inr ⟨hc, hbx⟩)
        rw [vec_index_ok hna, bind_ok]
        simp only
        obtain ⟨o1, ho1, ho1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out a
          (by have := items.property; omega))
        rw [ho1, bind_ok, hj1, bind_ok, spec_ok]
        dsimp only
        refine ⟨⟨by omega, by rw [ho1v]; simp; omega, fun m => ?_⟩, by omega⟩
        rw [ho1v, List.mem_append, hout m, hj1', take_succ_of hx]
        simp only [List.mem_singleton, List.mem_append]
        constructor
        · rintro (⟨y, hy, h1⟩ | rfl)
          · exact ⟨y, Or.inl hy, h1⟩
          · exact ⟨x, Or.inr rfl, hc, hna⟩
        · rintro ⟨y, hy | rfl, h1, h2⟩
          · exact Or.inl ⟨y, hy, h1, h2⟩
          · right; rw [hna] at h2; simp only [Option.some.injEq] at h2; exact h2.symm
    · simp only [hlt, ↓reduceIte, spec_ok]
      have := vec_len_ge items j hj hlt
      rw [this, List.take_length] at hout
      exact ⟨hol.trans hj, hout⟩
  · exact ⟨by simp, by simp, fun m => by simp⟩

theorem ends_kept_spec (items : alloc.vec.Vec Usize) (ahead behind : alloc.vec.Vec Bool)
    (number : alloc.vec.Vec (Option Usize)) {n kept : Nat}
    (ha : ahead.val.length = n) (hitems : ∀ x ∈ items.val, x.val < n ∧ behind.val[x.val]? = some true)
    (hnum : NumInv ahead.val behind.val n number.val kept n) :
    eval.query.graph.GraphBuilder.finish_loop8 items ahead number (alloc.vec.Vec.new Usize)
      0#usize ⦃ r => ∀ m, m ∈ r.val ↔
        ∃ x ∈ items.val, ahead.val[x.val]? = some true ∧ number.val[x.val]? = some (some m) ⦄ :=
  spec_mono (ends_kept_count items ahead behind number ha hitems hnum) fun _ h => h.2

/-! ## `finish` -/

open eval.query.graph in
/-- The actual scratch vectors, including the empty but retained stack between
the traversals. Both flag allocations have the same generated call. -/
def FinishTrace (b : GraphBuilder) (g : eval.query.graph.KeyGraph) : Prop :=
  ∃ outs ins forward backward blank st ahead empty seeded marked behind initial number,
    GraphBuilder.finish_loop0 b.nodes (alloc.vec.Vec.new (alloc.vec.Vec Usize))
      (alloc.vec.Vec.new (alloc.vec.Vec Usize)) 0#usize = ok (outs,ins) ∧
    GraphBuilder.finish_loop1 b.edges outs ins 0#usize = ok (forward,backward) ∧
    AdjOf b.edges.val true forward.val b.nodes.val b.edges.val.length ∧
    AdjOf b.edges.val false backward.val b.nodes.val b.edges.val.length ∧
    alloc.vec.from_elem core.clone.CloneBool false b.nodes = ok blank ∧
    blank.val = List.replicate b.nodes.val false ∧
    alloc.vec.Vec.push (alloc.vec.Vec.new Usize) 0#usize = ok st ∧
    DfsInv forward.val b.nodes.val (blank.val.set 0 true) st.val none ∧
    GraphBuilder.finish_loop2 forward (alloc.vec.Vec.set blank 0#usize true) st = ok (ahead,empty) ∧
    ahead.val.length = b.nodes.val ∧ empty.val = [] ∧
    GraphBuilder.finish_loop3 b.ends empty blank 0#usize = ok (b.ends.items,seeded,marked) ∧
    DfsInv backward.val b.nodes.val marked.val seeded.val none ∧
    GraphBuilder.finish_loop4 backward seeded marked = ok behind ∧ behind.val.length = b.nodes.val ∧
    GraphBuilder.finish_loop5 b.nodes (alloc.vec.Vec.new (Option Usize)) = ok initial ∧
    GraphBuilder.finish_loop6 b.nodes ahead behind initial 0#usize 0#usize = ok (number,g.nodes) ∧
    NumInv ahead.val behind.val b.nodes.val number.val g.nodes.val b.nodes.val ∧
    GraphBuilder.finish_loop7 b.pats b.edges ahead behind number
      (alloc.vec.Vec.new (Usize × eval.query.graph.SegPat × Usize)) 0#usize = ok g.edges ∧
    GraphBuilder.finish_loop8 b.ends.items ahead number (alloc.vec.Vec.new Usize) 0#usize = ok g.ends

/-- **`GraphBuilder::finish` (G9)**: the graph is well formed and spells exactly the keys that the
graph of the builder spells. -/
theorem finish_counts {b : eval.query.graph.GraphBuilder} {A : Built} (h : BuilderRep b A) :
    eval.query.graph.GraphBuilder.finish b ⦃ g =>
      g.nodes.val ≤ b.nodes.val ∧ g.edges.val.length ≤ b.edges.val.length ∧
      g.ends.val.length ≤ b.ends.items.val.length ∧ FinishTrace b g ∧
      GraphWf g ∧ ∀ k, (decodeGraph g).Spells k ↔ (builderGraph b).Spells k ⦄ := by
  have ht := builderRep_tables h
  have hN := h.start.1
  set n := b.nodes.val with hn
  have hes : ∀ e ∈ b.edges.val, e.1.val < n ∧ e.2.2.val < n :=
    fun e he => ⟨(ht.edges_lt e he).1, (ht.edges_lt e he).2.2⟩
  have hitems : ∀ x ∈ b.ends.items.val, x.val < n := by
    intro x hx
    apply h.ends_lt
    rw [← h.ends.1]
    exact List.mem_map_of_mem hx
  unfold eval.query.graph.GraphBuilder.finish
  show (do
    let r0 ← eval.query.graph.GraphBuilder.finish_loop0 b.nodes
      (alloc.vec.Vec.new (alloc.vec.Vec Usize)) (alloc.vec.Vec.new (alloc.vec.Vec Usize)) 0#usize
    let r1 ← eval.query.graph.GraphBuilder.finish_loop1 b.edges r0.1 r0.2 0#usize
    let ahead ← alloc.vec.from_elem core.clone.CloneBool false b.nodes
    let r2 ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) ahead 0#usize
    let stack ← alloc.vec.Vec.push (alloc.vec.Vec.new Usize) 0#usize
    let r3 ← eval.query.graph.GraphBuilder.finish_loop2 r1.1 (r2.2 true) stack
    let behind ← alloc.vec.from_elem core.clone.CloneBool false b.nodes
    let r4 ← eval.query.graph.GraphBuilder.finish_loop3 b.ends r3.2 behind 0#usize
    let behind2 ← eval.query.graph.GraphBuilder.finish_loop4 r1.2 r4.2.1 r4.2.2
    let number ← eval.query.graph.GraphBuilder.finish_loop5 b.nodes
      (alloc.vec.Vec.new (Option Usize))
    let r5 ← eval.query.graph.GraphBuilder.finish_loop6 b.nodes r3.1 behind2 number 0#usize 0#usize
    let edges ← eval.query.graph.GraphBuilder.finish_loop7 b.pats b.edges r3.1 behind2 r5.1
      (alloc.vec.Vec.new (Usize × eval.query.graph.SegPat × Usize)) 0#usize
    let ends ← eval.query.graph.GraphBuilder.finish_loop8 r4.1 r3.1 r5.1
      (alloc.vec.Vec.new Usize) 0#usize
    ok ({ nodes := r5.2, edges, ends } : eval.query.graph.KeyGraph)) ⦃ _ ⦄
  obtain ⟨r0, hr0, ho0, hi0⟩ := spec_imp_exists (lists_new_spec b.nodes)
  rw [hr0, bind_ok]
  obtain ⟨outs, ins⟩ := r0
  simp only at ho0 hi0
  dsimp only
  obtain ⟨r1, hr1, hout, hin⟩ := spec_imp_exists (lists_fill_spec b.edges n hes outs ins ho0 hi0)
  rw [hr1, bind_ok]
  obtain ⟨outs1, ins1⟩ := r1
  simp only at hout hin
  dsimp only
  have hadjO := adjOf_ok hout hes
  have hadjI := adjOf_ok hin hes
  -- the search from the start
  obtain ⟨ah, hah, hahv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneBool false b.nodes (by rfl))
  rw [hah, bind_ok]
  have h0 : (0#usize : Usize).val < ah.val.length := by rw [hahv]; simp; omega
  obtain ⟨c0, hc0⟩ : ∃ c, ah.val[(0#usize : Usize).val]? = some c :=
    ⟨_, List.getElem?_eq_getElem h0⟩
  rw [vec_index_mut_ok hc0, bind_ok]
  dsimp only
  obtain ⟨st, hst, hstv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize)
    0#usize (by simp; scalar_tac))
  rw [hst, bind_ok]
  rw [← hn] at hahv
  have hI0 : DfsInv outs1.val n (ah.val.set 0 true) st.val none := by
    rw [hahv]
    refine ⟨by simp, fun y hy => ?_, fun z hz => ?_, ?_⟩
    · rw [hstv] at hy
      simp at hy
      subst hy
      have hz : (0#usize : Usize).val = 0 := by simp
      rw [hz]
      exact ⟨List.getElem?_set_self (by rw [List.length_replicate]; exact hN), hN⟩
    · rw [hstv]
      by_cases hz0 : z = 0
      · exact Or.inl ⟨0#usize, by simp, by simp [hz0]⟩
      · rw [List.getElem?_set_ne (fun h' => hz0 h'.symm), List.getElem?_replicate] at hz
        split at hz <;> simp at hz
    · rw [hstv]
      have h1 := count_set_true (List.replicate n false) 0
        (by simp only [List.getElem?_replicate, hN, ↓reduceIte])
      have h2 : (List.replicate n false).count false = n := List.count_replicate_self
      have h3 : ((alloc.vec.Vec.new Usize).val ++ [0#usize]).length = 1 := by simp
      omega
  obtain ⟨r2, hr2, hal, hamono, hstk, hacl⟩ := spec_imp_exists
    (ahead_outer_spec outs1 hadjO (alloc.vec.Vec.set ah 0#usize true) st
      (by simpa [alloc.vec.Vec.set_val_eq] using hI0))
  rw [hr2, bind_ok]
  obtain ⟨ahead, stack1⟩ := r2
  simp only at hal hamono hstk hacl
  dsimp only
  have ha0 : ahead.val[0]? = some true :=
    hamono 0 (by simp [alloc.vec.Vec.set_val_eq]; rw [List.getElem?_set_self (by omega)])
  -- the search towards the ends
  rw [bind_ok]
  obtain ⟨r3, hr3, hv3, hI3, hends3⟩ := spec_imp_exists (ends_mark_spec (adj := ins1.val) b.ends
    hitems ah hahv stack1 hstk)
  rw [hr3, bind_ok]
  obtain ⟨v, stack2, behind1⟩ := r3
  simp only at hv3 hI3 hends3
  dsimp only
  obtain ⟨behind, hbr, hbl, hbmono, hbcl⟩ := spec_imp_exists
    (behind_outer_spec ins1 hadjI stack2 behind1 hI3)
  rw [hbr, bind_ok]
  have hbends : ∀ x ∈ b.ends.items.val, behind.val[x.val]? = some true :=
    fun x hx => hbmono _ (hends3 x hx)
  -- the numbers
  obtain ⟨num0, hnum0, hnum0v⟩ := spec_imp_exists (numbers_new_spec b.nodes)
  rw [hnum0, bind_ok]
  obtain ⟨r6, hr6, hnum⟩ := spec_imp_exists (numbers_spec b.nodes ahead behind hal hbl num0 hnum0v)
  rw [hr6, bind_ok]
  obtain ⟨number, kept⟩ := r6
  simp only at hnum
  dsimp only
  obtain ⟨r7, hr7, hedgeCount, hedges⟩ := spec_imp_exists (edges_kept_spec b.pats b.edges ahead behind number
    hal hbl ht.edges_lt hnum)
  rw [hr7, bind_ok]
  rw [hv3]
  obtain ⟨r8, hr8, hendCount, hends⟩ := spec_imp_exists (ends_kept_count b.ends.items ahead behind number hal
    (fun x hx => ⟨hitems x hx, hbends x hx⟩) hnum)
  rw [hr8, bind_ok, spec_ok]
  have trace : FinishTrace b ⟨kept,r7,r8⟩ := by
    rw [hv3] at hr3
    exact ⟨outs,ins,outs1,ins1,ah,st,ahead,stack1,stack2,behind1,behind,num0,number,
      hr0,hr1,hout,hin,hah,hahv,hst,hI0,hr2,hal,hstk,hr3,hI3,hbr,hbl,hnum0,hr6,hnum,hr7,hr8⟩
  obtain ⟨hnl, hkx, hall, hsome, hinj, hz⟩ := hnum
  refine ⟨hkx, hedgeCount, hendCount, trace, ?_⟩
  -- the marks are closed under the edges
  have hahead : ∀ e ∈ b.edges.val, ahead.val[e.1.val]? = some true →
      ahead.val[e.2.2.val]? = some true := by
    intro e he hx
    obtain ⟨l, hl⟩ : ∃ l, outs1.val[e.1.val]? = some l :=
      ⟨_, List.getElem?_eq_getElem (by rw [hout.1]; exact (hes e he).1)⟩
    refine hacl _ hx l hl e.2.2 (((hout.2 _ l hl).2 e.2.2).mpr ⟨e, ?_, ?_⟩)
    · rw [List.take_length]; exact he
    · simp
  have hbehind : ∀ e ∈ b.edges.val, behind.val[e.2.2.val]? = some true →
      behind.val[e.1.val]? = some true := by
    intro e he hy
    obtain ⟨l, hl⟩ : ∃ l, ins1.val[e.2.2.val]? = some l :=
      ⟨_, List.getElem?_eq_getElem (by rw [hin.1]; exact (hes e he).2)⟩
    refine hbcl _ hy l hl e.1 (((hin.2 _ l hl).2 e.1).mpr ⟨e, ?_, ?_⟩)
    · rw [List.take_length]; exact he
    · simp
  have hmemE : ∀ x, x ∈ (builderGraph b).ends ↔ ∃ u ∈ b.ends.items.val, u.val = x := by
    intro x
    simp only [builderGraph, List.mem_map]
  -- every node from which the graph spells a key is marked towards the ends
  have hback : ∀ x k, (builderGraph b).From x k → behind.val[x]? = some true := by
    intro x k hk
    induction hk with
    | stop hx =>
      obtain ⟨u, hu, rfl⟩ := (hmemE _).mp hx
      exact hbends u hu
    | edge he _ _ ih =>
      obtain ⟨e, he', p, -, rfl, -, rfl⟩ := mem_builderGraph_edges.mp he
      exact hbehind e he' ih
  have hlt : ∀ x k, (builderGraph b).From x k → x < n := by
    intro x k hk
    cases hk with
    | stop hx =>
      obtain ⟨u, hu, rfl⟩ := (hmemE _).mp hx
      exact hitems u hu
    | edge he _ _ =>
      obtain ⟨e, he', p, -, rfl, -, rfl⟩ := mem_builderGraph_edges.mp he
      exact (hes e he').1
  -- the graph kept
  generalize hF : decodeGraph ({ nodes := kept, edges := r7, ends := r8 } :
    eval.query.graph.KeyGraph) = F
  have hFe : ∀ x q y, (x, q, y) ∈ F.edges ↔ ∃ t ∈ r7.val, t.1.val = x ∧ decodeSegPat t.2.1 = q ∧
      t.2.2.val = y := by
    intro x q y
    rw [← hF]
    simp only [decodeGraph, List.mem_map, Prod.mk.injEq]
  have hFn : ∀ m, m ∈ F.ends ↔ ∃ u ∈ r8.val, u.val = m := by
    intro m
    rw [← hF]
    simp only [decodeGraph, List.mem_map]
  have hfwd : ∀ x k, (builderGraph b).From x k → ahead.val[x]? = some true →
      ∃ m : Usize, number.val[x]? = some (some m) ∧ F.From m.val k := by
    intro x k hk
    induction hk with
    | @stop x hx =>
      intro hax
      obtain ⟨u, hu, rfl⟩ := (hmemE _).mp hx
      obtain ⟨m, hm⟩ := hall u.val (hitems u hu) (Or.inr ⟨hax, hbends u hu⟩)
      exact ⟨m, hm, .stop ((hFn _).mpr ⟨m, (hends m).mpr ⟨u, hu, hax, hm⟩, rfl⟩)⟩
    | @edge x y q s k he hs hk ih =>
      intro hax
      obtain ⟨e, he', p, hp, rfl, rfl, rfl⟩ := mem_builderGraph_edges.mp he
      have hay := hahead e he' hax
      obtain ⟨m2, hm2, hF2⟩ := ih hay
      have hbx := hback _ _ (KeyGraph.From.edge he hs hk)
      have hby := hback _ _ hk
      obtain ⟨m1, hm1⟩ := hall e.1.val (hes e he').1 (Or.inr ⟨hax, hbx⟩)
      refine ⟨m1, hm1, .edge ((hFe _ _ _).mpr ⟨(m1, p, m2), (hedges _).mpr
        ⟨e, he', ⟨hax, hbx, hay, hby⟩, hm1, hp, hm2⟩, rfl, rfl, rfl⟩) hs hF2⟩
  have hbwd : ∀ m k, F.From m k → ∀ x (u : Usize), number.val[x]? = some (some u) → u.val = m →
      (builderGraph b).From x k := by
    intro m k hk
    induction hk with
    | stop hm =>
      intro x u hu hum
      obtain ⟨u', hu', rfl⟩ := (hFn _).mp hm
      obtain ⟨x', hx', -, hnx'⟩ := (hends u').mp hu'
      have := hinj x x'.val u u' hu hnx' hum
      subst this
      exact .stop ((hmemE _).mpr ⟨x', hx', rfl⟩)
    | edge he hs _ ih =>
      intro x u hu hum
      obtain ⟨t, ht', rfl, rfl, rfl⟩ := (hFe _ _ _).mp he
      obtain ⟨e, he', -, h1, h2, h3⟩ := (hedges t).mp ht'
      have := hinj x e.1.val u t.1 hu h1 hum
      subst this
      exact .edge (mem_builderGraph_edges.mpr ⟨e, he', t.2.1, h2, rfl, rfl, rfl⟩) hs
        (ih e.2.2.val t.2.2 h3 rfl)
  have hz0 := hz (by omega)
  refine ⟨⟨fun t ht' => ?_, fun u hu => ?_⟩, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · obtain ⟨e, -, -, h1, -, h3⟩ := (hedges t).mp ht'
    exact ⟨(hsome _ _ h1).2.1, (hsome _ _ h3).2.1⟩
  · obtain ⟨x, -, -, hx⟩ := (hends u).mp hu
    exact (hsome _ _ hx).2.1
  · exact hbwd 0 k hk 0 0#usize hz0 rfl
  · obtain ⟨m, hm, hFm⟩ := hfwd 0 k hk ha0
    rw [hz0] at hm
    simp only [Option.some.injEq] at hm
    rw [← hm] at hFm
    simpa [KeyGraph.Spells] using hFm

theorem finish_spec {b : eval.query.graph.GraphBuilder} {A : Built} (h : BuilderRep b A) :
    eval.query.graph.GraphBuilder.finish b ⦃ g =>
      (decodeGraph g).size ≤ b.nodes.val + b.edges.val.length ∧
      GraphWf g ∧ ∀ k, (decodeGraph g).Spells k ↔ (builderGraph b).Spells k ⦄ := by
  refine spec_mono (finish_counts h) ?_
  rintro g ⟨hn, he, -, -, wf, sem⟩
  exact ⟨by simpa [KeyGraph.size, decodeGraph] using Nat.add_le_add hn he, wf, sem⟩

/-- **The keys of a finished builder**: what the builder has been given spells them. -/
theorem finish_spells_size {b : eval.query.graph.GraphBuilder} {A : Built} (h : BuilderRep b A) :
    eval.query.graph.GraphBuilder.finish b ⦃ g =>
      (decodeGraph g).size ≤ b.nodes.val + b.edges.val.length ∧
      GraphWf g ∧ ∀ k, (decodeGraph g).Spells k ↔ A.Spells k ⦄ :=
  spec_mono (finish_spec h) (fun _ ⟨sz, hw, hs⟩ => ⟨sz, hw, fun k => (hs k).trans (builderRep_spells h k)⟩)

theorem finish_spells {b : eval.query.graph.GraphBuilder} {A : Built} (h : BuilderRep b A) :
    eval.query.graph.GraphBuilder.finish b ⦃ g =>
      GraphWf g ∧ ∀ k, (decodeGraph g).Spells k ↔ A.Spells k ⦄ :=
  spec_mono (finish_spells_size h) (fun _ post => post.2)

end Lemma.Link.QueryGraph
