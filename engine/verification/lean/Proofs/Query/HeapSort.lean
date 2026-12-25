module
public import Mathlib.Data.List.Basic

/-! **A heap sort in place, on lists.** What the loops of the sort of `required`
(`engine/src/core/eval/query/order.rs`) hold: `Under` is the heap with one key that may be too early
(`Under.swap` moves it down, `Under.leaf` and `Under.stay` end), `Under.build` starts the next key of
the first phase, and `Done.next` moves the last key of the heap to its final position. `lt` is any
order in which being not later is transitive. -/

@[expose] public section

namespace Lemma.HeapSort

variable {α : Type} {lt : α → α → Prop} {d : α} {l : List α} {s e p c : Nat}

/-- The order `lt` leaves a total preorder: `¬ lt` is transitive. -/
def Weak (lt : α → α → Prop) : Prop :=
  (∀ a, ¬ lt a a) ∧ (∀ a b, lt a b → ¬ lt b a) ∧ ∀ a b c, ¬ lt a b → ¬ lt b c → ¬ lt a c

/-- From the position `s` no key among the first `e` comes after the key above it, except below `p`;
and no key below `p` comes after the key above `p`. -/
def Under (lt : α → α → Prop) (d : α) (l : List α) (s e p : Nat) : Prop :=
  (∀ i, 0 < i → i < e → s ≤ (i-1)/2 → (i-1)/2 ≠ p → ¬ lt (l.getD ((i-1)/2) d) (l.getD i d)) ∧
  ∀ i, 0 < i → i < e → (i-1)/2 = p → 0 < p → s ≤ (p-1)/2 →
    ¬ lt (l.getD ((p-1)/2) d) (l.getD i d)

/-- From the position `s` no key among the first `e` comes after the key above it. -/
def Heap (lt : α → α → Prop) (d : α) (l : List α) (s e : Nat) : Prop :=
  ∀ i, 0 < i → i < e → s ≤ (i-1)/2 → ¬ lt (l.getD ((i-1)/2) d) (l.getD i d)

/-- The keys from the position `e` are at their final positions. -/
def Done (lt : α → α → Prop) (d : α) (l : List α) (e : Nat) : Prop :=
  ∀ i j, i < j → e ≤ j → j < l.length → ¬ lt (l.getD j d) (l.getD i d)

/-- Two keys at different positions change places. -/
def swap (d : α) (l : List α) (p c : Nat) : List α := (l.set p (l.getD c d)).set c (l.getD p d)

theorem swap_length : (swap d l p c).length = l.length := by simp [swap]

theorem swap_getD (hp : p < l.length) (hc : c < l.length) (i : Nat) :
    (swap d l p c).getD i d =
      if i = c then l.getD p d else if i = p then l.getD c d else l.getD i d := by
  unfold swap
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h : i = c
  · subst h; simp [hc]
  · by_cases k : i = p
    · subst k; simp [h, Ne.symm h, hp]
    · simp [h, k, Ne.symm h, Ne.symm k]

theorem swap_perm (hp : p < l.length) (hc : c < l.length) : (swap d l p c).Perm l := by
  unfold swap
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hc,
    Option.getD_some]
  exact List.set_set_perm hp hc

theorem Under.leaf (h : Under lt d l s e p) (last : e / 2 ≤ p) : Heap lt d l s e :=
  fun i pos below from_ => h.1 i pos below from_ (by omega)

/-- The later of the two keys below `p`: no key below `p` comes after it. -/
def Latest (lt : α → α → Prop) (d : α) (l : List α) (e p c : Nat) : Prop :=
  0 < c ∧ c < e ∧ (c-1)/2 = p ∧
    ∀ i, 0 < i → i < e → (i-1)/2 = p → ¬ lt (l.getD c d) (l.getD i d)

theorem Under.stay (w : Weak lt) (h : Under lt d l s e p) (top : Latest lt d l e p c)
    (fits : ¬ lt (l.getD p d) (l.getD c d)) : Heap lt d l s e := by
  intro i pos below from_
  by_cases eq : (i-1)/2 = p
  · rw [eq]
    exact w.2.2 _ _ _ fits (top.2.2.2 i pos below eq)
  · exact h.1 i pos below from_ eq

theorem Under.swap (w : Weak lt) (h : Under lt d l s e p) (top : Latest lt d l e p c)
    (inside : e ≤ l.length) (from_ : s ≤ p) (late : lt (l.getD p d) (l.getD c d)) :
    Under lt d (swap d l p c) s e c := by
  obtain ⟨cp,ce,cq,best⟩ := top
  have get := swap_getD (d := d) (l := l) (p := p) (c := c) (by omega) (by omega)
  constructor
  · intro i pos below si other
    rw [get, get, ite_eq_right other]
    by_cases ic : i = c
    · rw [ite_eq_left ic, ic, ite_eq_left cq]
      exact w.2.1 _ _ late
    rw [ite_eq_right ic]
    by_cases up : (i-1)/2 = p
    · rw [ite_eq_left up, ite_eq_right (by omega)]
      exact best i pos below up
    rw [ite_eq_right up]
    by_cases ip : i = p
    · rw [ite_eq_left ip, ip]
      exact h.2 c cp ce cq (by omega) (by omega)
    · rw [ite_eq_right ip]
      exact h.1 i pos below si up
  · intro i pos below up _ _
    rw [get, get, cq, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
      ite_eq_right (by omega), ← up]
    exact h.1 i pos below (by omega) (by omega)

/-- In the first phase the heap from `s + 1` starts the sinking of the key at `s`. -/
theorem Under.build (h : Heap lt d l (s+1) e) : Under lt d l s e s :=
  ⟨fun i pos below from_ other => h i pos below (by omega), fun _ _ _ _ _ _ => by omega⟩

theorem Heap.start (half : e / 2 ≤ s) : Heap lt d l s e := fun _ _ _ _ => by omega

/-- No key of a heap comes after its first one. -/
theorem Heap.first (w : Weak lt) (h : Heap lt d l 0 e) (i : Nat) (below : i < e) :
    ¬ lt (l.getD 0 d) (l.getD i d) := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases zero : i = 0
    · rw [zero]; exact w.1 _
    · exact w.2.2 _ _ _ (ih ((i-1)/2) (by omega) (by omega)) (h i (by omega) below (by omega))

/-- What sinking the key at a position among the first `e` keeps. -/
structure Kept (d : α) (e : Nat) (l r : List α) : Prop where
  perm : r.Perm l
  tail : ∀ i, e ≤ i → r.getD i d = l.getD i d
  head : ∀ i, i < e → ∃ j, j < e ∧ r.getD i d = l.getD j d

theorem Kept.refl : Kept d e l l := ⟨.refl _, fun _ _ => rfl, fun i h => ⟨i, h, rfl⟩⟩

theorem Kept.trans {m r : List α} (h : Kept d e l m) (k : Kept d e m r) : Kept d e l r where
  perm := k.perm.trans h.perm
  tail i le := (k.tail i le).trans (h.tail i le)
  head i lt := by
    obtain ⟨j,jl,eq⟩ := k.head i lt
    obtain ⟨x,xl,eq'⟩ := h.head j jl
    exact ⟨x,xl,eq.trans eq'⟩

theorem Kept.swap (hp : p < e) (hc : c < e) (inside : e ≤ l.length) :
    Kept d e l (swap d l p c) := by
  have get := swap_getD (d := d) (l := l) (p := p) (c := c) (by omega) (by omega)
  refine ⟨swap_perm (by omega) (by omega), fun i le => ?_, fun i lt => ?_⟩
  · rw [get, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [get]
    split
    · exact ⟨p,hp,rfl⟩
    · split
      · exact ⟨c,hc,rfl⟩
      · exact ⟨i,lt,rfl⟩

theorem Kept.done {r : List α} (h : Kept d e l r) (all : Done lt d l e) : Done lt d r e := by
  intro i j ij ej jl
  rw [h.perm.length_eq] at jl
  rw [h.tail j ej]
  by_cases ie : i < e
  · obtain ⟨x,xe,eq⟩ := h.head i ie
    rw [eq]
    exact all x j (by omega) ej jl
  · rw [h.tail i (by omega)]
    exact all i j ij ej jl

theorem Done.start : Done lt d l l.length := fun _ _ _ _ _ => by omega

/-- The first key of the heap changes places with the last one. -/
theorem Done.next (w : Weak lt) (heap : Heap lt d l 0 (e+1)) (all : Done lt d l (e+1))
    (inside : e + 1 ≤ l.length) (more : 0 < e) :
    Done lt d (HeapSort.swap d l e 0) e ∧ Under lt d (HeapSort.swap d l e 0) 0 e 0 := by
  have get := swap_getD (d := d) (l := l) (p := e) (c := 0) (by omega) (by omega)
  constructor
  · intro i j ij ej jl
    rw [swap_length] at jl
    rw [get, get, ite_eq_right (show j ≠ 0 by omega)]
    by_cases je : j = e
    · rw [ite_eq_left je]
      split
      · exact heap.first w _ (by omega)
      · rw [ite_eq_right (by omega)]
        exact heap.first w _ (by omega)
    · rw [ite_eq_right je]
      split
      · exact all _ _ (by omega) (by omega) jl
      · split
        · exact all _ _ (by omega) (by omega) jl
        · exact all _ _ ij (by omega) jl
  · refine ⟨fun i pos below _ other => ?_, fun _ _ _ _ zero _ => absurd zero (by omega)⟩
    rw [get, get, ite_eq_right other, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact heap i pos (by omega) (by omega)

theorem Done.pairwise (all : Done lt d l e) (few : e ≤ 1) :
    l.Pairwise fun a b => ¬ lt b a := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj ij
  have := all i j ij (by omega) hj
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    using this

end Lemma.HeapSort
