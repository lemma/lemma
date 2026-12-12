module
public import Proofs.Query.RustCloseWorld
public import Proofs.Query.RustWorldElemProvLoop

/-! Part C10a of goal 5, run 2: **what the machine of `close` keeps besides its representation**,
and the facts of the world it needs.

- `NodesFixed w T a`: the root of every used node is fixed by the table `T` (its roots are the first of
  `T` with their keys, `FixedIn`) and is empty or ends in a root. A read whose innermost root is the
  root of its node is then its own canonical place (`done_local`), which is the panic `c != id(q)`
  of `route` excluded.
- `pcount a`: the places met in the nodes, for the measure of the loop.
- the places of a table of a world in a heap have paths no longer than the heap
  (`placeRep_path_le`), for the rooms.
- a canonical place of a rooted place is rooted (`done_rooted`), each of its roots is a root of
  the world at a site (`done_root_site`), and its innermost root is fixed (`done_fixed`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Fixed roots -/

theorem fixedIn_T_mono {T T' : List Key} (hp : T <+: T') {s : Nat} {k : Key}
    (h : FixedIn w T s k) : FixedIn w T' s k := by
  intro n hn hle
  obtain ⟨U, rfl⟩ := hp
  simp [List.find?_append, h n hn hle]

/-- The roots of a key that a fixed key is a prefix of, up to the length of the prefix, are fixed. -/
theorem fixedIn_of_prefix {T : List Key} {B k : Key} (hB : FixedIn w T B.length B)
    (hpre : B <+: k) : FixedIn w T B.length k := by
  intro n hn hle
  have hR : RootAt B n := (ElemProvP.rootAt_pre hpre hle).1 hn
  rw [ElemProvP.take_pre hpre hle]
  exact hB n hR hle

/-- The part of a key up to a root is fixed when the key is fixed there. -/
theorem fixedIn_take {T : List Key} {s m : Nat} {k : Key} (h : FixedIn w T s k) (hm : m ≤ s) :
    FixedIn w T (k.take m).length (k.take m) := by
  intro n hn hle
  have hlen : (k.take m).length ≤ m := by simp
  have hR : RootAt k n := (ElemProvP.rootAt_pre (List.take_prefix m k) hle).2 hn
  rw [List.take_take, Nat.min_eq_left (by omega)]
  exact h n hR (by omega)

/-- **A read whose innermost root is the fixed root of its node is its own canonical place.** -/
theorem done_local (E : Demand.Env w A L) {T : List Key} (hG : GoodMet w T) {B : Key} {ρ : Place}
    (hB : FixedIn w T B.length B) (hpre : B <+: ρ.frame.instance.path)
    (hinn : Innermost ρ.frame.instance.path B.length) : Done w T ρ ρ := by
  have hfx : FixedIn w T B.length (Place.path ρ) := fixedIn_of_prefix hB hpre
  have hroots : ∀ n, RootAt (Place.path ρ) n → n ≤ B.length := by
    intro n hn
    rcases hinn with ⟨-, h0⟩ | ⟨-, hle⟩
    · exact absurd hn (h0 n)
    · exact hle n hn
  obtain ⟨s', hl, hr⟩ := loop_self E hG hfx hroots (Place.path ρ).length 0 (by omega)
  exact ⟨s', hl, hr⟩

/-- **A canonical place of a rooted place is rooted.** -/
theorem loop_rooted {T : List Key} (hG : GoodMet w T) {s s' : Nat} {π π' : Place}
    (h : Loop w T s π s' π') : (∃ n, RootAt (Place.path π) n) → ∃ n, RootAt (Place.path π') n := by
  induction h with
  | refl => exact id
  | @step s n s' π π' hf _ hin _ _ ih =>
    intro _
    exact ih ⟨_, (ElemProvP.next_path_pre hG hin (List.take_prefix n _)).2⟩

theorem done_rooted {T : List Key} (hG : GoodMet w T) {ρ π' : Place} (h : Done w T ρ π')
    (hr : ∃ n, RootAt (Place.path ρ) n) : ∃ n, RootAt (Place.path π') n :=
  let ⟨_, hl, _⟩ := h
  loop_rooted hG hl hr

/-- **The canonical place is fixed**: its roots are the first of the table with their keys, and
none is after the end of the loop. -/
theorem done_fixed {T : List Key} (hG : GoodMet w T) {ρ π' : Place} (h : Done w T ρ π') :
    ∃ s, FixedIn w T s (Place.path π') ∧ ∀ n, RootAt (Place.path π') n → n ≤ s := by
  obtain ⟨s, hl, hr⟩ := h
  exact ⟨s, loop_fixedIn hG hl (fixedIn_zero T _), hr⟩

/-- **Each root of a canonical place is a root of the world, at a site.** -/
theorem done_root_site (E : Demand.Env w A L) {T : List Key} (hG : GoodMet w T) {ρ π' : Place}
    (h : Done w T ρ π') (n : Nat) (hn : RootAt (Place.path π') n) :
    ∃ dd, w.ctx.evidence.site (Demand.zeroToOne ((Place.path π').take n)) = some dd := by
  obtain ⟨s, hfx, hr⟩ := done_fixed hG h
  have hfind := hfx n hn (hr n hn)
  obtain ⟨⟨dd, hR⟩, -, -⟩ := hG _ (List.mem_of_find?_eq_some hfind)
  exact ⟨dd, isRoot_site E hR⟩

/-! ## The roots of the nodes -/

/-- A node is used: it has a place or an entry. A class node made only for an edge of the global
reads (`class_edge`) is not used until a place is met in it. -/
def Used (a : AClosed) (n : Nat) : Prop :=
  a.places n ≠ [] ∨ a.entry n ≠ none

/-- **The roots of the used nodes are fixed** by the table `T`, and each is empty or ends in a
root. -/
def NodesFixed (w : World) (T : List Key) (a : AClosed) : Prop :=
  ∀ n, n < a.nodes → Used a n → FixedIn w T (a.base n).length (a.base n) ∧
    (a.base n = [] ∨ RootAt (a.base n) (a.base n).length)

theorem nodesFixed_T_mono {T T' : List Key} (hp : T <+: T') {a : AClosed}
    (h : NodesFixed w T a) : NodesFixed w T' a :=
  fun n hn hu => ⟨fixedIn_T_mono hp (h n hn hu).1, (h n hn hu).2⟩

/-- A place met in a node: the node is used already, or its root is fixed. -/
theorem nodesFixed_meet {T : List Key} {a : AClosed} (h : NodesFixed w T a) (n : Nat)
    (π : Place) (hu : Used a n ∨ (FixedIn w T (a.base n).length (a.base n) ∧
      (a.base n = [] ∨ RootAt (a.base n) (a.base n).length))) :
    NodesFixed w T (cMeet a n π) := by
  intro m hm hum
  by_cases hmn : m = n
  · subst hmn
    rcases hu with hu | hu
    · exact h m hm hu
    · exact hu
  · refine h m hm ?_
    simpa [Used, cMeet, Function.update_of_ne hmn] using hum

theorem nodesFixed_edge {T : List Key} {a : AClosed} (h : NodesFixed w T a)
    (e : Nat × Key × Nat) : NodesFixed w T (cEdge a e) := h

theorem nodesFixed_node {T : List Key} {a : AClosed} (h : NodesFixed w T a) {B : Key}
    (hB : FixedIn w T B.length B) (hr : B = [] ∨ RootAt B B.length) (en : Option Place) :
    NodesFixed w T (cNode a B en) := by
  intro n hn hu
  by_cases hna : n = a.nodes
  · subst hna
    simp only [cNode, Function.update_self]
    exact ⟨hB, hr⟩
  · have hn' : n < a.nodes := by simp [cNode] at hn; omega
    simp only [cNode, Function.update_of_ne hna]
    exact h n hn' (by simpa [Used, cNode, Function.update_of_ne hna] using hu)

/-- A class node with no entry and no place keeps the roots of the used nodes fixed, whatever its
root. -/
theorem nodesFixed_node_none {T : List Key} {a : AClosed} (h : NodesFixed w T a) (B : Key) :
    NodesFixed w T (cNode a B none) := by
  intro n hn hu
  by_cases hna : n = a.nodes
  · subst hna
    simp [Used, cNode] at hu
  · have hn' : n < a.nodes := by simp [cNode] at hn; omega
    simp only [cNode, Function.update_of_ne hna]
    exact h n hn' (by simpa [Used, cNode, Function.update_of_ne hna] using hu)

/-! ## The places met, counted -/

/-- The number of places met in the nodes. -/
noncomputable def pcount (a : AClosed) : Nat :=
  ∑ n ∈ Finset.range a.nodes, (a.places n).length

theorem pcount_edge (a : AClosed) (e : Nat × Key × Nat) : pcount (cEdge a e) = pcount a := rfl

theorem pcount_node (a : AClosed) (B : Key) (en : Option Place) :
    pcount (cNode a B en) = pcount a := by
  unfold pcount
  simp only [cNode, Finset.sum_range_succ, Function.update_self, List.length_nil, add_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  have : n ≠ a.nodes := by simp at hn; omega
  simp [Function.update_of_ne this]

theorem pcount_meet (a : AClosed) {n : Nat} (hn : n < a.nodes) (π : Place) :
    pcount (cMeet a n π) = pcount a + (if π ∈ a.places n then 0 else 1) := by
  unfold pcount
  simp only [cMeet]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hn),
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hn)]
  have hrest : ∑ x ∈ (Finset.range a.nodes).erase n,
      (Function.update a.places n (if π ∈ a.places n then a.places n else a.places n ++ [π]) x).length
      = ∑ x ∈ (Finset.range a.nodes).erase n, (a.places x).length := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hrest, Function.update_self]
  split <;> simp; omega

/-! ## Paths of places are no longer than the heap -/

theorem pathRep_le_cells {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {i : Nat} {k : Key} (h : PathRep heap i k) :
    k.length ≤ heap.cells.val.length := by
  have hle := pathRep_length_le hw h
  cases h with
  | nil => simp
  | push hc =>
    have := (List.getElem?_eq_some_iff.mp hc).1
    omega

theorem instanceRep_path_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {i : Nat} {I : Instance} (h : InstanceRep nodes heap i I) :
    I.path.length ≤ heap.cells.val.length := by
  cases h with
  | mk _ _ hp => exact pathRep_le_cells hw hp

/-- **The path of a place in a heap is no longer than the heap.** -/
theorem placeRep_path_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {p : eval.outcome.Place} {π : Place} (h : PlaceRep nodes heap p π) :
    π.frame.instance.path.length ≤ heap.cells.val.length := by
  obtain ⟨Φ, e⟩ := π
  have hf := h.1
  cases hf with
  | root _ hj => exact instanceRep_path_le hw hj
  | cons _ hj => exact instanceRep_path_le hw hj

/-- The places of the table of a world have paths no longer than the heap. -/
theorem table_path_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {t : eval.query.table.PlaceTable} {ps : List Place}
    (h : PlaceTableRep nodes heap t ps) {i : Nat} {π : Place} (hπ : ps[i]? = some π) :
    π.frame.instance.path.length ≤ heap.cells.val.length := by
  obtain ⟨p, -, hpr⟩ := Lists.forall₂_getElem?_right h.1 hπ
  exact placeRep_path_le hw hpr

end Lemma.Link.QueryClose
