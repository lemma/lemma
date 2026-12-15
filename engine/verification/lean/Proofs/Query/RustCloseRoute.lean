module
public import Proofs.Query.RustCloseInv
public import Proofs.Query.RustMustUnion
public import Proofs.Query.RustCloseWork

/-! Part C10a of goal 5, run 2: **`Machine::route`**, a read routed to its node.

The read `ρ` of a place of the node `n` (whose root `B` is a prefix of the path of `ρ`) has its
canonical place `π'` computed (`canonical_of`). When the innermost root of `ρ` is `B`, `ρ` is its
own canonical place (`done_local`: `B` is fixed by the table) and is met in `n`; else the region it
enters has the node of `π'` (`node_of`), with the edge from `n` labelled with the parts of the path
of `ρ` between `B` and its innermost root, and `π'` is met there (`RouteStep`). The two panics of
the Rust (`len < base_len`, `c != id(q)`) are excluded: the root of a node ends in a root, so the
innermost root of `ρ` is not shorter; and `ρ` is canonical in the first case. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {L : Limits} {wid : Bool} {G : List Key → Prop}

/-! ## A larger table of places -/

theorem idsRep_ps_mono {ps ps' : List Place} (hp : ps <+: ps') {xs : List Nat}
    {πs : List Place} (h : IdsRep ps xs πs) : IdsRep ps' xs πs :=
  h.imp fun _ _ hx => getElem?_append_of' hp hx
where
  getElem?_append_of' {ps ps' : List Place} (hp : ps <+: ps') {i : Nat} {π : Place}
      (hx : ps[i]? = some π) : ps'[i]? = some π := by
    obtain ⟨U, rfl⟩ := hp
    exact getElem?_append_of hx

theorem machRep_ps_mono {vals : List eval.request.ReqVal} {heap : eval.heap.Heap}
    {ps ps' : List Place} (hp : ps <+: ps') {M : eval.query.machine.Machine} {a : AClosed}
    (h : MachRep vals heap ps M a) : MachRep vals heap ps' M a := by
  have hg : ∀ {i : Nat} {π : Place}, ps[i]? = some π → ps'[i]? = some π :=
    fun hx => idsRep_ps_mono.getElem?_append_of' hp hx
  refine ⟨⟨h.out.kind, h.out.nodes, h.out.placesLen, fun n x hx => ?_, h.out.edges,
    fun n s hs => ?_, h.out.givens.imp fun _ _ hx => ?_⟩, h.nodesWf, h.nodesGet, h.nodesAll,
    h.classesWf, h.classesGet, h.classesAll, h.edgesWf, h.edgesGet, h.ctx0, h.work,
    h.classesNz, h.edgesNd⟩
  · obtain ⟨h1, h2, h3⟩ := h.out.ctx n x hx
    refine ⟨h1, h2, ?_⟩
    cases hx1 : x.entry <;> cases hx2 : a.entry n <;> simp_all [EntryRep]
  · obtain ⟨xs, h1, h2⟩ := h.out.places n s hs
    exact ⟨xs, h1, idsRep_ps_mono hp h2⟩
  · exact ⟨hx.1, hg hx.2.1, hx.2.2⟩

/-! ## The step of the Lean closure -/

/-- **What `route` does to the closure**: `ρ` is met in the node `n` when its innermost root is
the root of `n` (it is then its own canonical place); else the node `t` of its canonical place `π'`
(the node made for it, or the one there was) gets the edge from `n` labelled with the parts of the
path of `ρ` after the root of `n` up to its innermost root, and `π'` is met in `t`. -/
def RouteStep (a : AClosed) (n : Nat) (ρ π' : Place) (a' : AClosed) : Prop :=
  (Innermost ρ.frame.instance.path (a.base n).length ∧ π' = ρ ∧ a' = cMeet a n ρ) ∨
  (∃ (len : Nat) (a1 : AClosed) (t : Nat), (a.base n).length < len ∧
    Innermost ρ.frame.instance.path len ∧ (a1 = a ∨ a1 = cNode a (a1.base t) (some π')) ∧
    t < a1.nodes ∧ a1.entry t = some π' ∧
    a' = cMeet (cEdge a1 (n, (ρ.frame.instance.path.drop (a.base n).length).take
      (len - (a.base n).length), t)) t π')

/-- The number of places met and the work list after a meet: both kept, or both one more. -/
def WorkStep (work work' : List (Usize × Usize)) (a a' : AClosed) : Prop :=
  (work' = work ∧ pcount a' = pcount a) ∨ (∃ x, work' = work ++ [x] ∧ pcount a' = pcount a + 1)

theorem workStep_meet {M M' : eval.query.machine.Machine} {a : AClosed} {n : Nat} (hn : n < a.nodes)
    {π : Place} {node c : Usize}
    (h : M'.work.val = (if π ∈ a.places n then M.work.val else M.work.val ++ [(node, c)])) :
    WorkStep M.work.val M'.work.val a (cMeet a n π) := by
  unfold WorkStep
  rw [pcount_meet a hn π]
  by_cases hm : π ∈ a.places n
  · simp only [hm, ↓reduceIte] at h ⊢
    exact Or.inl ⟨h, by simp⟩
  · simp only [hm, ↓reduceIte] at h ⊢
    exact Or.inr ⟨_, h, by simp⟩

theorem workStep_congr {work work' : List (Usize × Usize)} {a b a' : AClosed}
    (h : WorkStep work work' b a') (he : pcount b = pcount a) : WorkStep work work' a a' := by
  unfold WorkStep at h ⊢
  rw [he] at h
  exact h

/-! ## `Machine::route` -/

/-- The bound of the measure of the world after `route`: `canonical_of` (`canF`), then the path of
the edge (`path_of`) and the node (`node_of`: `path_of` and `zero_to_one`), each holding at most `g`
of the cells and the cells they hold. -/
noncomputable def rtF (gE g : Nat → Nat) (D : Finset Place) (x : Nat) : Nat :=
  6 * canF gE D x + g (4 * canF gE D x + g (2 * canF gE D x + g (canF gE D x)))

end Lemma.Link.QueryClose
