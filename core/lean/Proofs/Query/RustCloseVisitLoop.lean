module
public import Proofs.Query.RustCloseRoute
public import Proofs.Query.RustCloseRecord

/-! Part C10a of goal 5, run 5: **the loop of `Machine::visit` over the reads of a record.**

Each read `ρ` of the record (an id of the table of places) is followed (`follows`) and, when it
follows, routed from the node `node` (`route`). The loop keeps a step of the world, the closure
growing (`AExt`) with what goes on the work list (`WorkMet`), and gives for each read that follows
its canonical place `π'` (`Done`), finished, and where it is in the closure (`RoutedR`): met in
`node` (its innermost root is the root of `node`), or the entry of a node `t` with the edge from
`node` labelled with the parts of its path up to its innermost root.

What each read needs is the premise `hrd` (asked for, `EnsureAt`, `EnsureFinCanon`, below the root
of `node`); `visit` discharges it. The room: `readRoom` at the bound of the measure after all
reads (`readF` iterated), and one more node, entry, edge and pair of the work list per read. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {L : Limits} {wid : Bool} {G : List Key → Prop}

/-! ## Where a read routed is in the closure -/

/-- **A read `ρ` of a place of the node `n` routed, with its canonical place `π'`**: met in `n`
when its innermost root is the root of `n` (then `π' = ρ`), else `π'` is the entry of a node `t`, met
there, with the edge from `n` labelled with the parts of the path of `ρ` after the root of `n` up to
its innermost root. Kept as the closure grows (`routedR_ext`). -/
def RoutedR (a : AClosed) (n : Nat) (ρ π' : Place) : Prop :=
  (Innermost ρ.frame.instance.path (a.base n).length ∧ π' = ρ ∧ ρ ∈ a.places n) ∨
  ∃ len t, (a.base n).length < len ∧ Innermost ρ.frame.instance.path len ∧
    (n, (ρ.frame.instance.path.drop (a.base n).length).take (len - (a.base n).length), t) ∈
      a.edges ∧ t < a.nodes ∧ a.entry t = some π' ∧ π' ∈ a.places t

theorem routedR_ext {a a' : AClosed} (h : AExt a a') {n : Nat} (hn : n < a.nodes) {ρ π' : Place}
    (r : RoutedR a n ρ π') : RoutedR a' n ρ π' := by
  obtain ⟨hb, -, hp⟩ := h.old n hn
  unfold RoutedR
  rw [hb]
  rcases r with ⟨h1, h2, h3⟩ | ⟨len, t, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl ⟨h1, h2, hp.subset h3⟩
  · obtain ⟨-, he, hpt⟩ := h.old t h4
    exact Or.inr ⟨len, t, h1, h2, h.edges.subset h3, lt_of_lt_of_le h4 h.nodes,
      by rw [he]; exact h5, hpt.subset h6⟩

theorem mem_cMeet (a : AClosed) (n : Nat) (π : Place) : π ∈ (cMeet a n π).places n := by
  simp only [cMeet, Function.update_self]
  split
  · assumption
  · simp

theorem routeStep_routedR {a a' : AClosed} {n : Nat} {ρ π' : Place} (hs : RouteStep a n ρ π' a')
    (hn : n < a.nodes) : RoutedR a' n ρ π' := by
  rcases hs with ⟨h1, rfl, rfl⟩ | ⟨len, a1, t, h1, h2, ha1, ht, hte, rfl⟩
  · exact Or.inl ⟨h1, rfl, mem_cMeet a n π'⟩
  · have hb : a1.base n = a.base n := by
      rcases ha1 with e | e
      · rw [e]
      · rw [e]
        simp [cNode, Function.update_of_ne (show n ≠ a.nodes by omega)]
    refine Or.inr ⟨len, t, ?_⟩
    have hb2 : (cMeet (cEdge a1 (n, (ρ.frame.instance.path.drop (a.base n).length).take
        (len - (a.base n).length), t)) t π').base n = a.base n := hb
    rw [hb2]
    refine ⟨h1, h2, ?_, ht, hte, mem_cMeet _ _ _⟩
    show _ ∈ (if _ ∈ a1.edges then a1.edges else _)
    split
    · assumption
    · simp

/-- **An edge `route` makes** from the node `n` for the read `ρ` with its canonical place `π'`: labelled
with the parts of the path of `ρ` after the root of `n` up to its innermost root, into a node `t`
whose entry is `π'`. -/
def RouteEdge (a : AClosed) (n : Nat) (ρ π' : Place) (e : Nat × Key × Nat) : Prop :=
  ∃ len t, (a.base n).length < len ∧ Innermost ρ.frame.instance.path len ∧
    e = (n, (ρ.frame.instance.path.drop (a.base n).length).take (len - (a.base n).length), t) ∧
    t < a.nodes ∧ a.entry t = some π'

theorem routeEdge_ext {a a' : AClosed} (h : AExt a a') {n : Nat} (hn : n < a.nodes)
    {ρ π' : Place} {e : Nat × Key × Nat} (r : RouteEdge a n ρ π' e) : RouteEdge a' n ρ π' e := by
  obtain ⟨len, t, h1, h2, h3, h4, h5⟩ := r
  obtain ⟨hb, -, -⟩ := h.old n hn
  obtain ⟨-, he, -⟩ := h.old t h4
  refine ⟨len, t, ?_⟩
  rw [hb, he]
  exact ⟨h1, h2, h3, lt_of_lt_of_le h4 h.nodes, h5⟩

/-- **The edges after a route step**: those before, or the edge it makes. -/
theorem routeStep_edges {a a' : AClosed} {n : Nat} {ρ π' : Place} (hs : RouteStep a n ρ π' a')
    (hn : n < a.nodes) : ∀ e ∈ a'.edges, e ∈ a.edges ∨ RouteEdge a' n ρ π' e := by
  intro e he
  rcases hs with ⟨-, -, rfl⟩ | ⟨len, a1, t, h1, h2, ha1, ht, hte, rfl⟩
  · exact Or.inl he
  · have hb : a1.base n = a.base n := by
      rcases ha1 with e | e
      · rw [e]
      · rw [e]
        simp [cNode, Function.update_of_ne (show n ≠ a.nodes by omega)]
    have hed : a1.edges = a.edges := by rcases ha1 with e | e <;> rw [e]; rfl
    have he' : e ∈ (if (n, (ρ.frame.instance.path.drop (a.base n).length).take
        (len - (a.base n).length), t) ∈ a1.edges then a1.edges else a1.edges ++
        [(n, (ρ.frame.instance.path.drop (a.base n).length).take
        (len - (a.base n).length), t)]) := he
    rw [hed] at he'
    split at he'
    · exact Or.inl he'
    · rcases List.mem_append.mp he' with h | h
      · exact Or.inl h
      · right
        simp only [List.mem_singleton] at h
        subst h
        refine ⟨len, t, ?_⟩
        have hb2 : (cMeet (cEdge a1 (n, (ρ.frame.instance.path.drop (a.base n).length).take
            (len - (a.base n).length), t)) t π').base n = a.base n := hb
        rw [hb2]
        exact ⟨h1, h2, rfl, by simpa [cMeet, cEdge] using ht, by simpa [cMeet, cEdge] using hte⟩

theorem mem_cMeet_cases {a : AClosed} {n m : Nat} {π σ : Place}
    (h : σ ∈ (cMeet a n π).places m) : σ ∈ a.places m ∨ (m = n ∧ σ = π) := by
  by_cases hm : m = n
  · subst hm
    simp only [cMeet, Function.update_self] at h
    split at h
    · exact Or.inl h
    · rcases List.mem_append.mp h with h' | h'
      · exact Or.inl h'
      · simp at h'; exact Or.inr ⟨rfl, h'⟩
  · left; simpa [cMeet, Function.update_of_ne hm] using h

/-- **No place beyond the nodes** (`places` empty there): kept by a route step. -/
def Clean (a : AClosed) : Prop := ∀ m, a.nodes ≤ m → a.places m = []

theorem routeStep_clean {a a' : AClosed} {n : Nat} {ρ π' : Place} (hs : RouteStep a n ρ π' a')
    (hn : n < a.nodes) (hcl : Clean a) : Clean a' := by
  rcases hs with ⟨-, -, rfl⟩ | ⟨len, a1, t, -, -, ha1, ht, -, rfl⟩
  · intro m hm
    have hmn : m ≠ n := by simp [cMeet] at hm; omega
    simp only [cMeet, Function.update_of_ne hmn]
    exact hcl m (by simpa [cMeet] using hm)
  · intro m hm
    have hm1 : a1.nodes ≤ m := by simpa [cMeet, cEdge] using hm
    have hmt : m ≠ t := by omega
    simp only [cMeet, cEdge, Function.update_of_ne hmt]
    rcases ha1 with rfl | e
    · exact hcl m hm1
    · rw [e] at hm1 ⊢
      have hma : m ≠ a.nodes := by simp [cNode] at hm1; omega
      simp only [cNode, Function.update_of_ne hma]
      exact hcl m (by simp [cNode] at hm1; omega)

/-- **The places a route step meets**: the place routed, met in the node read from when its
innermost root is the root of that node (then it is the read), or as the entry of its node. -/
theorem routeStep_new {a a' : AClosed} {n : Nat} {ρ π' : Place} (hs : RouteStep a n ρ π' a') :
    ∀ m σ, σ ∈ a'.places m → σ ∈ a.places m ∨ (σ = π' ∧
      ((m = n ∧ π' = ρ ∧ Innermost ρ.frame.instance.path (a.base n).length) ∨
        (m < a'.nodes ∧ a'.entry m = some π' ∧ ∃ lbl, (n, lbl, m) ∈ a'.edges))) := by
  intro m σ hσ
  rcases hs with ⟨hinn, rfl, rfl⟩ | ⟨len, a1, t, -, -, ha1, ht, hte, rfl⟩
  · rcases mem_cMeet_cases hσ with h | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, hinn⟩⟩
  · rcases mem_cMeet_cases hσ with h | ⟨rfl, rfl⟩
    · left
      have h' : σ ∈ a1.places m := by simpa [cEdge] using h
      rcases ha1 with rfl | e
      · exact h'
      · rw [e] at h'
        by_cases hma : m = a.nodes
        · subst hma; simp [cNode] at h'
        · simpa [cNode, Function.update_of_ne hma] using h'
    · refine Or.inr ⟨rfl, Or.inr ⟨by simpa [cMeet, cEdge] using ht, by simpa [cMeet, cEdge] using hte,
        (ρ.frame.instance.path.drop (a.base n).length).take (len - (a.base n).length), ?_⟩⟩
      show _ ∈ (if _ ∈ a1.edges then a1.edges else _)
      split
      · assumption
      · simp

theorem routeStep_nodes {a a' : AClosed} {n : Nat} {ρ π' : Place} (hs : RouteStep a n ρ π' a') :
    a'.nodes ≤ a.nodes + 1 := by
  rcases hs with ⟨-, -, rfl⟩ | ⟨len, a1, t, -, -, ha1, -, -, rfl⟩
  · show a.nodes ≤ a.nodes + 1
    omega
  · show a1.nodes ≤ a.nodes + 1
    rcases ha1 with e | e
    · rw [e]; omega
    · rw [e]; simp [cNode]

/-- **Every entry of a node is a place met**, in some node. -/
def EntryIn (a : AClosed) : Prop :=
  ∀ n c, n < a.nodes → a.entry n = some c → ∃ m, m < a.nodes ∧ c ∈ a.places m

/-- A closure grown with new nodes that have no entry keeps its entries met. -/
theorem entryIn_ext {a a' : AClosed} (h : EntryIn a) (hae : AExt a a')
    (hnew : ∀ n, a.nodes ≤ n → n < a'.nodes → a'.entry n = none) : EntryIn a' := by
  intro n c hn he
  by_cases hna : n < a.nodes
  · rw [(hae.old n hna).2.1] at he
    obtain ⟨m, hm, hc⟩ := h n c hna he
    exact ⟨m, lt_of_lt_of_le hm hae.nodes, (hae.old m hm).2.2.subset hc⟩
  · rw [hnew n (by omega) hn] at he
    cases he

theorem routeStep_entryIn {a a' : AClosed} {n : Nat} {ρ π' : Place} (hs : RouteStep a n ρ π' a')
    (h : EntryIn a) : EntryIn a' := by
  rcases hs with ⟨-, -, rfl⟩ | ⟨len, a1, t, -, -, ha1, ht, hte, rfl⟩
  · exact entryIn_ext h (aExt_meet a n ρ) (fun k h1 h2 => absurd h2 (by simp [cMeet]; omega))
  · set e := (n, (ρ.frame.instance.path.drop (a.base n).length).take
      (len - (a.base n).length), t)
    have h1 : AExt a a1 := by
      rcases ha1 with e1 | e1
      · rw [e1]; exact AExt.refl a
      · rw [e1]; exact aExt_node a _ _
    have hae : AExt a (cMeet (cEdge a1 e) t π') :=
      h1.trans ((aExt_edge a1 e).trans (aExt_meet _ t π'))
    intro m c hm he
    by_cases hma : m < a.nodes
    · rw [(hae.old m hma).2.1] at he
      obtain ⟨k, hk, hc⟩ := h m c hma he
      exact ⟨k, lt_of_lt_of_le hk hae.nodes, (hae.old k hk).2.2.subset hc⟩
    · have he1 : a1.entry m = some c := by simpa [cMeet, cEdge] using he
      have hm1 : m < a1.nodes := by simpa [cMeet, cEdge] using hm
      rcases ha1 with e1 | e1
      · rw [e1] at hm1; exact absurd hm1 hma
      · have hmn : m = a.nodes := by rw [e1] at hm1; simp [cNode] at hm1; omega
        have hc : c = π' := by
          rw [e1, hmn] at he1; simp [cNode] at he1; exact he1.symm
        subst hc
        exact ⟨t, by simpa [cMeet, cEdge] using ht, mem_cMeet _ _ _⟩

theorem used_ext {a a' : AClosed} (h : AExt a a') {n : Nat} (hn : n < a.nodes) (hu : Used a n) :
    Used a' n := by
  obtain ⟨-, he, hp⟩ := h.old n hn
  rcases hu with hu | hu
  · left
    intro h0
    rw [h0] at hp
    exact hu (List.prefix_nil.mp hp)
  · right
    rw [he]
    exact hu

theorem fin_keep {W W' : eval.query.world.World} (h : KeepsW W W') {c : Nat}
    (hc : W.finished.val[c]? = some true) : W'.finished.val[c]? = some true :=
  h.1 c hc

/-- **The places met by the reads loop** from `a0` to `a'`: each is old, or the canonical place of a
read followed among `reads`, finished, met in `node` as the read itself (its innermost root the root
of `node`) or as the entry of its node. -/
def LoopNew (w : World) (kind : ClosureKind) (reads : List Usize) (ps0 : List Place) (node : Nat)
    (a0 : AClosed) (T' : List Key) (ps' : List Place) (W' : eval.query.world.World)
    (a' : AClosed) : Prop :=
  ∀ n σ, n < a'.nodes → σ ∈ a'.places n → (n < a0.nodes ∧ σ ∈ a0.places n) ∨
    ∃ u ∈ reads, ∃ ρ, ps0[u.val]? = some ρ ∧ Closure.Follows w kind ρ ∧ Done w T' ρ σ ∧
      (∃ c : Nat, ps'[c]? = some σ ∧ W'.finished.val[c]? = some true) ∧
      ((n = node ∧ σ = ρ ∧ Innermost ρ.frame.instance.path (a0.base node).length) ∨
        (a'.entry n = some σ ∧ ∃ lbl, (node, lbl, n) ∈ a'.edges))

theorem loopNew_mono {kind : ClosureKind} {reads reads' : List Usize} {ps0 : List Place}
    {node : Nat} {a0 a' : AClosed} {T T' : List Key} {ps ps' : List Place}
    {W W' : eval.query.world.World} (hr : ∀ u ∈ reads, u ∈ reads') (hT : T <+: T')
    (hp : ps <+: ps') (hk : KeepsW W W') (h : LoopNew w kind reads ps0 node a0 T ps W a') :
    LoopNew w kind reads' ps0 node a0 T' ps' W' a' := by
  intro n σ hn hσ
  rcases h n σ hn hσ with h1 | ⟨u, hu, ρ, h1, h2, h3, ⟨c, hc1, hc2⟩, h5⟩
  · exact Or.inl h1
  · exact Or.inr ⟨u, hr u hu, ρ, h1, h2, done_prefix hT h3,
      ⟨c, getElem?_of_prefix hp hc1, fin_keep hk hc2⟩, h5⟩

/-! ## The bounds -/

/-- The bound of the measure after one read: `follows` (its record: `recF` after `canF`), then
`route` (`rtF`). -/
noncomputable def readF (gE g : Nat → Nat) (D : Finset Place) (x : Nat) : Nat :=
  rtF gE g D (recF g (canF gE D x) + canF gE D x)

/-- The room one read needs at the measure `x`: that of `follows` and of `route`. -/
noncomputable def readRoom (gE g : Nat → Nat) (D : Finset Place) (x : Nat) : Nat :=
  4 * canF gE D (recF g (canF gE D x) + canF gE D x) + recF g (canF gE D x) + 2

end Lemma.Link.QueryClose
