module
public import Proofs.Query.RustCloseInv

/-! Part C10a of goal 5, run 5: **how the closure grows and what goes on the work list.**

- `AExt a a'`: the closure `a'` extends `a`: the kind kept, the nodes of `a` kept with their roots
  and entries and their places as a prefix, the edges and the `given`s as a prefix. Each step of the
  machine (`cMeet`, `cNode`, `cEdge`, a `given` added) is one.
- `WorkMet ps work work' a a'`: the work list grows by the pairs `xs`, one per place met: each pair
  is a place of its node in `a'`, every place of `a'` is one of `a` or the place of a pair of `xs`,
  and the places met grow by `|xs|`. This is what `meet` does (`workMet_meet`), and it composes
  (`workMet_trans`). It gives the invariant of the loop of `close` that every place met is on the
  work list or visited. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Ir Lemma.Ir.Closure Lemma.Ir.Demand Lemma.Link.QueryWorld

/-- **The closure `a'` extends `a`.** -/
structure AExt (a a' : AClosed) : Prop where
  kind : a'.kind = a.kind
  nodes : a.nodes ≤ a'.nodes
  old : ∀ n, n < a.nodes → a'.base n = a.base n ∧ a'.entry n = a.entry n ∧
    a.places n <+: a'.places n
  edges : a.edges <+: a'.edges
  givens : a.givens <+: a'.givens

theorem AExt.refl (a : AClosed) : AExt a a :=
  ⟨rfl, le_rfl, fun _ _ => ⟨rfl, rfl, List.prefix_refl _⟩, List.prefix_refl _, List.prefix_refl _⟩

theorem AExt.trans {a b c : AClosed} (h1 : AExt a b) (h2 : AExt b c) : AExt a c := by
  refine ⟨h2.kind.trans h1.kind, h1.nodes.trans h2.nodes, fun n hn => ?_, h1.edges.trans h2.edges,
    h1.givens.trans h2.givens⟩
  obtain ⟨b1, e1, p1⟩ := h1.old n hn
  obtain ⟨b2, e2, p2⟩ := h2.old n (lt_of_lt_of_le hn h1.nodes)
  exact ⟨b2.trans b1, e2.trans e1, p1.trans p2⟩

theorem aExt_meet (a : AClosed) (n : Nat) (π : Place) : AExt a (cMeet a n π) := by
  refine ⟨rfl, le_rfl, fun m _ => ⟨rfl, rfl, ?_⟩, List.prefix_refl _, List.prefix_refl _⟩
  by_cases hm : m = n
  · subst hm
    simp only [cMeet, Function.update_self]
    split
    · exact List.prefix_refl _
    · exact List.prefix_append _ _
  · simp [cMeet, Function.update_of_ne hm]

theorem aExt_node (a : AClosed) (B : Key) (en : Option Place) : AExt a (cNode a B en) := by
  refine ⟨rfl, by simp [cNode], fun m hm => ?_, List.prefix_refl _, List.prefix_refl _⟩
  have hne : m ≠ a.nodes := by omega
  simp [cNode, Function.update_of_ne hne]

theorem aExt_edge (a : AClosed) (e : Nat × Key × Nat) : AExt a (cEdge a e) := by
  refine ⟨rfl, le_rfl, fun _ _ => ⟨rfl, rfl, List.prefix_refl _⟩, ?_, List.prefix_refl _⟩
  simp only [cEdge]
  split
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

theorem aExt_given (a : AClosed) (gs : List AGiven) : AExt a { a with givens := a.givens ++ gs } :=
  ⟨rfl, le_rfl, fun _ _ => ⟨rfl, rfl, List.prefix_refl _⟩, List.prefix_refl _,
    List.prefix_append _ _⟩

/-- **What goes on the work list**: the pairs `xs`, one per place met. -/
def WorkMet (ps : List Place) (work work' : List (Usize × Usize)) (a a' : AClosed) : Prop :=
  ∃ xs, work' = work ++ xs ∧ pcount a' = pcount a + xs.length ∧
    (∀ x ∈ xs, x.1.val < a'.nodes ∧ ∃ π, ps[x.2.val]? = some π ∧ π ∈ a'.places x.1.val) ∧
    (∀ n π, n < a'.nodes → π ∈ a'.places n → (n < a.nodes ∧ π ∈ a.places n) ∨
      ∃ x ∈ xs, x.1.val = n ∧ ps[x.2.val]? = some π)

theorem workMet_refl (ps : List Place) (work : List (Usize × Usize)) (a : AClosed) :
    WorkMet ps work work a a :=
  ⟨[], by simp, by simp, by simp, fun n π hn hπ => Or.inl ⟨hn, hπ⟩⟩

theorem workMet_ps_mono {ps ps' : List Place} (hp : ps <+: ps') {work work' : List (Usize × Usize)}
    {a a' : AClosed} (h : WorkMet ps work work' a a') : WorkMet ps' work work' a a' := by
  obtain ⟨xs, h1, h2, h3, h4⟩ := h
  refine ⟨xs, h1, h2, fun x hx => ?_, fun n π hn hπ => ?_⟩
  · obtain ⟨hl, π, hπ, hm⟩ := h3 x hx
    exact ⟨hl, π, getElem?_of_prefix hp hπ, hm⟩
  · rcases h4 n π hn hπ with h | ⟨x, hx, e, hx2⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, hx, e, getElem?_of_prefix hp hx2⟩

theorem workMet_trans {ps : List Place} {w0 w1 w2 : List (Usize × Usize)} {a0 a1 a2 : AClosed}
    (h1 : WorkMet ps w0 w1 a0 a1) (h2 : WorkMet ps w1 w2 a1 a2) (he : AExt a1 a2) :
    WorkMet ps w0 w2 a0 a2 := by
  obtain ⟨xs, e1, p1, f1, b1⟩ := h1
  obtain ⟨ys, e2, p2, f2, b2⟩ := h2
  refine ⟨xs ++ ys, by rw [e2, e1, List.append_assoc], by rw [p2, p1]; simp; omega,
    fun x hx => ?_, fun n π hn hπ => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨hl, π, hπ, hm⟩ := f1 x hx
      exact ⟨lt_of_lt_of_le hl he.nodes, π, hπ, (he.old _ hl).2.2.subset hm⟩
    · exact f2 x hx
  · rcases b2 n π hn hπ with ⟨hn1, hπ1⟩ | ⟨x, hx, e, hx2⟩
    · rcases b1 n π hn1 hπ1 with h | ⟨x, hx, e, hx2⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_append_left _ hx, e, hx2⟩
    · exact Or.inr ⟨x, List.mem_append_right _ hx, e, hx2⟩

theorem workMet_meet {ps : List Place} {work work' : List (Usize × Usize)} {a : AClosed}
    {node c : Usize} {π : Place} (hn : node.val < a.nodes) (hc : ps[c.val]? = some π)
    (h : work' = (if π ∈ a.places node.val then work else work ++ [(node, c)])) :
    WorkMet ps work work' a (cMeet a node.val π) := by
  have hpl : ∀ m σ, σ ∈ (cMeet a node.val π).places m → σ ∈ a.places m ∨ (m = node.val ∧ σ = π) := by
    intro m σ hσ
    by_cases hm : m = node.val
    · subst hm
      simp only [cMeet, Function.update_self] at hσ
      split at hσ
      · exact Or.inl hσ
      · rcases List.mem_append.mp hσ with h' | h'
        · exact Or.inl h'
        · simp at h'; exact Or.inr ⟨rfl, h'⟩
    · left; simpa [cMeet, Function.update_of_ne hm] using hσ
  have hin : π ∈ (cMeet a node.val π).places node.val := by
    simp only [cMeet, Function.update_self]
    split
    · assumption
    · simp
  by_cases hm : π ∈ a.places node.val
  · simp only [hm, ↓reduceIte] at h
    refine ⟨[], by simp [h], by rw [pcount_meet a hn]; simp [hm], by simp, fun m σ hm' hσ => ?_⟩
    rcases hpl m σ hσ with h' | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hm', h'⟩
    · exact Or.inl ⟨hm', hm⟩
  · simp only [hm, ↓reduceIte] at h
    refine ⟨[(node, c)], h, by rw [pcount_meet a hn]; simp [hm], fun x hx => ?_,
      fun m σ hm' hσ => ?_⟩
    · simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨hn, π, hc, hin⟩
    · rcases hpl m σ hσ with h' | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hm', h'⟩
      · exact Or.inr ⟨(node, c), by simp, rfl, hc⟩

theorem workMet_node (ps : List Place) (work : List (Usize × Usize)) (a : AClosed) (B : Key)
    (en : Option Place) : WorkMet ps work work a (cNode a B en) := by
  refine ⟨[], by simp, by rw [pcount_node]; simp, by simp, fun n π hn hπ => Or.inl ?_⟩
  by_cases hna : n = a.nodes
  · subst hna; simp [cNode] at hπ
  · have hn' : n < a.nodes := by simp [cNode] at hn; omega
    exact ⟨hn', by simpa [cNode, Function.update_of_ne hna] using hπ⟩

theorem workMet_edge (ps : List Place) (work : List (Usize × Usize)) (a : AClosed)
    (e : Nat × Key × Nat) : WorkMet ps work work a (cEdge a e) :=
  ⟨[], by simp, by rw [pcount_edge]; simp, by simp, fun n π hn hπ => Or.inl ⟨hn, hπ⟩⟩

end Lemma.Link.QueryClose
