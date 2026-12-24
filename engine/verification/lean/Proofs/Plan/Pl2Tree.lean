module
public import Proofs.PlanRoom
public import Specification.Link.Plan
public import Proofs.Plan.OccAnn
public import Proofs.Plan.OccSize

/-! The trees of annotations are trees: a tree of the table has no more nodes than the table. A walk
over an annotation tree that pushes the parts of the node it pops has a stack that is a partition of
the tree, so that its length is at most the number of nodes of the tree. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

mutual
/-- The number of nodes of a tree of annotations. -/
def annSize : Ann → Nat
  | .node _ _ ps => 1 + annSizes ps
/-- The number of nodes of a list of trees. -/
def annSizes : List Ann → Nat
  | [] => 0
  | p :: ps => annSize p + annSizes ps
end

theorem annSizes_eq (ps : List Ann) : annSizes ps = (ps.map annSize).sum := by
  induction ps with
  | nil => simp [annSizes]
  | cons p ps ih => simp [annSizes, ih]

theorem annSize_eq (a : Ann) : annSize a = 1 + (a.parts.map annSize).sum := by
  cases a with
  | node r l ps => simp [annSize, Ann.parts, annSizes_eq]

theorem annSize_pos (a : Ann) : 1 ≤ annSize a := by
  rw [annSize_eq]; omega

/-- A part is a part of one node only: the table is of trees. -/
theorem parts_unique {ra : ir.annotations.Annotations} (h : TreeAnnotations ra) {k1 k2 j : Nat}
    {n1 n2 : ir.annotations.AnnNode} (h1 : ra.nodes.val[k1]? = some n1)
    (h2 : ra.nodes.val[k2]? = some n2) (hj1 : j ∈ ids n1.parts) (hj2 : j ∈ ids n2.parts) :
    k1 = k2 := by
  obtain ⟨-, -, -, hnd, -⟩ := h
  have hf := (hnd.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))
  rw [List.nodup_flatMap] at hf
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := (List.pairwise_iff_getElem.mp hf.2) k1 k2 (List.getElem?_eq_some_iff.mp h1).1
      (List.getElem?_eq_some_iff.mp h2).1 hlt
    have e1 := List.getElem?_eq_some_iff.mp h1
    have e2 := List.getElem?_eq_some_iff.mp h2
    rw [e1.2, e2.2] at this
    exact this hj1 hj2
  · have := (List.pairwise_iff_getElem.mp hf.2) k2 k1 (List.getElem?_eq_some_iff.mp h2).1
      (List.getElem?_eq_some_iff.mp h1).1 hlt
    have e1 := List.getElem?_eq_some_iff.mp h1
    have e2 := List.getElem?_eq_some_iff.mp h2
    rw [e1.2, e2.2] at this
    exact this hj2 hj1

/-- The parts of a list of trees, with the node ids of the roots: the nodes that they have, no node
twice, each below `i`, each a root or a part of a node of the list. -/
theorem forest_ids {ra : ir.annotations.Annotations} (hw : TreeAnnotations ra) (i : Nat)
    (ih : ∀ j, j < i → ∀ a, AnnTreeRep ra.nodes.val j a → ∃ L : List Nat, L.Nodup ∧
      L.length = annSize a ∧ (∀ x ∈ L, x ≤ j) ∧ j ∈ L ∧
      ∀ x ∈ L, x ≠ j → ∃ k ∈ L, ∃ n, ra.nodes.val[k]? = some n ∧ x ∈ ids n.parts)
    (hpi : ∀ n, ra.nodes.val[i]? = some n → ∀ x ∈ ids n.parts, x < i) :
    ∀ (cs : List Nat) (ps : List Ann), List.Forall₂ (AnnTreeRep ra.nodes.val) cs ps →
      (∃ n, ra.nodes.val[i]? = some n ∧ ∀ c ∈ cs, c ∈ ids n.parts) → cs.Nodup →
      ∃ L : List Nat, L.Nodup ∧ L.length = annSizes ps ∧ (∀ x ∈ L, x < i) ∧ (∀ c ∈ cs, c ∈ L) ∧
        ∀ x ∈ L, x ∈ cs ∨ ∃ k ∈ L, ∃ n, ra.nodes.val[k]? = some n ∧ x ∈ ids n.parts := by
  intro cs ps hF
  induction hF with
  | nil =>
    intro _ _
    exact ⟨[], List.nodup_nil, rfl, by simp, by simp, by simp⟩
  | @cons c p cs' ps' hc hrest ihr =>
    intro ⟨n, hn, hcs⟩ hnd
    obtain ⟨hnd1, hnd2⟩ := List.nodup_cons.mp hnd
    obtain ⟨L', hL'nd, hL'len, hL'lt, hL'cs, hL'par⟩ :=
      ihr ⟨n, hn, fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')⟩ hnd2
    have hcn : c ∈ ids n.parts := hcs c (List.mem_cons_self ..)
    have hci : c < i := hpi n hn c hcn
    obtain ⟨Lc, hLcnd, hLclen, hLcle, hcLc, hLcpar⟩ := ih c hci p hc
    -- the two lists are disjoint
    have hdisj : ∀ m x, i - x = m → x ∈ Lc → x ∈ L' → False := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro x hm hx1 hx2
        by_cases hxc : x = c
        · subst hxc
          rcases hL'par x hx2 with hxcs | ⟨k2, hk2, n2, hn2, hxk2⟩
          · exact hnd1 hxcs
          · have := parts_unique hw hn hn2 hcn hxk2
            have := hL'lt k2 hk2
            omega
        · obtain ⟨k1, hk1, n1, hn1, hxk1⟩ := hLcpar x hx1 hxc
          rcases hL'par x hx2 with hxcs | ⟨k2, hk2, n2, hn2, hxk2⟩
          · have := parts_unique hw hn hn1 (hcs x (List.mem_cons_of_mem _ hxcs)) hxk1
            have := hLcle k1 hk1
            omega
          · have hk : k1 = k2 := parts_unique hw hn1 hn2 hxk1 hxk2
            subst hk
            have hlt : x < k1 := (hw.1 k1 n1 hn1) x hxk1
            have hk1i : k1 < i := by have := hLcle k1 hk1; omega
            exact ihm (i - k1) (by omega) k1 rfl hk1 hk2
    refine ⟨Lc ++ L', ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hLcnd, hL'nd, fun x hx1 y hy hxy => hdisj _ x rfl hx1 (hxy ▸ hy)⟩
    · simp [hLclen, hL'len, annSizes]
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · have := hLcle x h; omega
      · exact hL'lt x h
    · intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | h
      · exact List.mem_append_left _ hcLc
      · exact List.mem_append_right _ (hL'cs c' h)
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · by_cases hxc : x = c
        · exact Or.inl (hxc ▸ List.mem_cons_self ..)
        · obtain ⟨k, hk, n', hn', hxk⟩ := hLcpar x h hxc
          exact Or.inr ⟨k, List.mem_append_left _ hk, n', hn', hxk⟩
      · rcases hL'par x h with h1 | ⟨k, hk, n', hn', hxk⟩
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr ⟨k, List.mem_append_right _ hk, n', hn', hxk⟩

/-- A tree of the table has distinct nodes, so its size is at most the number of its root. -/
theorem tree_ids {ra : ir.annotations.Annotations} (hw : TreeAnnotations ra) :
    ∀ (i : Nat) (a : Ann), AnnTreeRep ra.nodes.val i a → ∃ L : List Nat, L.Nodup ∧
      L.length = annSize a ∧ (∀ x ∈ L, x ≤ i) ∧ i ∈ L ∧
      ∀ x ∈ L, x ≠ i → ∃ k ∈ L, ∃ n, ra.nodes.val[k]? = some n ∧ x ∈ ids n.parts := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro a ha
    obtain ⟨n, hn, -, -, hp⟩ := AnnTreeRep.node_of ha
    have hpi : ∀ n', ra.nodes.val[i]? = some n' → ∀ x ∈ ids n'.parts, x < i :=
      fun n' hn' => hw.1 i n' hn'
    have hnd : (ids n.parts).Nodup := by
      obtain ⟨-, -, -, hnd, -⟩ := hw
      have hf := (hnd.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))
      rw [List.nodup_flatMap] at hf
      have := hf.1 n (by
        have := List.getElem?_eq_some_iff.mp hn
        rw [← this.2]; exact List.getElem_mem this.1)
      simpa [ids] using this
    obtain ⟨L, hLnd, hLlen, hLlt, -, hLpar⟩ :=
      forest_ids hw i ih hpi (ids n.parts) a.parts hp ⟨n, hn, fun c hc => hc⟩ hnd
    have hnotin : i ∉ L := fun h => by have := hLlt i h; omega
    refine ⟨i :: L, List.nodup_cons.mpr ⟨hnotin, hLnd⟩, ?_, ?_, List.mem_cons_self .., ?_⟩
    · rw [annSize_eq, List.length_cons, hLlen, annSizes_eq]; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact Nat.le_refl _
      · have := hLlt x h; omega
    · intro x hx hxi
      rcases List.mem_cons.mp hx with h | h
      · exact absurd h hxi
      · rcases hLpar x h with h1 | ⟨k, hk, n', hn', hxk⟩
        · exact ⟨i, List.mem_cons_self .., n, hn, h1⟩
        · exact ⟨k, List.mem_cons_of_mem _ hk, n', hn', hxk⟩

/-- The tree of a node has at most as many nodes as the table. -/
theorem annSize_le {ra : ir.annotations.Annotations} (hw : TreeAnnotations ra) {i : Nat} {a : Ann}
    (h : AnnTreeRep ra.nodes.val i a) : annSize a ≤ ra.nodes.val.length := by
  obtain ⟨L, hnd, hlen, hle, -, -⟩ := tree_ids hw i a h
  obtain ⟨n, hn, -⟩ := AnnTreeRep.node_of h
  have hi : i < ra.nodes.val.length := (List.getElem?_eq_some_iff.mp hn).1
  have hsub : L ⊆ List.range (i + 1) := fun x hx => by
    simp only [List.mem_range]; have := hle x hx; omega
  have := List.Nodup.length_le_of_subset hnd hsub
  simp at this
  omega

namespace Cap

mutual
theorem cap_annSize_eq_size : (a : Ann) → annSize a = a.size
  | .node r l ps => by
    rw [annSize, Ann.size, List.attach_map_val (l := ps) (f := Ann.size), cap_annSizes_eq ps]
theorem cap_annSizes_eq : (ps : List Ann) → annSizes ps = (ps.map Ann.size).sum
  | [] => rfl
  | p :: ps => by
    simp only [annSizes, cap_annSize_eq_size p, cap_annSizes_eq ps, List.map_cons, List.sum_cons]
end

end Cap

theorem annSize_ref_lt {ra : ir.annotations.Annotations} {a : plan.AnnRef}
    {xa : Ann} (h : AnnRefRep ra a xa) : annSize xa < nodeLimit := by
  rw [Cap.cap_annSize_eq_size]
  exact h.size_lt

end Lemma.Link
