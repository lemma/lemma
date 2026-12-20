module
public import Proofs.Plan.OccRep
public import Proofs.Plan.TypingMachineCount
public import Proofs.Common

/-! The trees of the evidence are trees: a tree of the table of annotations has no more nodes than
the table (`WfAnnotations`: a node is a part of at most one node). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The node `k` is in the tree of the node `i` of the table: `i` or a part of a node in it. -/
inductive AnnBelow (nodes : List ir.annotations.AnnNode) (i : Nat) : Nat → Prop where
  | refl : AnnBelow nodes i i
  | snoc {p k : Nat} {n : ir.annotations.AnnNode} (hp : AnnBelow nodes i p)
      (hn : nodes[p]? = some n) (hk : k ∈ ids n.parts) : AnnBelow nodes i k

/-- A node that is a part of two nodes is a part of one node only. -/
theorem annParent_unique {nodes : List ir.annotations.AnnNode}
    (hnd : (nodes.flatMap fun n => ids n.parts).Nodup) {p q k : Nat}
    {n m : ir.annotations.AnnNode} (hp : nodes[p]? = some n) (hq : nodes[q]? = some m)
    (hkp : k ∈ ids n.parts) (hkq : k ∈ ids m.parts) : p = q := by
  by_contra hne
  rw [List.nodup_flatMap] at hnd
  obtain ⟨-, hpw⟩ := hnd
  rw [List.pairwise_iff_getElem] at hpw
  have hp' := List.getElem?_eq_some_iff.mp hp
  have hq' := List.getElem?_eq_some_iff.mp hq
  obtain ⟨hpl, hpe⟩ := hp'
  obtain ⟨hql, hqe⟩ := hq'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hpw p q hpl hql h
    exact List.disjoint_left.mp this (by rw [hpe]; exact hkp) (by rw [hqe]; exact hkq)
  · have := hpw q p hql hpl h
    exact List.disjoint_left.mp this (by rw [hqe]; exact hkq) (by rw [hpe]; exact hkp)

/-- The parts of a node are distinct. -/
theorem annParts_nodup {nodes : List ir.annotations.AnnNode}
    (hnd : (nodes.flatMap fun n => ids n.parts).Nodup) {p : Nat} {n : ir.annotations.AnnNode}
    (hp : nodes[p]? = some n) : (ids n.parts).Nodup := by
  rw [List.nodup_flatMap] at hnd
  exact hnd.1 n (List.mem_of_getElem? hp)

theorem AnnBelow.le {nodes : List ir.annotations.AnnNode} {i k : Nat}
    (hlt : ∀ i n, nodes[i]? = some n → ∀ j ∈ ids n.parts, j < i) (h : AnnBelow nodes i k) :
    k ≤ i := by
  induction h with
  | refl => exact le_rfl
  | snoc hp hn hk ih => have := hlt _ _ hn _ hk; omega

/-- Two trees of the table that share a node are one in the other. -/
theorem AnnBelow.nested {nodes : List ir.annotations.AnnNode}
    (hnd : (nodes.flatMap fun n => ids n.parts).Nodup) {i j k : Nat} (hi : AnnBelow nodes i k)
    (hj : AnnBelow nodes j k) : AnnBelow nodes i j ∨ AnnBelow nodes j i := by
  induction hi generalizing j with
  | refl => exact Or.inr hj
  | snoc hp hn hk ih =>
    cases hj with
    | refl => exact Or.inl (AnnBelow.snoc hp hn hk)
    | snoc hp' hn' hk' =>
      have := annParent_unique hnd hn hn' hk hk'
      subst this
      exact ih hp'


open Classical in
/-- The nodes of the tree of the node `i`. -/
noncomputable def annSet (nodes : List ir.annotations.AnnNode) (i : Nat) : Finset Nat :=
  (Finset.range nodes.length).filter fun k => AnnBelow nodes i k

theorem AnnBelow.head {nodes : List ir.annotations.AnnNode} {i k : Nat}
    {n : ir.annotations.AnnNode} (hn : nodes[i]? = some n) :
    AnnBelow nodes i k ↔ k = i ∨ ∃ j ∈ ids n.parts, AnnBelow nodes j k := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @snoc p k' m hp hm hk ih =>
      rcases ih with rfl | ⟨j, hj, hjp⟩
      · rw [hn] at hm
        cases hm
        exact Or.inr ⟨k', hk, AnnBelow.refl⟩
      · exact Or.inr ⟨j, hj, AnnBelow.snoc hjp hm hk⟩
  · rintro (rfl | ⟨j, hj, hjk⟩)
    · exact AnnBelow.refl
    · have hij : AnnBelow nodes i j := AnnBelow.snoc AnnBelow.refl hn hj
      clear hj
      induction hjk with
      | refl => exact hij
      | snoc hp hm hk ih => exact AnnBelow.snoc ih hm hk

theorem annSet_head {nodes : List ir.annotations.AnnNode} {i : Nat} {n : ir.annotations.AnnNode}
    (hn : nodes[i]? = some n) :
    annSet nodes i = insert i ((ids n.parts).toFinset.biUnion (annSet nodes)) := by
  classical
  have hi : i < nodes.length := (List.getElem?_eq_some_iff.mp hn).1
  ext k
  simp only [annSet, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_biUnion,
    List.mem_toFinset]
  rw [AnnBelow.head hn]
  constructor
  · rintro ⟨hk, rfl | ⟨j, hj, hjk⟩⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, hj, hk, hjk⟩
  · rintro (rfl | ⟨j, hj, hk, hjk⟩)
    · exact ⟨hi, Or.inl rfl⟩
    · exact ⟨hk, Or.inr ⟨j, hj, hjk⟩⟩

theorem annSet_card {nodes : List ir.annotations.AnnNode}
    (hlt : ∀ i n, nodes[i]? = some n → ∀ j ∈ ids n.parts, j < i)
    (hnd : (nodes.flatMap fun n => ids n.parts).Nodup) :
    ∀ (i : Nat) (a : Ann), AnnTreeRep nodes i a → a.size = (annSet nodes i).card := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro a h
    obtain ⟨n, hn, -, -, hp⟩ := AnnTreeRep.node_of h
    obtain ⟨r, l, ps⟩ := a
    have hps : List.Forall₂ (AnnTreeRep nodes) (ids n.parts) ps := by simpa [Ann.parts] using hp
    have hsum : ∀ (L : List Nat) (qs : List Ann), List.Forall₂ (AnnTreeRep nodes) L qs →
        (∀ j ∈ L, j < i) → (qs.map Ann.size).sum = (L.map fun j => (annSet nodes j).card).sum := by
      intro L qs hq
      induction hq with
      | nil => intro _; simp
      | @cons j q L' qs' hh _ ihq =>
        intro hlt'
        simp only [List.map_cons, List.sum_cons]
        rw [ih j (hlt' j (by simp)) q hh, ihq (fun x hx => hlt' x (by simp [hx]))]
    have hlt_parts : ∀ j ∈ ids n.parts, j < i := hlt i n hn
    have hnodup := annParts_nodup hnd hn
    rw [Lemma.Ir.Typing.Ann.size_node, hsum _ _ hps hlt_parts, annSet_head hn]
    have hnot : i ∉ (ids n.parts).toFinset.biUnion (annSet nodes) := by
      intro hmem
      simp only [Finset.mem_biUnion, List.mem_toFinset, annSet, Finset.mem_filter] at hmem
      obtain ⟨j, hj, -, hb⟩ := hmem
      have := hb.le hlt
      have := hlt_parts j hj
      omega
    rw [Finset.card_insert_of_notMem hnot, Finset.card_biUnion]
    · rw [List.sum_toFinset _ hnodup]
      omega
    · intro j hj j' hj' hne
      simp only [List.coe_toFinset, Set.mem_ofPred_eq] at hj hj'
      rw [Function.onFun, Finset.disjoint_left]
      intro k hk hk'
      simp only [annSet, Finset.mem_filter] at hk hk'
      rcases AnnBelow.nested hnd hk.2 hk'.2 with hjj | hjj
      · cases hjj with
        | refl => exact hne rfl
        | snoc hq hq' hq'' =>
          have := annParent_unique hnd hq' hn hq'' hj'
          subst this
          have := hq.le hlt
          have := hlt_parts j hj
          omega
      · cases hjj with
        | refl => exact hne rfl
        | snoc hq hq' hq'' =>
          have := annParent_unique hnd hq' hn hq'' hj
          subst this
          have := hq.le hlt
          have := hlt_parts j' hj'
          omega

/-- A tree of the table of annotations has no more nodes than the table. -/
theorem AnnTreeRep.size_le {ra : ir.annotations.Annotations} (hw : WfAnnotations ra) {i : Nat}
    {a : Ann} (h : AnnTreeRep ra.nodes.val i a) : a.size ≤ ra.nodes.val.length := by
  classical
  obtain ⟨hlt, -, -, hnd, -⟩ := hw
  have hnd' : (ra.nodes.val.flatMap fun n => ids n.parts).Nodup := by
    have := hnd
    simp only [List.append_assoc] at this
    exact (List.nodup_append.mp this).1
  rw [annSet_card hlt hnd' i a h]
  calc (annSet ra.nodes.val i).card ≤ (Finset.range ra.nodes.val.length).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = _ := Finset.card_range _

/-- The tree of an annotation of the Rust that the machine has room for is below the limit of the
nodes. -/
theorem AnnRefRep.size_lt {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    (hR : DataRoom rp ra) (hw : WfAnnotations ra)
    {a : plan.AnnRef} {x : Ann} (h : AnnRefRep ra a x) : x.size < nodeLimit := by
  cases a with
  | Default =>
    have : x = default := h
    subst this
    have := nodeLimit_large
    simp [default, Lemma.Ir.Typing.Ann.size_node]
    omega
  | Node i =>
    have := AnnTreeRep.size_le hw h
    have := hw.2.2.2.2
    unfold DataRoom at hR
    exact lt_nodeLimit (by unfold nameLimit; omega) (by omega)

end Lemma.Link
