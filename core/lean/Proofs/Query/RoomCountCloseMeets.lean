module
public import Proofs.Query.RoomCountCloseRoom
public import Proofs.Query.RoomCountEntRoots

/-! Layer 9 of the room (route B), lc-run-22: **the places met, the work list and the `given`s of a
closure against `meets`** (`machine.rs`, `close`; `Room.meets = Dc + entMax * Dc`).

A place met in a node has the root of the node as its innermost root (`Met`), so its node is node 0
(a place below no root), the class node of its root, or a node entered at an entry of the region of
its root. The planner gives a place `1 + entMax` nodes: node 0 or the class node, and one node per
entry of its region (`entR`, at most `entMax` for a root met).

- `pcount_le_meets`: the places met are at most `meets`, when the places met lie in a set of at most
  `Dc` places and the entries of the nodes of each root `R` lie in a set `Ent R` of at most `entMax`
  places (the region G14 of the entries of a region), and node 0 alone has the empty root
  (`NodeBases`).
- `work_le_meets`: a work list without duplicates (RD's loop invariant `WorkNodup`) has at most
  `pcount` pairs, so at most `meets`.
- `givens_le_meets`: one `given` per visited pair (RD's loop invariant `GivensOne`) gives at most
  `pcount` `given`s, so at most `meets`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.RoomCount

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Room Lemma.Ir.Closure Lemma.Link.QueryTable
  Lemma.Link.QueryWorld Lemma.Link.QueryClose Lemma.Ir.Demand

section Meets

variable {nodes : List ir.program.Node} {vals : List eval.request.ReqVal} {heap : eval.heap.Heap}
  {ps : List Place} {M : eval.query.machine.Machine} {a : AClosed}

/-- **The roots of the nodes** (RD's invariant of the machine): node 0 has the empty root, every
other node a nonempty one (`node_of` panics on an entry below no root; `class_node` returns node 0
for the empty root). -/
def NodeBases (a : AClosed) : Prop :=
  a.base 0 = [] ∧ ∀ n, n ≠ 0 → n < a.nodes → a.base n ≠ []

/-- **The work list has no duplicates** (RD's loop invariant: `meet` pushes a pair only when it adds
the place to the node). -/
def WorkNodup (M : eval.query.machine.Machine) : Prop := M.work.val.Nodup

/-- **One `given` per visited pair** (RD's loop invariant: `visit_given` runs once per pair taken
from the work list, and a pair is pushed once): the pairs of the `given`s have no duplicates, and
each is a place met in its node. -/
def GivensOne (a : AClosed) : Prop :=
  (a.givens.map fun g => (g.node, g.place)).Nodup ∧
    ∀ g ∈ a.givens, g.node < a.nodes ∧ g.place ∈ a.places g.node

/-- The entries a place may meet: those of the nodes of its innermost root. -/
noncomputable def entsOf (Ent : Key → Finset Place) (σ : Place) : Finset Place :=
  ((Place.path σ).inits.toFinset.filter fun R => Innermost (Place.path σ) R.length).biUnion Ent

theorem entsOf_card (Ent : Key → Finset Place) (m : Nat) (hEnt : ∀ R, (Ent R).card ≤ m)
    (σ : Place) : (entsOf Ent σ).card ≤ m := by
  unfold entsOf
  set S := (Place.path σ).inits.toFinset.filter fun R => Innermost (Place.path σ) R.length
  have hS : S.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun R hR R' hR' => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hR
    obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp hR'
    have p1 := (List.mem_inits _ _).mp (List.mem_toFinset.mp h1)
    have p2 := (List.mem_inits _ _).mp (List.mem_toFinset.mp h1')
    exact List.prefix_of_prefix_length_le p1 p2 (innermost_unique h2 h2').le |>.eq_of_length
      (innermost_unique h2 h2')
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ m fun R _ => hEnt R).trans ?_
  simp only [smul_eq_mul]
  nlinarith

/-- **The places met are at most `meets`**: the pair (node, place) is fixed by the place and the
entry of the node (the root of the node is the innermost root of the place, node 0 alone has the
empty root: `node_eq`), and a place has node 0 or the class node and one node per entry of its
region. -/
theorem pcount_le_meets (h : MachRep vals heap ps M a) (hw : WfHeap nodes heap) (hnd : ps.Nodup)
    {P : Program} {A : Annotations} {N : Nat} {D : Finset Place} (hDc : D.card ≤ Dc P A N)
    (hD : ∀ n σ, n < a.nodes → σ ∈ a.places n →
      σ ∈ D ∧ Innermost (Place.path σ) (a.base n).length ∧ a.base n <+: Place.path σ)
    (Ent : Key → Finset Place) (hEnt : ∀ R, (Ent R).card ≤ entMax P A N)
    (hen : ∀ n c, n < a.nodes → a.entry n = some c → c ∈ Ent (a.base n))
    (hB : NodeBases a) : pcount a ≤ meets P A N := by
  have hcard : pcount a = (metPairs a).card := by
    unfold pcount metPairs
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun n hn => ?_
    exact (List.toFinset_card_of_nodup (places_nodup h hnd (Finset.mem_range.mp hn))).symm
  set f : ((_ : Nat) × Place) → Place × Option Place := fun x => (x.2, a.entry x.1) with hf
  have hinj : Set.InjOn f (metPairs a) := by
    rintro ⟨n, σ⟩ hx ⟨n', σ'⟩ hy he
    simp only [metPairs, Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio,
      Finset.mem_coe, List.mem_toFinset] at hx hy
    simp only [hf, Prod.mk.injEq] at he
    obtain ⟨rfl, hen'⟩ := he
    obtain ⟨-, hi, hp⟩ := hD n σ hx.1 hx.2
    obtain ⟨-, hi', hp'⟩ := hD n' σ hy.1 hy.2
    have hl := innermost_unique hi hi'
    have hb : a.base n = a.base n' :=
      (List.prefix_of_prefix_length_le hp hp' hl.le).eq_of_length hl
    have hz : (n = 0) ↔ (n' = 0) := by
      constructor
      · intro h0
        subst h0
        by_contra hn'
        exact hB.2 n' hn' hy.1 (hb ▸ hB.1)
      · intro h0
        subst h0
        by_contra hn
        exact hB.2 n hn hx.1 (hb.symm ▸ hB.1)
    have := node_eq h hw hnd hx.1 hy.1 hb hen' hz
    subst this
    rfl
  set S : Finset (Place × Option Place) :=
    D.biUnion fun σ => (insert none ((entsOf Ent σ).image some)).image fun e => (σ, e)
  have hsub : (metPairs a).image f ⊆ S := by
    intro y hy
    obtain ⟨⟨n, σ⟩, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [metPairs, Finset.mem_sigma, Finset.mem_range, List.mem_toFinset] at hx
    obtain ⟨hσD, hi, hp⟩ := hD n σ hx.1 hx.2
    refine Finset.mem_biUnion.mpr ⟨σ, hσD, Finset.mem_image.mpr ⟨a.entry n, ?_, rfl⟩⟩
    cases hc : a.entry n with
    | none => exact Finset.mem_insert_self _ _
    | some c =>
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, ?_, rfl⟩)
      refine Finset.mem_biUnion.mpr ⟨a.base n, Finset.mem_filter.mpr ⟨?_, hi⟩, hen n c hx.1 hc⟩
      exact List.mem_toFinset.mpr ((List.mem_inits _ _).mpr hp)
  have hS : S.card ≤ D.card * (1 + entMax P A N) := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (1 + entMax P A N) fun σ _ => ?_).trans (by simp)
    refine Finset.card_image_le.trans ((Finset.card_insert_le _ _).trans ?_)
    have := (Finset.card_image_le (s := entsOf Ent σ) (f := some)).trans
      (entsOf_card Ent _ hEnt σ)
    omega
  rw [hcard, ← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card hsub).trans (hS.trans ?_)
  unfold meets
  have := Nat.mul_le_mul_right (1 + entMax P A N) hDc
  nlinarith

/-- **The work list is at most the places met**: each pair of it is a place met in its node
(`MachRep.work`), the pairs have no duplicates (`WorkNodup`) and the table has none (`ps.Nodup`). -/
theorem work_le_pcount (h : MachRep vals heap ps M a) (hnd : ps.Nodup) (hW : WorkNodup M) :
    M.work.val.length ≤ pcount a := by
  have hcard : pcount a = (metPairs a).card := by
    unfold pcount metPairs
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun n hn => ?_
    exact (List.toFinset_card_of_nodup (places_nodup h hnd (Finset.mem_range.mp hn))).symm
  have hpair : ∀ q ∈ M.work.val, ∃ σ, ps[q.2.val]? = some σ ∧ q.1.val < a.nodes ∧
      σ ∈ a.places q.1.val := by
    intro q hq
    obtain ⟨s, xs, hs, hxs, hx⟩ := h.work q hq
    have hlt : q.1.val < a.nodes := by
      rw [← h.out.placesLen]
      exact (List.getElem?_eq_some_iff.mp hs).1
    obtain ⟨xs', hxs', hids⟩ := h.out.places q.1.val s hs
    have hxe : xs' = xs := idSetRep_same hxs' hxs
    subst hxe
    obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
    have hf := List.Forall₂.length_eq hids
    have hi' : i < (a.places q.1.val).length := hf ▸ hi
    have := List.forall₂_iff_get.mp hids
    refine ⟨(a.places q.1.val)[i], ?_, hlt, List.getElem_mem hi'⟩
    have h2 := this.2 i hi hi'
    simp only [List.get_eq_getElem] at h2
    rw [← hxi]
    exact h2
  let g : (Usize × Usize) → Option ((_ : Nat) × Place) := fun q =>
    (ps[q.2.val]?).map fun σ => ⟨q.1.val, σ⟩
  have hinj : Set.InjOn g {q | q ∈ M.work.val} := by
    intro q hq q' hq' he
    obtain ⟨σ, hσ, -, -⟩ := hpair q hq
    obtain ⟨σ', hσ', -, -⟩ := hpair q' hq'
    simp only [g, hσ, hσ', Option.map_some, Option.some.injEq, Sigma.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    have h2' : σ = σ' := eq_of_heq h2
    subst h2'
    have hi : q.2.val = q'.2.val := by
      obtain ⟨hl1, e1⟩ := List.getElem?_eq_some_iff.mp hσ
      obtain ⟨hl2, e2⟩ := List.getElem?_eq_some_iff.mp hσ'
      exact (List.Nodup.getElem_inj_iff hnd).mp (e1.trans e2.symm)
    exact Prod.ext (UScalar.eq_of_val_eq h1) (UScalar.eq_of_val_eq hi)
  have hlen : M.work.val.length = (M.work.val.toFinset.image g).card := by
    rw [Finset.card_image_of_injOn (fun q hq q' hq' => hinj (List.mem_toFinset.mp hq)
      (List.mem_toFinset.mp hq')), List.toFinset_card_of_nodup hW]
  rw [hlen, hcard, ← Finset.card_image_of_injective (metPairs a) (Option.some_injective _)]
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨σ, hσ, hlt, hmem⟩ := hpair q (List.mem_toFinset.mp hq)
  simp only [g, hσ, Option.map_some]
  refine Finset.mem_image_of_mem some ?_
  simp only [metPairs, Finset.mem_sigma, Finset.mem_range, List.mem_toFinset]
  exact ⟨hlt, hmem⟩

/-- **The `given`s are at most the places met**, one per visited pair (`GivensOne`). -/
theorem givens_le_pcount (h : MachRep vals heap ps M a) (hnd : ps.Nodup) (hG : GivensOne a) :
    M.out.givens.val.length ≤ pcount a := by
  have hcard : pcount a = (metPairs a).card := by
    unfold pcount metPairs
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun n hn => ?_
    exact (List.toFinset_card_of_nodup (places_nodup h hnd (Finset.mem_range.mp hn))).symm
  rw [h.out.givens.length_eq, ← List.length_map (fun g : AGiven => (g.node, g.place)),
    ← List.toFinset_card_of_nodup hG.1, hcard]
  let e : Nat × Place → (_ : Nat) × Place := fun x => ⟨x.1, x.2⟩
  have he : Function.Injective e := by
    rintro ⟨n, σ⟩ ⟨n', σ'⟩ h
    simp only [e, Sigma.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [heq_eq_eq] at h2
    rw [h2]
  rw [← Finset.card_image_of_injective _ he]
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  obtain ⟨h1, h2⟩ := hG.2 g hg
  simp only [e, metPairs, Finset.mem_sigma, Finset.mem_range, List.mem_toFinset]
  exact ⟨h1, h2⟩

/-- **`work ≤ meets`** from `WorkNodup` and the premises of `pcount_le_meets`. -/
theorem work_le_meets (h : MachRep vals heap ps M a) (hw : WfHeap nodes heap) (hnd : ps.Nodup)
    (hW : WorkNodup M) {P : Program} {A : Annotations} {N : Nat} {D : Finset Place}
    (hDc : D.card ≤ Dc P A N)
    (hD : ∀ n σ, n < a.nodes → σ ∈ a.places n →
      σ ∈ D ∧ Innermost (Place.path σ) (a.base n).length ∧ a.base n <+: Place.path σ)
    (Ent : Key → Finset Place) (hEnt : ∀ R, (Ent R).card ≤ entMax P A N)
    (hen : ∀ n c, n < a.nodes → a.entry n = some c → c ∈ Ent (a.base n))
    (hB : NodeBases a) : M.work.val.length ≤ meets P A N :=
  (work_le_pcount h hnd hW).trans (pcount_le_meets h hw hnd hDc hD Ent hEnt hen hB)

/-- **`givens ≤ meets`** from `GivensOne` and the premises of `pcount_le_meets`. -/
theorem givens_le_meets (h : MachRep vals heap ps M a) (hw : WfHeap nodes heap) (hnd : ps.Nodup)
    (hG : GivensOne a) {P : Program} {A : Annotations} {N : Nat} {D : Finset Place}
    (hDc : D.card ≤ Dc P A N)
    (hD : ∀ n σ, n < a.nodes → σ ∈ a.places n →
      σ ∈ D ∧ Innermost (Place.path σ) (a.base n).length ∧ a.base n <+: Place.path σ)
    (Ent : Key → Finset Place) (hEnt : ∀ R, (Ent R).card ≤ entMax P A N)
    (hen : ∀ n c, n < a.nodes → a.entry n = some c → c ∈ Ent (a.base n))
    (hB : NodeBases a) : M.out.givens.val.length ≤ meets P A N :=
  (givens_le_pcount h hnd hG).trans (pcount_le_meets h hw hnd hDc hD Ent hEnt hen hB)

/-- **A place and the entry of its node fix the node**: the root of the node is the innermost root
of the place, and node 0 alone has the empty root (`node_eq`). -/
theorem node_of_place_entry (h : MachRep vals heap ps M a) (hw : WfHeap nodes heap)
    (hnd : ps.Nodup)
    (hD : ∀ n σ, n < a.nodes → σ ∈ a.places n →
      Innermost (Place.path σ) (a.base n).length ∧ a.base n <+: Place.path σ)
    (hB : NodeBases a) {n n' : Nat} {σ : Place} (hn : n < a.nodes) (hn' : n' < a.nodes)
    (hσ : σ ∈ a.places n) (hσ' : σ ∈ a.places n') (he : a.entry n = a.entry n') : n = n' := by
  obtain ⟨hi, hp⟩ := hD n σ hn hσ
  obtain ⟨hi', hp'⟩ := hD n' σ hn' hσ'
  have hl := innermost_unique hi hi'
  have hb : a.base n = a.base n' :=
    (List.prefix_of_prefix_length_le hp hp' hl.le).eq_of_length hl
  have hz : (n = 0) ↔ (n' = 0) := by
    constructor
    · intro h0
      subst h0
      by_contra h1
      exact hB.2 n' h1 hn' (hb ▸ hB.1)
    · intro h0
      subst h0
      by_contra h1
      exact hB.2 n h1 hn (hb.symm ▸ hB.1)
  exact node_eq h hw hnd hn hn' hb he hz

/-- A place below no root meets no entry, when no entry has the empty root. -/
theorem entsOf_rootless (Ent : Key → Finset Place) (hE0 : Ent [] = ∅) {σ : Place}
    (h0 : Innermost (Place.path σ) 0) : entsOf Ent σ = ∅ := by
  unfold entsOf
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨R, hR, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨-, hi⟩ := Finset.mem_filter.mp hR
  have hl := innermost_unique hi h0
  rw [List.length_eq_zero_iff.mp hl, hE0] at hx
  exact Finset.notMem_empty x hx

/-- **The nodes of a place**: at most one plus the entries it may meet. -/
theorem fiber_card_le (h : MachRep vals heap ps M a) (hw : WfHeap nodes heap) (hnd : ps.Nodup)
    (hD : ∀ n σ, n < a.nodes → σ ∈ a.places n →
      Innermost (Place.path σ) (a.base n).length ∧ a.base n <+: Place.path σ)
    (Ent : Key → Finset Place)
    (hen : ∀ n c, n < a.nodes → a.entry n = some c → c ∈ Ent (a.base n))
    (hB : NodeBases a) (σ : Place) :
    ((metPairs a).filter fun x => x.2 = σ).card ≤ 1 + (entsOf Ent σ).card := by
  set F := (metPairs a).filter fun x => x.2 = σ
  have hmem : ∀ x ∈ F, x.1 < a.nodes ∧ σ ∈ a.places x.1 := by
    rintro ⟨n, σ1⟩ hx
    simp only [F, metPairs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
      List.mem_toFinset] at hx
    obtain ⟨⟨h1, h2⟩, rfl⟩ := hx
    exact ⟨h1, h2⟩
  have hinj : Set.InjOn (fun x : (_ : Nat) × Place => a.entry x.1) F := by
    rintro ⟨n, σ1⟩ hx ⟨n', σ2⟩ hy he
    have e1 : σ1 = σ := (Finset.mem_filter.mp hx).2
    have e2 : σ2 = σ := (Finset.mem_filter.mp hy).2
    subst e1 e2
    obtain ⟨h1, h2⟩ := hmem _ hx
    obtain ⟨h1', h2'⟩ := hmem _ hy
    have := node_of_place_entry h hw hnd hD hB h1 h1' h2 h2' he
    subst this
    rfl
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card (t := insert none ((entsOf Ent σ).image some)) ?_).trans ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h1, h2⟩ := hmem x hx
    cases hc : a.entry x.1 with
    | none => exact Finset.mem_insert_self _ _
    | some c =>
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, ?_, rfl⟩)
      obtain ⟨hi, hp⟩ := hD x.1 σ h1 h2
      refine Finset.mem_biUnion.mpr ⟨a.base x.1, Finset.mem_filter.mpr ⟨?_, hi⟩, hen _ c h1 hc⟩
      exact List.mem_toFinset.mpr ((List.mem_inits _ _).mpr hp)
  · refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_image_le (s := entsOf Ent σ) (f := some)
    omega

/-- **Where the edges of a closure come from** (RD's invariant of `close`): an edge of `route`,
fixed by the node, a place met in it and the index of a read of its record (`Er`); a class edge of
`global_reads` (`Cls`); or the edge of the entry of the closure (`e0`). -/
def EdgeOrigin (a : AClosed) (nR : Place → Nat) (Er : Nat → Place → Nat → Nat × Key × Nat)
    (Cls : Finset (Nat × Key × Nat)) (e0 : Nat × Key × Nat) : Prop :=
  ∀ e ∈ a.edges, (∃ n σ i, n < a.nodes ∧ σ ∈ a.places n ∧ i < nR σ ∧ e = Er n σ i) ∨
    e ∈ Cls ∨ e = e0

/-- **`edges ≤ edgesC`**: an edge is a read of a place met in a node, a class edge or the entry's.
A place below no root is met in node 0 alone, a place of a region in at most `1 + entMax` nodes;
the reads of the places together are at most `SumRR`, of the places of regions at most
`Cm * rrSum` (LCN's read counts `hR0`, `hRr`); the class edges at most `Sw`. -/
theorem edges_le_edgesC (h : MachRep vals heap ps M a) (hw : WfHeap nodes heap)
    (hnd : ps.Nodup) {P : Program} {A : Annotations} {N : Nat} {D : Finset Place}
    (hD : ∀ n σ, n < a.nodes → σ ∈ a.places n →
      σ ∈ D ∧ Innermost (Place.path σ) (a.base n).length ∧ a.base n <+: Place.path σ)
    (Ent : Key → Finset Place) (hEnt : ∀ R, (Ent R).card ≤ entMax P A N) (hE0 : Ent [] = ∅)
    (hen : ∀ n c, n < a.nodes → a.entry n = some c → c ∈ Ent (a.base n))
    (hB : NodeBases a) (nR : Place → Nat)
    (hR0 : ∑ σ ∈ D, nR σ ≤ SumRR P A N)
    (hRr : ∑ σ ∈ D.filter (fun σ => ¬ Innermost (Place.path σ) 0), nR σ ≤ Cm * rrSum P A N)
    (Er : Nat → Place → Nat → Nat × Key × Nat) (Cls : Finset (Nat × Key × Nat))
    (hCls : Cls.card ≤ Sw P A N) (e0 : Nat × Key × Nat) (hO : EdgeOrigin a nR Er Cls e0)
    (hnd' : a.edges.Nodup) : M.out.edges.val.length ≤ edgesC P A N := by
  have hD' : ∀ n σ, n < a.nodes → σ ∈ a.places n →
      Innermost (Place.path σ) (a.base n).length ∧ a.base n <+: Place.path σ :=
    fun n σ hn hσ => (hD n σ hn hσ).2
  set T : Finset (Nat × Key × Nat) :=
    ((metPairs a).sigma fun x => Finset.range (nR x.2)).image fun y => Er y.1.1 y.1.2 y.2
  have hlen : M.out.edges.val.length = a.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd', h.out.edges.length_eq]
  have hsub : a.edges.toFinset ⊆ T ∪ Cls ∪ {e0} := by
    intro e he
    rcases hO e (List.mem_toFinset.mp he) with ⟨n, σ, i, hn, hσ, hi, rfl⟩ | hc | rfl
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨⟨n, σ⟩, i⟩, Finset.mem_sigma.mpr ⟨?_, Finset.mem_range.mpr hi⟩, rfl⟩))
      simp only [metPairs, Finset.mem_sigma, Finset.mem_range, List.mem_toFinset]
      exact ⟨hn, hσ⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hc)
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hT : T.card ≤ ∑ x ∈ metPairs a, nR x.2 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_sigma]
    simp
  have hmaps : ∀ x ∈ metPairs a, x.2 ∈ D := by
    rintro ⟨n, σ⟩ hx
    simp only [metPairs, Finset.mem_sigma, Finset.mem_range, List.mem_toFinset] at hx
    exact (hD n σ hx.1 hx.2).1
  have hfib : ∑ x ∈ metPairs a, nR x.2 ≤
      ∑ σ ∈ D, (1 + if Innermost (Place.path σ) 0 then 0 else entMax P A N) * nR σ := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun σ _ => ?_
    have e1 : ∑ x ∈ (metPairs a).filter (fun x => x.2 = σ), nR x.2 =
        ((metPairs a).filter fun x => x.2 = σ).card * nR σ := by
      rw [Finset.card_eq_sum_ones, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2, one_mul]
    rw [e1]
    refine Nat.mul_le_mul_right _ ((fiber_card_le h hw hnd hD' Ent hen hB σ).trans ?_)
    by_cases h0 : Innermost (Place.path σ) 0
    · rw [entsOf_rootless Ent hE0 h0]
      simp [h0]
    · simp only [h0, ↓reduceIte]
      exact Nat.add_le_add_left (entsOf_card Ent _ hEnt σ) _
  have hsplit : ∑ σ ∈ D, (1 + if Innermost (Place.path σ) 0 then 0 else entMax P A N) * nR σ =
      ∑ σ ∈ D, nR σ +
        entMax P A N * ∑ σ ∈ D.filter (fun σ => ¬ Innermost (Place.path σ) 0), nR σ := by
    rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> ring
  rw [hlen]
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  have hmul := Nat.mul_le_mul_left (entMax P A N) hRr
  have := hT.trans (hfib.trans (le_of_eq hsplit))
  simp only [Finset.card_singleton, edgesC]
  omega

end Meets

end Lemma.Link.RoomCount
