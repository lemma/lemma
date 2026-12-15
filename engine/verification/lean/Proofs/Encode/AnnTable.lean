module
public import Proofs.Encode.AnnOcc
public import Proofs.Encode.Table

/-! The Rust table of annotation nodes that stands for the trees of the entries of the annotations:
a node for every occurrence of a node in a tree, so that no node is a part of two nodes or the root
of two trees (`WfAnnotations`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- The occurrences of the nodes of the trees of a list of entries; the path of an occurrence
begins with the number of its entry. -/
def allOccs (ents : List Ann) : List Occ :=
  ents.zipIdx.flatMap fun q => occs ([q.2], q.1)

theorem mem_allOccs {ents : List Ann} {o : Occ} :
    o ∈ allOccs ents ↔ ∃ (k : ℕ) (t : Ann), ents[k]? = some t ∧ o ∈ occs ([k], t) := by
  simp only [allOccs, List.mem_flatMap, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨t, k, h, ho⟩
    exact ⟨k, t, h, ho⟩
  · rintro ⟨k, t, h, ho⟩
    exact ⟨t, k, h, ho⟩

theorem allOccs_length (ents : List Ann) : ents.length ≤ (allOccs ents).length := by
  unfold allOccs
  rw [List.length_flatMap]
  have h := List.length_le_sum_of_one_le
    (ents.zipIdx.map fun q => (occs ([q.2], q.1)).length) (by
      intro i hi
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hi
      rw [occs_eq]
      simp)
  simpa using h

theorem allOccs_closed {ents : List Ann} {o y : Occ} (ho : o ∈ allOccs ents) (hy : y ∈ o.kids) :
    y ∈ allOccs ents := by
  obtain ⟨k, t, h, ho⟩ := mem_allOccs.mp ho
  exact mem_allOccs.mpr ⟨k, t, h, occs_closed _ _ rfl o ho y hy⟩

theorem allOccs_head {ents : List Ann} {o : Occ} (ho : o ∈ allOccs ents) :
    ∃ (k : ℕ) (s : List ℕ) (t : Ann), o.1 = k :: s ∧ ents[k]? = some t ∧ o ∈ occs ([k], t) := by
  obtain ⟨k, t, h, ho⟩ := mem_allOccs.mp ho
  refine ⟨k, ?_⟩
  rcases occs_path _ _ rfl o ho with rfl | ⟨⟨s, hs⟩, -⟩
  · exact ⟨[], t, rfl, h, ho⟩
  · exact ⟨s, t, hs.symm, h, ho⟩

theorem allOccs_inj {ents : List Ann} {o₁ o₂ : Occ} (h₁ : o₁ ∈ allOccs ents)
    (h₂ : o₂ ∈ allOccs ents) (hp : o₁.1 = o₂.1) : o₁ = o₂ := by
  obtain ⟨k, s, t, hk, he, ho⟩ := allOccs_head h₁
  obtain ⟨k', s', t', hk', he', ho'⟩ := allOccs_head h₂
  have hp' := hp
  rw [hk, hk'] at hp'
  obtain ⟨rfl, -⟩ := List.cons.inj hp'
  rw [he] at he'
  obtain rfl := Option.some.inj he'
  exact occs_inj _ _ rfl o₁ ho o₂ ho' hp

theorem allOccs_named {ents : List Ann} (hN : ∀ t ∈ ents, t.Named) {o : Occ}
    (ho : o ∈ allOccs ents) : o.2.Named := by
  obtain ⟨k, t, h, ho⟩ := mem_allOccs.mp ho
  have key : ∀ (n : ℕ) (x : Occ), sizeOf x.2 = n → x.2.Named → ∀ o ∈ occs x, o.2.Named := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx hn o ho
      rcases mem_occs.mp ho with rfl | ⟨y, hy, hoy⟩
      · exact hn
      · have hy' : y.2.Named := by
          obtain ⟨j, hj, -⟩ := Occ.mem_kids.mp hy
          have hm := List.mem_of_getElem? hj
          obtain ⟨π, a⟩ := x
          cases a with
          | node r l n' t' ps =>
            simp only [Ann.parts] at hm
            cases hn with
            | node _ _ _ _ _ hp => exact hp _ hm
        exact ih _ (hx ▸ Occ.kids_size hy) y rfl hy' o hoy
  exact key _ _ rfl (hN t (List.mem_of_getElem? h)) o ho

/-- The node of an occurrence, given the ids of the nodes of the occurrences. -/
noncomputable def encAnn (g : Occ → Usize) (o : Occ) : ir.annotations.AnnNode :=
  ⟨uz o.2.rank, uz o.2.layer, uz o.2.length, uz o.2.total, vecOf (o.kids.map g)⟩

theorem Occ.kids_length (o : Occ) : o.kids.length = o.2.parts.length := by
  simp [Occ.kids]

theorem Occ.kids_nodup (o : Occ) : o.kids.Nodup := by
  apply List.Nodup.of_map Prod.fst
  have h : (o.kids).map Prod.fst = (o.2.parts.zipIdx.map Prod.snd).map (fun j => o.1 ++ [j]) := by
    simp only [Occ.kids, List.map_map]
    rfl
  rw [h, List.zipIdx_map_snd]
  exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range'

theorem Occ.kids_len_lt (o : Occ) (h : o.2.Named) : o.kids.length < nameLimit := by
  obtain ⟨π, a⟩ := o
  cases a with
  | node r l n t ps =>
    cases h with
    | node _ _ _ _ hc _ => simpa [Occ.kids_length, Ann.parts] using hc

open Classical in
/-- The table of annotation nodes that stands for the trees of a list of entries. -/
theorem exists_annNodes (hpl : Platform64) (ents : List Ann) (hN : ∀ t ∈ ents, t.Named)
    (hfit : (allOccs ents).length < nameLimit) :
    ∃ (nodes : List ir.annotations.AnnNode) (g : ℕ → Usize), nodes.length < nameLimit ∧
      (∀ i n, nodes[i]? = some n → ∀ j ∈ ids n.parts, j < i) ∧
      (∀ k t, ents[k]? = some t → AnnTreeRep nodes (g k).val t ∧ (g k).val < nodes.length) ∧
      ∀ ks : List ℕ, ks.Nodup → (∀ k ∈ ks, k < ents.length) →
        ((nodes.flatMap fun n => ids n.parts) ++ ks.map fun k => (g k).val).Nodup := by
  obtain ⟨es, idx, hnd, hlen0, hmem, hget, hix, hord⟩ := exists_table Occ.kids (fun o => sizeOf o.2)
    (fun o y hy => Occ.kids_size hy) (allOccs ents) (fun o ho y hy => allOccs_closed ho hy)
  have hlen : es.length < nameLimit := lt_of_le_of_lt hlen0 hfit
  let gOcc : Occ → Usize := fun p => uz (idx p)
  let nodes : List ir.annotations.AnnNode := es.map (encAnn gOcc)
  let g : ℕ → Usize := fun k => (ents[k]?.map fun t => gOcc ([k], t)).getD (uz 0)
  have hidx : ∀ p ∈ es, idx p < es.length := fun p hp => (hget p hp).1
  have hgval : ∀ p ∈ es, (gOcc p).val = idx p := fun p hp =>
    uz_val (lt_trans (hidx p hp) hlen)
  have hnamed : ∀ o ∈ es, o.2.Named := fun o ho => allOccs_named hN ((hmem o).mp ho)
  have hnode : ∀ i (hi : i < es.length), nodes[i]? = some (encAnn gOcc es[i]) := by
    intro i hi
    simp [nodes, hi]
  have hord' : ∀ i (hi : i < es.length), ∀ p ∈ es[i].kids, p ∈ es ∧ idx p < i := by
    intro i hi p hp
    have hm : es[i] ∈ es := List.getElem_mem hi
    have := hord es[i] hm p hp
    rw [hix i hi] at this
    exact ⟨(hmem p).mpr (allOccs_closed ((hmem _).mp hm) hp), this⟩
  have hkl : ∀ o ∈ es, (o.kids.map gOcc).length ≤ Usize.max := by
    intro o ho
    exact length_le_max (by simpa using Occ.kids_len_lt o (hnamed o ho))
  have hkids : ∀ o ∈ es, ∀ y ∈ o.kids, y ∈ es := fun o ho y hy =>
    (hmem y).mpr (allOccs_closed ((hmem o).mp ho) hy)
  have hids : ∀ o ∈ es, ids (encAnn gOcc o).parts = o.kids.map (fun y => idx y) := by
    intro o ho
    unfold ids
    show ((vecOf (o.kids.map gOcc)).val).map _ = _
    rw [vecOf_val_le (hkl o ho), List.map_map]
    exact List.map_congr_left fun y hy => hgval y (hkids o ho y hy)
  have hR : ∀ i (hi : i < es.length), AnnTreeRep nodes i es[i].2 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hm0 : es[i] ∈ es := List.getElem_mem hi
      have hn := hnamed _ hm0
      have hk := hord' i hi
      have hnd' := hnode i hi
      have hids' := hids _ hm0
      have hkm := hkids _ hm0
      obtain ⟨π, a, hx⟩ : ∃ π a, es[i] = (π, a) := ⟨es[i].1, es[i].2, rfl⟩
      rw [hx] at hn hk hnd' hids' hkm hm0 ⊢
      obtain ⟨r, l, n', t', ps⟩ := a
      cases hn with
      | node hr hl hn' ht hc hp =>
        refine AnnTreeRep.node hnd' ⟨uz_val_word hpl hr, hr⟩ ⟨uz_val_word hpl hl, hl⟩ ⟨uz_val_word hpl hn', hn'⟩
          ⟨uz_val_word hpl ht, ht⟩ ?_
        rw [hids']
        have hsn : ((Occ.kids (π, Ann.node r l n' t' ps)).map Prod.snd) = ps :=
          Occ.kids_map_snd (π, Ann.node r l n' t' ps)
        have := forall₂_enc (R := fun (a : ℕ) (c : Occ) => AnnTreeRep nodes a c.2)
          (f := fun y => idx y) (l := Occ.kids (π, Ann.node r l n' t' ps)) (by
            intro y hy
            obtain ⟨hym, hlt⟩ := hk y hy
            have h2 := ih (idx y) hlt (hidx y hym)
            rwa [(hget y hym).2] at h2)
        rw [← List.forall₂_map_right_iff, hsn] at this
        exact this
  refine ⟨nodes, g, by simpa [nodes] using hlen, ?_, ?_, ?_⟩
  · intro i n hn j hj
    have hi : i < es.length := by
      by_contra hcon
      have : nodes[i]? = none := by simp [nodes]; omega
      rw [this] at hn; exact absurd hn (by simp)
    rw [hnode i hi] at hn
    cases hn
    rw [hids _ (List.getElem_mem hi)] at hj
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj
    exact (hord' i hi y hy).2
  · intro k t hk
    have hm : ([k], t) ∈ es := (hmem _).mpr (mem_allOccs.mpr ⟨k, t, hk, occs_self _⟩)
    have hgk : g k = gOcc ([k], t) := by simp [g, hk]
    rw [hgk, hgval _ hm]
    have h2 := hR (idx ([k], t)) (hidx _ hm)
    rw [(hget _ hm).2] at h2
    exact ⟨h2, by simpa [nodes] using hidx _ hm⟩
  · intro ks hks hkl'
    have hinj : ∀ x ∈ es, ∀ y ∈ es, idx x = idx y → x = y := by
      intro x hx y hy h
      obtain ⟨hx1, hx2⟩ := hget x hx
      obtain ⟨hy1, hy2⟩ := hget y hy
      rw [← hx2, ← hy2]
      simp [h]
    have hroot : ∀ k t, ents[k]? = some t → ([k], t) ∈ es ∧ g k = gOcc ([k], t) := by
      intro k t hk
      exact ⟨(hmem _).mpr (mem_allOccs.mpr ⟨k, t, hk, occs_self _⟩), by simp [g, hk]⟩
    have hA : nodes.flatMap (fun n => ids n.parts) = es.flatMap (fun o => o.kids.map idx) := by
      show (es.map (encAnn gOcc)).flatMap _ = _
      rw [List.flatMap_map]
      exact List.flatMap_congr (fun o ho => hids o ho)
    rw [hA, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun o ho => ?_, ?_⟩
      · exact List.Nodup.map_on (fun x hx y hy hxy =>
          hinj x (hkids o ho x hx) y (hkids o ho y hy) hxy) (Occ.kids_nodup o)
      · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hne => ?_) (hnd : List.Pairwise (· ≠ ·) es)
        intro x h1 h2
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
        obtain ⟨z, hz, hyz⟩ := List.mem_map.mp h2
        have hyz' := hinj z (hkids b hb z hz) y (hkids a ha y hy) hyz
        subst hyz'
        obtain ⟨j, hj⟩ := Occ.kids_path hy
        obtain ⟨j', hj'⟩ := Occ.kids_path hz
        have := (List.append_inj' (hj.symm.trans hj') (by simp)).1
        exact hne (allOccs_inj ((hmem a).mp ha) ((hmem b).mp hb) this)
    · refine List.Nodup.map_on (fun k hk k' hk' h => ?_) hks
      obtain ⟨t, ht⟩ : ∃ t, ents[k]? = some t := ⟨ents[k]'(hkl' k hk), List.getElem?_eq_getElem _⟩
      obtain ⟨t', ht'⟩ : ∃ t, ents[k']? = some t := ⟨ents[k']'(hkl' k' hk'), List.getElem?_eq_getElem _⟩
      obtain ⟨hm, hg⟩ := hroot k t ht
      obtain ⟨hm', hg'⟩ := hroot k' t' ht'
      rw [hg, hg', hgval _ hm, hgval _ hm'] at h
      have := hinj _ hm _ hm' h
      exact (List.cons.inj (Prod.mk.inj this).1).1
    · intro a ha b hb hab
      obtain ⟨o, ho, ha'⟩ := List.mem_flatMap.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
      obtain ⟨t, ht⟩ : ∃ t, ents[k]? = some t := ⟨ents[k]'(hkl' k hk), List.getElem?_eq_getElem _⟩
      obtain ⟨hm, hg⟩ := hroot k t ht
      rw [hg, hgval _ hm] at hab
      have hyy := hinj _ (hkids o ho y hy) _ hm hab
      obtain ⟨j, hj⟩ := Occ.kids_path hy
      obtain ⟨k₀, s, t₀, hk₀, -, -⟩ := allOccs_head ((hmem o).mp ho)
      have h1 : y.1 = [k] := by rw [hyy]
      rw [hj, hk₀] at h1
      have := congrArg List.length h1
      simp at this

end Lemma.Link.Encode
