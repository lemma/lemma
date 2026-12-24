module
public import Proofs.Encode.AnnTable
public import Proofs.Plan.ReportsAnnAll
public import Proofs.Common

/-! The Rust annotations that stand for the annotations of a program (`AnnRep`): an entry for
every spot of the program, whose root is the node of the tree of the spot. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- The spots of the members of a program: the definition and the label. -/
def memberSpots (P : Program) : List (ℕ × ℕ) :=
  P.definitions.zipIdx.flatMap fun p => p.1.members.map fun m => (p.2, m.label)

/-- The spots of the units of a program: the definition, the measure and the unit. -/
def sizeSpots (P : Program) : List (ℕ × ℕ × ℕ) :=
  P.definitions.zipIdx.flatMap fun p =>
    p.1.tables.flatMap fun t => t.rows.map fun r => (p.2, t.measure, r.name)

theorem mem_memberSpots {P : Program} {d l : ℕ} :
    (d, l) ∈ memberSpots P ↔
      ∃ (D : Definition) (m : MemberDecl), P.definitions[d]? = some D ∧ m ∈ D.members ∧
        m.label = l := by
  simp only [memberSpots, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨D, d'⟩, hz, m, hm, rfl, rfl⟩
    exact ⟨D, m, List.mem_zipIdx_iff_getElem?.mp hz, hm, rfl⟩
  · rintro ⟨D, m, hD, hm, rfl⟩
    exact ⟨⟨D, d⟩, List.mem_zipIdx_iff_getElem?.mpr hD, m, hm, rfl, rfl⟩

theorem mem_sizeSpots {P : Program} {d m u : ℕ} :
    (d, m, u) ∈ sizeSpots P ↔
      ∃ (D : Definition) (t : Table) (r : UnitRow), P.definitions[d]? = some D ∧ t ∈ D.tables ∧
        r ∈ t.rows ∧ t.measure = m ∧ r.name = u := by
  simp only [sizeSpots, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨D, d'⟩, hz, t, ht, r, hr, rfl, rfl, rfl⟩
    exact ⟨D, t, r, List.mem_zipIdx_iff_getElem?.mp hz, ht, hr, rfl, rfl⟩
  · rintro ⟨D, t, r, hD, ht, hr, rfl, rfl⟩
    exact ⟨⟨D, d⟩, List.mem_zipIdx_iff_getElem?.mpr hD, t, ht, r, hr, rfl, rfl, rfl⟩

theorem memberSpots_length (P : Program) : (memberSpots P).length = P.memberCount := by
  conv_rhs => rw [Program.memberCount, ← List.zipIdx_map_fst 0 P.definitions, List.map_map]
  simp [memberSpots, Function.comp_def]

theorem sizeSpots_length (P : Program) : (sizeSpots P).length = P.rowCount := by
  conv_rhs => rw [Program.rowCount, ← List.zipIdx_map_fst 0 P.definitions, List.map_map]
  simp [sizeSpots, Function.comp_def]

/-- The trees of the spots of a program. -/
def spotTrees (P : Program) (A : Annotations) : List Ann :=
  (memberSpots P).map (fun s => A.member s.1 s.2) ++
    (sizeSpots P).map (fun s => A.size s.1 s.2.1 s.2.2)

theorem occs_length : ∀ (n : ℕ) (x : Occ), sizeOf x.2 = n → (occs x).length = x.2.size := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    rw [occs_eq, List.length_cons, List.length_flatMap]
    obtain ⟨π, a⟩ := x
    cases a with
    | node r l ps =>
      rw [Lemma.Ir.Typing.Ann.size_node]
      have h : (Occ.kids (π, Ann.node r l ps)).map (fun y => (occs y).length) =
          ps.map Ann.size := by
        have hsn : (Occ.kids (π, Ann.node r l ps)).map Prod.snd = ps :=
          Occ.kids_map_snd (π, Ann.node r l ps)
        have h1 : (Occ.kids (π, Ann.node r l ps)).map (fun y => (occs y).length) =
            (Occ.kids (π, Ann.node r l ps)).map (Ann.size ∘ Prod.snd) :=
          List.map_congr_left fun y hy => ih _ (hx ▸ Occ.kids_size hy) y rfl
        rw [h1, ← List.map_map, hsn]
      rw [h]
      omega

theorem sum_flatMap' {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  rw [List.flatMap_def, List.sum_flatten, List.map_map]
  rfl

theorem allOccs_length_eq (ents : List Ann) : (allOccs ents).length = (ents.map Ann.size).sum := by
  unfold allOccs
  rw [List.length_flatMap]
  have : (ents.zipIdx.map fun q => (occs ([q.2], q.1)).length) =
      ents.zipIdx.map (fun q => q.1.size) := by
    refine List.map_congr_left fun q hq => ?_
    exact occs_length _ _ rfl
  rw [this]
  have h2 : (ents.zipIdx.map fun q => q.1.size) = (ents.zipIdx.map Prod.fst).map Ann.size := by
    rw [List.map_map]
    rfl
  rw [h2, List.zipIdx_map_fst]

theorem spotNodes_eq (P : Program) (A : Annotations) :
    Annotations.spotNodes P A = ((spotTrees P A).map Ann.size).sum := by
  have hM : (((memberSpots P).map fun s => A.member s.1 s.2).map Ann.size).sum =
      (P.definitions.zipIdx.map fun p =>
        (p.1.members.map fun m => (A.member p.2 m.label).size).sum).sum := by
    simp only [memberSpots, List.map_map, List.map_flatMap]
    rw [sum_flatMap']
    simp [Function.comp_def]
  have hS : (((sizeSpots P).map fun s => A.size s.1 s.2.1 s.2.2).map Ann.size).sum =
      (P.definitions.zipIdx.map fun p =>
        (p.1.tables.map fun t => (t.rows.map fun r => (A.size p.2 t.measure r.name).size).sum).sum).sum := by
    simp only [sizeSpots, List.map_map, List.map_flatMap]
    rw [sum_flatMap']
    simp [sum_flatMap', Function.comp_def]
  unfold Annotations.spotNodes spotTrees
  rw [List.map_append, List.sum_append, hM, hS, ← List.sum_map_add]

/-- The Rust table of annotations fits. -/
theorem annFit_of {P : Program} {A : Annotations} (h : Annotations.Fits P A) :
    (allOccs (spotTrees P A)).length < nameLimit := by
  rw [allOccs_length_eq, ← spotNodes_eq]
  exact lt_of_lt_of_le h.2.1 (Nat.min_le_left _ _)

theorem find_mem_map {α β : Type} (ss : List α) (mk : α → β) (p : β → Bool) (s0 : α)
    (hs0 : s0 ∈ ss) (hp : p (mk s0) = true) :
    ∃ s ∈ ss, (ss.map mk).find? p = some (mk s) ∧ p (mk s) = true := by
  rw [List.find?_map]
  have hsome : (ss.find? (p ∘ mk)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨s0, hs0, hp⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨s, List.mem_of_find?_eq_some hs, by rw [hs]; rfl, ?_⟩
  simpa using List.find?_some hs

theorem spotTrees_member {P : Program} {A : Annotations} {j : ℕ} {s : ℕ × ℕ}
    (h : (memberSpots P)[j]? = some s) : (spotTrees P A)[j]? = some (A.member s.1 s.2) := by
  have hj : j < (memberSpots P).length := (List.getElem?_eq_some_iff.mp h).1
  rw [spotTrees, List.getElem?_append_left (by simpa using hj)]
  simp [h]

theorem spotTrees_size {P : Program} {A : Annotations} {j : ℕ} {s : ℕ × ℕ × ℕ}
    (h : (sizeSpots P)[j]? = some s) :
    (spotTrees P A)[(memberSpots P).length + j]? = some (A.size s.1 s.2.1 s.2.2) := by
  rw [spotTrees, List.getElem?_append_right (by simp)]
  simp [h]

/-- The annotations of a program are the annotations of Rust data. -/
theorem exists_annotations (P : Program) (A : Annotations) (hN : P.Named) (hC : P.Counted)
    (hA : Annotations.Fits P A) :
    ∃ ra : ir.annotations.Annotations, AnnRep ra P A ∧ TreeAnnotations ra ∧ AnnAtSpots ra P ∧
      ra.nodes.val.length ≤ Annotations.spotNodes P A ∧ ra.members.val.length ≤ P.memberCount ∧
      ra.sizes.val.length ≤ P.rowCount ∧ ra.unit_ranks.val.length ≤ P.rowCount := by
  have hfit := annFit_of hA
  have hdefs : ∀ d D, P.definitions[d]? = some D → d < nameLimit ∧ D ∈ P.definitions := by
    intro d D hD
    refine ⟨lt_trans (List.getElem?_eq_some_iff.mp hD).1 hC.1, List.mem_of_getElem? hD⟩
  have hmS : ∀ s ∈ memberSpots P, s.1 < nameLimit ∧ s.2 < nameLimit := by
    rintro ⟨d, l⟩ hs
    obtain ⟨D, m, hD, hm, rfl⟩ := mem_memberSpots.mp hs
    obtain ⟨h1, h2⟩ := hdefs d D hD
    exact ⟨h1, (hN.2.2.1 D h2).1 m hm |>.1⟩
  have hsS : ∀ s ∈ sizeSpots P, s.1 < nameLimit ∧ s.2.1 < nameLimit ∧ s.2.2 < nameLimit := by
    rintro ⟨d, m, u⟩ hs
    obtain ⟨D, t, r, hD, ht, hr, rfl, rfl⟩ := mem_sizeSpots.mp hs
    obtain ⟨h1, h2⟩ := hdefs d D hD
    obtain ⟨h3, h4⟩ := (hN.2.2.1 D h2).2.2 t ht
    exact ⟨h1, h3, h4 r hr⟩
  have hroots : ∀ tr ∈ spotTrees P A, tr.Named := by
    intro tr htr
    rcases List.mem_append.mp htr with h | h
    · obtain ⟨⟨d, l⟩, hs, rfl⟩ := List.mem_map.mp h
      obtain ⟨D, m, hD, hm, rfl⟩ := mem_memberSpots.mp hs
      exact (hA.1 d D hD).1 m hm
    · obtain ⟨⟨d, m, u⟩, hs, rfl⟩ := List.mem_map.mp h
      obtain ⟨D, t, r, hD, ht, hr, rfl, rfl⟩ := mem_sizeSpots.mp hs
      exact ((hA.1 d D hD).2 t ht r hr).1
  obtain ⟨nodes, g, hlen0, hparts, hrep, hnodup⟩ := exists_annNodes (spotTrees P A) hroots hfit
  have hlenN : nodes.length < nameLimit := lt_of_le_of_lt hlen0 hfit
  let nM := (memberSpots P).length
  let nS := (sizeSpots P).length
  let mkM : (ℕ × ℕ) × ℕ → ir.annotations.MemberAnn := fun q => ⟨uz q.1.1, uz q.1.2, g q.2⟩
  let mkS : (ℕ × ℕ × ℕ) × ℕ → ir.annotations.SizeAnn := fun q =>
    ⟨uz q.1.1, uz q.1.2.1, uz q.1.2.2, g (nM + q.2)⟩
  let mkU : ℕ × ℕ × ℕ → ir.annotations.UnitRank := fun s =>
    ⟨uz s.1, uz s.2.1, uz s.2.2, uz (A.unitRank s.1 s.2.1 s.2.2)⟩
  have hent : (spotTrees P A).length < nameLimit := lt_of_le_of_lt (allOccs_length _) hfit
  have hlenE : (spotTrees P A).length = nM + nS := by simp [spotTrees, nM, nS]
  have hmL : nM ≤ Usize.max := length_le_max (by omega)
  have hsL : nS ≤ Usize.max := length_le_max (by omega)
  have hmL' : ((memberSpots P).zipIdx.map mkM).length ≤ Usize.max := by simpa using hmL
  have hsL' : ((sizeSpots P).zipIdx.map mkS).length ≤ Usize.max := by simpa using hsL
  have huL' : ((sizeSpots P).map mkU).length ≤ Usize.max := by simpa using hsL
  let ra : ir.annotations.Annotations :=
    ⟨mkVec nodes (length_le_max hlenN), vecOf ((memberSpots P).zipIdx.map mkM),
      vecOf ((sizeSpots P).zipIdx.map mkS), vecOf ((sizeSpots P).map mkU)⟩
  have hMR : ∀ d l, (d, l) ∈ memberSpots P →
      ∃ j, (memberSpots P)[j]? = some (d, l) ∧ memberRoot ra d l = some (g j) := by
    intro d l hs0
    obtain ⟨b1, b2⟩ := hmS (d, l) hs0
    obtain ⟨j0, hj0⟩ := List.mem_iff_getElem?.mp hs0
    obtain ⟨⟨⟨d', l'⟩, j'⟩, hs, hf, hp⟩ := find_mem_map (memberSpots P).zipIdx mkM
      (fun x => x.definition.val == d && x.label.val == l) ((d, l), j0)
      (List.mem_zipIdx_iff_getElem?.mpr hj0) (by simp [mkM, uz_val b1, uz_val b2])
    have hj' := List.mem_zipIdx_iff_getElem?.mp hs
    obtain ⟨c1, c2⟩ := hmS (d', l') (List.mem_of_getElem? hj')
    simp only [mkM, Bool.and_eq_true, beq_iff_eq, uz_val c1, uz_val c2] at hp
    obtain ⟨rfl, rfl⟩ := hp
    refine ⟨j', hj', ?_⟩
    unfold memberRoot
    show (((vecOf ((memberSpots P).zipIdx.map mkM)).val).find? _).map _ = _
    rw [vecOf_val_le hmL', hf]
    rfl
  have hSR : ∀ d mm u, (d, mm, u) ∈ sizeSpots P →
      ∃ j, (sizeSpots P)[j]? = some (d, mm, u) ∧ sizeRoot ra d mm u = some (g (nM + j)) := by
    intro d mm u hs0
    obtain ⟨b1, b2, b3⟩ := hsS (d, mm, u) hs0
    obtain ⟨j0, hj0⟩ := List.mem_iff_getElem?.mp hs0
    obtain ⟨⟨⟨d', m', u'⟩, j'⟩, hs, hf, hp⟩ := find_mem_map (sizeSpots P).zipIdx mkS
      (fun x => x.definition.val == d && x.measure.val == mm && x.unit.val == u)
      ((d, mm, u), j0) (List.mem_zipIdx_iff_getElem?.mpr hj0)
      (by simp [mkS, uz_val b1, uz_val b2, uz_val b3])
    have hj' := List.mem_zipIdx_iff_getElem?.mp hs
    obtain ⟨c1, c2, c3⟩ := hsS (d', m', u') (List.mem_of_getElem? hj')
    simp only [mkS, Bool.and_eq_true, beq_iff_eq, uz_val c1, uz_val c2, uz_val c3] at hp
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
    refine ⟨j', hj', ?_⟩
    unfold sizeRoot
    show (((vecOf ((sizeSpots P).zipIdx.map mkS)).val).find? _).map _ = _
    rw [vecOf_val_le hsL', hf]
    rfl
  have hUR : ∀ d mm u, (d, mm, u) ∈ sizeSpots P →
      unitRankOf ra d mm u = some (uz (A.unitRank d mm u)) := by
    intro d mm u hs0
    obtain ⟨b1, b2, b3⟩ := hsS (d, mm, u) hs0
    obtain ⟨⟨d', m', u'⟩, hs, hf, hp⟩ := find_mem_map (sizeSpots P) mkU
      (fun x => x.definition.val == d && x.measure.val == mm && x.unit.val == u) (d, mm, u) hs0
      (by simp [mkU, uz_val b1, uz_val b2, uz_val b3])
    obtain ⟨c1, c2, c3⟩ := hsS (d', m', u') hs
    simp only [mkU, Bool.and_eq_true, beq_iff_eq, uz_val c1, uz_val c2, uz_val c3] at hp
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
    unfold unitRankOf
    show (((vecOf ((sizeSpots P).map mkU)).val).find? _).map _ = _
    rw [vecOf_val_le huL', hf]
    rfl
  have hnodes : ra.nodes.val = nodes := mkVec_val _ _
  have hmem' : (vecOf ((memberSpots P).zipIdx.map mkM)).val = (memberSpots P).zipIdx.map mkM :=
    vecOf_val_le hmL'
  have hsem' : (vecOf ((sizeSpots P).zipIdx.map mkS)).val = (sizeSpots P).zipIdx.map mkS :=
    vecOf_val_le hsL'
  have hhuU : (vecOf ((sizeSpots P).map mkU)).val = (sizeSpots P).map mkU := vecOf_val_le huL'
  have hspots : AnnAtSpots ra P := by
    refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
    · have hm' : e ∈ (memberSpots P).zipIdx.map mkM := by
        have : e ∈ (vecOf ((memberSpots P).zipIdx.map mkM)).val := he
        rwa [hmem'] at this
      obtain ⟨⟨s, j⟩, hs, rfl⟩ := List.mem_map.mp hm'
      have hs' := (List.mem_zipIdx_iff_getElem?.mp hs)
      obtain ⟨c1, c2⟩ := hmS s (List.mem_of_getElem? hs')
      obtain ⟨D, m, hD, hm, hl⟩ := mem_memberSpots.mp (List.mem_of_getElem? hs')
      refine ⟨D, ?_, m, hm, ?_⟩
      · simpa [mkM, uz_val c1] using hD
      · simpa [mkM, uz_val c2] using hl
    · have hm' : e ∈ (sizeSpots P).zipIdx.map mkS := by
        have : e ∈ (vecOf ((sizeSpots P).zipIdx.map mkS)).val := he
        rwa [hsem'] at this
      obtain ⟨⟨s, j⟩, hs, rfl⟩ := List.mem_map.mp hm'
      have hs' := (List.mem_zipIdx_iff_getElem?.mp hs)
      obtain ⟨c1, c2, c3⟩ := hsS s (List.mem_of_getElem? hs')
      obtain ⟨D, t, r, hD, ht, hr, h1, h2⟩ := mem_sizeSpots.mp (List.mem_of_getElem? hs')
      refine ⟨D, ?_, t, ht, ?_, r, hr, ?_⟩
      · simpa [mkS, uz_val c1] using hD
      · simpa [mkS, uz_val c2] using h1
      · simpa [mkS, uz_val c3] using h2
    · have hm' : e ∈ (sizeSpots P).map mkU := by
        have : e ∈ (vecOf ((sizeSpots P).map mkU)).val := he
        rwa [hhuU] at this
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm'
      obtain ⟨c1, c2, c3⟩ := hsS s hs
      obtain ⟨D, t, r, hD, ht, hr, h1, h2⟩ := mem_sizeSpots.mp hs
      refine ⟨D, ?_, t, ht, ?_, r, hr, ?_⟩
      · simpa [mkU, uz_val c1] using hD
      · simpa [mkU, uz_val c2] using h1
      · simpa [mkU, uz_val c3] using h2
  refine ⟨ra, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, hspots, ?_, ?_, ?_, ?_⟩
  · intro d D hD
    refine ⟨fun m hm => ?_, fun t ht r hr => ?_⟩
    · have hs := mem_memberSpots.mpr ⟨D, m, hD, hm, rfl⟩
      obtain ⟨j, hj, hroot⟩ := hMR d m.label hs
      rw [hroot]
      show AnnTreeRep ra.nodes.val (g j).val _
      rw [hnodes]
      exact (hrep j _ (spotTrees_member hj)).1
    · have hs := mem_sizeSpots.mpr ⟨D, t, r, hD, ht, hr, rfl, rfl⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨j, hj, hroot⟩ := hSR d t.measure r.name hs
        rw [hroot]
        show AnnTreeRep ra.nodes.val (g (nM + j)).val _
        rw [hnodes]
        exact (hrep _ _ (spotTrees_size hj)).1
      · rw [hUR d t.measure r.name hs]
        exact ⟨uz_val_word ((hA.1 d D hD).2 t ht r hr).2, ((hA.1 d D hD).2 t ht r hr).2⟩
  · rw [hnodes]; exact hparts
  · intro mm hmm
    have hm' : mm ∈ (memberSpots P).zipIdx.map mkM := by
      have : mm ∈ (vecOf ((memberSpots P).zipIdx.map mkM)).val := hmm
      rwa [hmem'] at this
    obtain ⟨⟨s, j⟩, hs, rfl⟩ := List.mem_map.mp hm'
    rw [hnodes]
    exact (hrep j _ (spotTrees_member (List.mem_zipIdx_iff_getElem?.mp hs))).2
  · intro mm hmm
    have hm' : mm ∈ (sizeSpots P).zipIdx.map mkS := by
      have : mm ∈ (vecOf ((sizeSpots P).zipIdx.map mkS)).val := hmm
      rwa [hsem'] at this
    obtain ⟨⟨s, j⟩, hs, rfl⟩ := List.mem_map.mp hm'
    rw [hnodes]
    exact (hrep _ _ (spotTrees_size (List.mem_zipIdx_iff_getElem?.mp hs))).2
  · have e1 : ra.members.val.map (fun x => x.root.val) = (List.range nM).map (fun j => (g j).val) := by
      show (vecOf ((memberSpots P).zipIdx.map mkM)).val.map _ = _
      rw [hmem', List.map_map, List.range_eq_range', ← List.zipIdx_map_snd 0 (memberSpots P),
        List.map_map]
      rfl
    have e2 : ra.sizes.val.map (fun x => x.root.val) =
        (List.range nS).map (fun j => (g (nM + j)).val) := by
      show (vecOf ((sizeSpots P).zipIdx.map mkS)).val.map _ = _
      rw [hsem', List.map_map, List.range_eq_range', ← List.zipIdx_map_snd 0 (sizeSpots P),
        List.map_map]
      rfl
    have e3 : (List.range nM).map (fun j => (g j).val) ++
        (List.range nS).map (fun j => (g (nM + j)).val) =
        (List.range (nM + nS)).map (fun j => (g j).val) := by
      rw [List.range_add, List.map_append, List.map_map]
      rfl
    rw [hnodes, e1, e2, List.append_assoc, e3]
    exact hnodup _ List.nodup_range (fun k hk => by rw [hlenE]; simpa using hk)
  · show ra.nodes.val.length < 2 ^ 32
    rw [hnodes]
    simpa [nameLimit] using hlenN
  · rw [hnodes, spotNodes_eq, ← allOccs_length_eq]
    exact hlen0
  · show (vecOf ((memberSpots P).zipIdx.map mkM)).val.length ≤ _
    rw [hmem', ← memberSpots_length]
    simp
  · show (vecOf ((sizeSpots P).zipIdx.map mkS)).val.length ≤ _
    rw [hsem', ← sizeSpots_length]
    simp
  · show (vecOf ((sizeSpots P).map mkU)).val.length ≤ _
    rw [hhuU, ← sizeSpots_length]
    simp

end Lemma.Link.Encode
