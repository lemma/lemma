module
public import Proofs.Room.Q35Small
public import Proofs.Room.SuppliedSites

/-! Refinement of the supplied-read planner's row layers and application closure. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

theorem same_sites (a b : alloc.vec.Vec U128) :
    plan.room.same_counts (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b)
      ⦃ r => r = true → a = b ⦄ := by
  refine spec_mono (same_counts_spec _ _) fun r hr h => ?_
  exact alloc.vec.Vec.ext a b (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hr.mp h)

/-- The target multiplicity of each edge in the extracted graph. -/
def SiteEdges (edges : Slice (alloc.vec.Vec Usize)) (n : Nat) (E : Nat → Nat → Nat) : Prop :=
  edges.val.length = n ∧ ∀ p (hp : p < edges.val.length) g,
    ((edges.val[p].val).filter fun x => x.val = g).length = E p g

theorem siteEdges_of_lists {P : Program} {A : Annotations} {ap rw : alloc.vec.Vec (alloc.vec.Vec Usize)}
    (h : ListsRep P A P.definitions.length ap.val rw.val) :
    SiteEdges (alloc.vec.Vec.deref ap) P.definitions.length (siteApps P A) ∧
    SiteEdges (alloc.vec.Vec.deref rw) P.definitions.length (rowMembers P) := by
  simp only [SiteEdges, deref_val]
  constructor
  · refine ⟨h.1, fun p hp g => ?_⟩
    have hl : p < P.definitions.length := h.1 ▸ hp
    have hd := List.getElem?_eq_getElem hl
    have ha := (h.2.2 p _ hl hd).1
    rw [filter_ids_length, siteApps, hd]
    simp only [idsAt, List.getElem?_eq_getElem hp, Option.map_some, Option.getD_some] at ha
    rw [ha]
    exact cntIn_eq_count _ _
  · refine ⟨h.2.1, fun p hp g => ?_⟩
    have hl : p < P.definitions.length := h.2.1 ▸ hp
    have hr := (h.2.2 p _ hl (List.getElem?_eq_getElem hl)).2.1 g
    simp only [idsAt, List.getElem?_eq_getElem hp, Option.map_some, Option.getD_some] at hr
    rw [filter_ids_length]
    exact hr

theorem extend_sites_spec (edges : Slice (alloc.vec.Vec Usize)) (parents base : Slice U128)
    {n : Nat} {E : Nat → Nat → Nat} {F B : Nat → Nat} (he : SiteEdges edges n E)
    (hf : VRep parents.val n F) (hb : VRep base.val n B) :
    plan.room.extend_sites edges parents base ⦃ r =>
      VRep r.val n (fun g => B g + siteChildren n E F g) ⦄ := by
  unfold plan.room.extend_sites
  step with alloc.slice.Slice.to_vec_spec core.clone.CloneU128 base (fun _ _ => rfl) as ⟨v, hv⟩
  unfold plan.room.extend_sites_loop
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec U128 × Usize) => n - q.2.val)
    (inv := fun q => q.2.val ≤ n ∧ VRep q.1.val n (fun g => B g + siteChildren q.2.val E F g))
  · rintro ⟨cur, p⟩ ⟨hp, hc⟩
    dsimp only at hp hc ⊢
    unfold plan.room.extend_sites_loop.body
    by_cases h : p < Slice.len edges
    · have hp' := (slice_len_lt edges p).mp h
      have hpn := he.1 ▸ hp'
      have hpf : p.val < parents.val.length := by rw [hf.1]; exact hpn
      simp only [h, ↓reduceIte, deref_mut_eq, bind_ok]
      rw [slice_at p (List.getElem?_eq_getElem hp'), slice_at p (List.getElem?_eq_getElem hpf)]
      simp only [bind_ok]
      step with put_add_all_spec _ cur.slice n _ hc _ (F p.val) (hf.2 _ hpf) as ⟨nx, hn⟩
      step as ⟨q, hq⟩
      refine ⟨by omega, VRep_congr hn (fun g _ => ?_), by omega⟩
      simp only [deref_val, he.2 p.val hp' g, hq, siteChildren, sum_range_succ', Nat.add_assoc]
    · have hpn : p.val = n := by
        have := he.1
        have := mt (slice_len_lt edges p).mpr h
        omega
      simp only [h, ↓reduceIte, spec_ok]
      exact hpn ▸ hc
  · refine ⟨by simp, ?_⟩
    rw [hv] at hb
    simpa [siteChildren, alloc.vec.Vec.val] using hb

theorem site_applications_spec (ap : Slice (alloc.vec.Vec Usize)) (seeds : Slice U128)
    {n : Nat} {E : Nat → Nat → Nat} {S : Nat → Nat} (ha : SiteEdges ap n E) (hs : VRep seeds.val n S) :
    plan.room.site_applications ap seeds ⦃ r => VRep r.val n (siteApplications n E S n) ⦄ := by
  unfold plan.room.site_applications
  step with zeros_rep (Slice.len ap) as ⟨z, hz⟩
  step as ⟨fuel, hf⟩
  have hn : (Slice.len ap).val = n := ha.1
  have hfn : fuel.val = n := by rw [hf, cast_usize_u128, hn]
  rw [hn] at hz
  unfold plan.room.site_applications_loop
  rw [← hfn]
  apply fix_loop_spec (mk := ok ()) (run := fun _ v => plan.room.extend_sites ap (alloc.vec.Vec.deref v) seeds)
    (same := fun a b => plan.room.same_counts (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b))
    (R := fun k v => VRep v.val fuel.val (siteApplications fuel.val E S k))
  · intro v k s
    unfold plan.room.site_applications_loop.body
    dsimp only
    split_ifs <;> simp only [bind_tc_ok]
    rfl
  · exact same_sites
  · intro k v hv
    simp only [bind_ok, hfn] at hv ⊢
    exact extend_sites_spec ap _ seeds ha (by simpa only [deref_val] using hv) hs
  · rw [hfn]
    exact hz

theorem site_row_layer_spec {P : Program} {A : Annotations} {N : Nat}
    (ap rw : Slice (alloc.vec.Vec Usize)) (frames prev : Slice U128)
    (ha : SiteEdges ap P.definitions.length (siteApps P A))
    (hr : SiteEdges rw P.definitions.length (rowMembers P))
    (hf : VRep frames.val P.definitions.length (P.framesOf A N))
    (k : Nat) (hv : VRep prev.val P.definitions.length (siteLayers P A N k)) :
    plan.room.site_row_layer ap rw frames prev ⦃ r =>
      VRep r.val P.definitions.length (siteLayers P A N (k+1)) ⦄ := by
  let n := P.definitions.length
  let S := siteChildren n (rowMembers P) (siteLayers P A N k)
  let C := siteApplications n (siteApps P A) S n
  unfold plan.room.site_row_layer
  step with zeros_rep (Slice.len frames) as ⟨z, hz⟩
  have hn : (Slice.len frames).val = n := hf.1
  rw [hn] at hz
  step with extend_sites_spec rw prev (alloc.vec.Vec.deref z) hr hv (by simpa only [deref_val] using hz)
    as ⟨seeds, hseeds⟩
  have hs : VRep (alloc.vec.Vec.deref seeds).val n S := by simpa [S, deref_val] using hseeds
  step with site_applications_spec ap _ ha hs as ⟨v, hvals⟩
  unfold plan.room.site_row_layer_loop
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec U128 × Usize) => n - q.2.val)
    (inv := fun q => q.2.val ≤ n ∧ VRep q.1.val n
      (fun i => if i < q.2.val then P.framesOf A N i + C i else C i))
  · rintro ⟨cur, d⟩ ⟨hd, hc⟩
    dsimp only at hd hc ⊢
    unfold plan.room.site_row_layer_loop.body
    by_cases h : d < Slice.len frames
    · have hdf := (slice_len_lt frames d).mp h
      have hdn : d.val < n := by simpa only [hf.1, n] using hdf
      have hdv : d.val < cur.val.length := by rw [hc.1]; exact hdn
      simp only [h, ↓reduceIte, alloc.vec.Vec.index_slice_index]
      rw [slice_at d (List.getElem?_eq_getElem hdf), vec_idx d (List.getElem?_eq_getElem hdv)]
      simp only [bind_ok]
      have hcur := hc.2 d.val hdv
      simp only [Nat.lt_irrefl, ↓reduceIte] at hcur
      step with sat_add_cl _ _ _ _ (hf.2 d.val hdf) hcur as ⟨v1, hv1⟩
      rw [vec_idx_mut d (List.getElem?_eq_getElem hdv), bind_ok]
      step as ⟨d1, hd1⟩
      refine ⟨by omega, ⟨by simpa using hc.1, ?_⟩, by omega⟩
      intro i hi
      have hic : i < cur.val.length := by simpa using hi
      simp only [alloc.vec.Vec.set_val_eq, List.getElem_set, hd1]
      by_cases he : d.val = i
      · subst i; simp [hv1, C, S, n]
      · have hi' : (i < d.val + 1) = (i < d.val) := propext (by omega)
        simpa only [he, ite_false, hi'] using hc.2 i hic
    · have he : d.val = n := by
        have := mt (slice_len_lt frames d).mpr h
        have hl : frames.val.length = n := hf.1
        omega
      simp only [h, ↓reduceIte, spec_ok]
      exact VRep_congr hc fun i hi => by simp [he, hi, C, S, siteLayers, n]
  · exact ⟨by simp, by simpa [C] using hvals⟩

theorem site_frames_spec {P : Program} {A : Annotations} {N : Nat}
    (ap rw : Slice (alloc.vec.Vec Usize)) (frames : Slice U128) (rows : U128) (hN : rows.val = N)
    (ha : SiteEdges ap P.definitions.length (siteApps P A))
    (hr : SiteEdges rw P.definitions.length (rowMembers P))
    (hf : VRep frames.val P.definitions.length (P.framesOf A N)) :
    plan.room.site_frames ap rw frames rows ⦃ r => VRep r.val P.definitions.length (siteFrames P A N) ⦄ := by
  unfold plan.room.site_frames
  step with alloc.slice.Slice.to_vec_spec core.clone.CloneU128 frames (fun _ _ => rfl) as ⟨v, hv⟩
  unfold plan.room.site_frames_loop siteFrames
  conv in siteLayers P A N N => rw [show siteLayers P A N N = siteLayers P A N rows.val by rw [hN]]
  apply fix_loop_spec (mk := ok ()) (run := fun _ v =>
    plan.room.site_row_layer ap rw frames (alloc.vec.Vec.deref v))
    (same := fun a b => plan.room.same_counts (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b))
    (R := fun k v => VRep v.val P.definitions.length (siteLayers P A N k))
  · intro v k s
    unfold plan.room.site_frames_loop.body
    dsimp only
    split_ifs <;> simp only [bind_tc_ok]
    rfl
  · exact same_sites
  · intro k cur hc
    simp only [bind_ok]
    exact site_row_layer_spec ap rw frames (alloc.vec.Vec.deref cur) ha hr hf k (by rw [deref_val]; exact hc)
  · rw [hv] at hf
    simpa only [siteLayers, alloc.vec.Vec.val] using hf

end Lemma.Link.RoomQ
