module
public import Proofs.Room.RouteObjs

/-! Relative keys interned by a route from a nonempty source region. -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Ir.Demand

/-- **The innermost root of a key** (`canon.rs` `innermost_root`): the longest root on it, `0` when
it has none. -/
noncomputable def innerOf (k : Key) : Nat := Nat.findGreatest (fun n => RootAt k n) k.length

theorem innermost_innerOf (k : Key) : Innermost k (innerOf k) := by
  unfold innerOf
  by_cases h : ∃ n, RootAt k n
  · obtain ⟨n, hn⟩ := h
    refine .inr ⟨Nat.findGreatest_spec hn.le_length hn, fun m hm => ?_⟩
    exact Nat.le_findGreatest hm.le_length hm
  · refine .inl ⟨Nat.findGreatest_eq_zero_iff.mpr fun m _ _ hm => h ⟨m, hm⟩,
      fun n hn => h ⟨n, hn⟩⟩

end Lemma.Link.QueryWorld

namespace Lemma.Link.RoomCount

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link.RoomLedger Lemma.Link.QueryWorld

/-- The nonempty-base branch of the raw read slice. A local read has an empty slice.
The empty-base branch uses the already represented absolute key. -/
noncomputable def rawRouteLabel (source read : Place) : Key :=
  let b := innerOf (Place.path source)
  if b = 0 then [] else
    ((Place.path read).take (innerOf (Place.path read))).drop b

theorem rawRouteLabel_slice {source read : Place} {b n : Nat}
    (hs : Innermost (Place.path source) b) (hr : Innermost (Place.path read) n) (hb : 0 < b) :
    rawRouteLabel source read = ((Place.path read).drop b).take (n - b) := by
  simp [rawRouteLabel, innermost_unique (innermost_innerOf _) hs,
    innermost_unique (innermost_innerOf _) hr, Nat.ne_of_gt hb, List.drop_take]

/-- A source and its raw read fix the label even when several nodes or passes visit the source. -/
noncomputable def rawRouteObjs (calls : Finset (Place × Place)) : Finset SObj :=
  calls.biUnion fun c => relObjs (fun _ => 0) (rawRouteLabel c.1 c.2)

theorem rawRoute_prefix_mem {calls : Finset (Place × Place)} {source read : Place}
    (hc : (source, read) ∈ calls) {b n : Nat} (hs : Innermost (Place.path source) b)
    (hr : Innermost (Place.path read) n) (hb : 0 < b) {k : Key}
    (hp : k <+: ((Place.path read).drop b).take (n - b)) (hn : k ≠ []) :
    SObj.key k ∈ rawRouteObjs calls := by
  refine Finset.mem_biUnion.mpr ⟨_, hc, ?_⟩
  simp only [relObjs, List.drop_zero, rawRouteLabel_slice hs hr hb]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, mem_inits_tail hp hn, rfl⟩)

/-- Exact union of the objects from both passes. -/
theorem rawRouteObjs_union (reach pending : Finset (Place × Place)) :
    rawRouteObjs (reach ∪ pending) = rawRouteObjs reach ∪ rawRouteObjs pending := by
  exact Finset.union_biUnion

/-- Keep the global walk charge once, then add only distinct uncovered prefixes from both passes. -/
theorem rawRoute_card_extra (global : Finset SObj) (reach pending : Finset (Place × Place)) :
    (global ∪ rawRouteObjs reach ∪ rawRouteObjs pending).card =
      global.card + (rawRouteObjs (reach ∪ pending) \ global).card := by
  rw [rawRouteObjs_union, Finset.union_assoc, Nat.add_comm, Finset.card_sdiff_add_card,
    Finset.union_comm]

/-- An upper bound by distinct source/read pairs, independent of edge or node counts. -/
theorem rawRouteObjs_card (calls : Finset (Place × Place)) :
    (rawRouteObjs calls).card ≤ ∑ c ∈ calls, (rawRouteLabel c.1 c.2).length :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ => relObjs_card _ (rawRouteLabel c.1 c.2))

/-- The nonempty bases strictly before the endpoint of a deeper route. -/
noncomputable def properRouteObjs (R : Key) : Finset SObj :=
  ((OutcomeChain.rootLens R).erase R.length).biUnion fun b => relObjs (fun _ => b) R

theorem properRouteObjs_card {R : Key} (hend : RootAt R R.length) :
    (properRouteObjs R).card ≤ (Key.rows R - 1) * (R.length - 2) := by
  have he : R.length ∈ OutcomeChain.rootLens R :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hend⟩
  apply (Finset.card_biUnion_le_card_mul _ _ (R.length - 2) ?_).trans
  · rw [Finset.card_erase_of_mem he]
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (OutcomeChain.rootLens_card_le R) 1)
  · intro b hb
    have hr : RootAt R b := (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
    have htwo := hr.1
    unfold relObjs
    refine (List.toFinset_card_le _).trans ?_
    simp only [List.length_map, List.length_tail, List.length_inits, List.length_drop]
    omega

/-- All positive, proper base lengths of each raw read id. A site and row bound on its
endpoint suffice even if a proper root of the raw read has a different representative. -/
noncomputable def rawReadObjs (places : Finset Place) (rows parts : Nat) : Finset SObj :=
  places.biUnion fun read =>
    let R := (Place.path read).take (innerOf (Place.path read))
    if RootAt R R.length ∧ Key.rows R ≤ rows ∧ R.length ≤ parts then properRouteObjs R else ∅

theorem rawReadObjs_card (places : Finset Place) (rows parts : Nat) :
    (rawReadObjs places rows parts).card ≤ places.card * ((rows - 1) * (parts - 2)) := by
  unfold rawReadObjs
  apply Finset.card_biUnion_le_card_mul
  intro read _
  dsimp only
  split
  · rename_i h
    exact (properRouteObjs_card h.1).trans (Nat.mul_le_mul (by omega) (by omega))
  · simp

theorem rawRoute_sub_rawRead {calls : Finset (Place × Place)} {places : Finset Place}
    {rows parts : Nat} (h : ∀ c ∈ calls,
      let b := innerOf (Place.path c.1)
      let n := innerOf (Place.path c.2)
      let R := (Place.path c.2).take n
      0 < b → b < n → c.2 ∈ places ∧ RootAt (Place.path c.2) b ∧
        Key.rows R ≤ rows ∧ R.length ≤ parts) :
    rawRouteObjs calls ⊆ rawReadObjs places rows parts := by
  intro o ho
  obtain ⟨⟨source, read⟩, hc, hk⟩ := Finset.mem_biUnion.mp ho
  dsimp only at hk
  unfold relObjs rawRouteLabel at hk
  simp only [List.drop_zero] at hk
  split at hk
  · simp at hk
  · rename_i hb
    let b := innerOf (Place.path source)
    let n := innerOf (Place.path read)
    by_cases hbn : b < n
    · obtain ⟨hid, hroot, hrows, hparts⟩ := h (source, read) hc (Nat.pos_of_ne_zero hb) hbn
      have hn : RootAt (Place.path read) n := by
        rcases innermost_innerOf (Place.path read) with ⟨hz, -⟩ | ⟨hr, -⟩
        · change n = 0 at hz
          omega
        · exact hr
      have hlen : ((Place.path read).take n).length = n := List.length_take_of_le hn.le_length
      have he : RootAt ((Place.path read).take n) ((Place.path read).take n).length := by
        rw [hlen]
        exact rootAt_take_of_le hn le_rfl
      refine Finset.mem_biUnion.mpr ⟨read, hid, ?_⟩
      change o ∈ (if _ then properRouteObjs ((Place.path read).take n) else ∅)
      rw [ite_eq_left ⟨he, hrows, hparts⟩]
      refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr ⟨by omega, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          rootAt_take_of_le hroot hbn.le⟩
      · exact hk
    · have he : ((Place.path read).take n).drop b = [] := List.drop_eq_nil_of_le (by
        simp only [List.length_take]; omega)
      change o ∈ ((((Place.path read).take n).drop b).inits.tail.map SObj.key).toFinset at hk
      simp [he] at hk

/-- The extra heap component sufficient when the existing root, walk, and given charges
are kept together. The single place universe bounds both close passes. -/
theorem rawReadObjs_plan {P : Program} {A : Annotations} {N : Nat}
    {places : Finset Place} (hplaces : places.card ≤ Pid P A N)
    (charged : Finset SObj) (hcharged : charged.card ≤ Hpath P A N + Hglob P A N) :
    let r := rhoMax P A N
    (charged ∪ rawReadObjs places r (Kd P r)).card ≤
      Hpath P A N + Hglob P A N + Pid P A N * ((r - 1) * (Kd P r - 2)) := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add hcharged ?_)
  exact (rawReadObjs_card ..).trans (Nat.mul_le_mul_right _ hplaces)

/-- Every segment in a key charged to an old endpoint appears, in order, in that endpoint.
This is a necessary condition even if all base lengths are considered. -/
theorem routeObjs_sublist {R k : Key} (h : SObj.key k ∈ routeObjs R) : k.Sublist R := by
  obtain ⟨b, -, hk⟩ := Finset.mem_biUnion.mp h
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  cases eq
  have hpre := (List.mem_inits _ _).mp (List.mem_of_mem_tail hp)
  exact hpre.sublist.trans (List.drop_sublist b R)

end Lemma.Link.RoomCount
