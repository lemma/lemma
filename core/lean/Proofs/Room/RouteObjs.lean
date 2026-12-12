module
public import Proofs.Query.RoomLedgerWalkGlob
public import Proofs.QueryOutcomeChainClosureRows

/-! rp-run-10: **the keys of the edges of a closure**, within the second sum of `Room.Hglob`.

`Machine::route` (machine.rs) interns, for a place read from a node whose root is `b` parts long,
the parts of its path after the root of the node up to its innermost root, with their prefixes (the
path of an edge). That path may cross several regions (rd-run-22, finding 2: a place of a region
reads `first(first(self.kids).grandkids).name`), so its keys are not the keys `rel` of one root
(`relObjs`, from the root above it). Per root `R` met, the keys of every edge to `R` are the
nonempty prefixes of `R.drop i` for `i` the empty key or a root on `R` (`routeObjs`): at most
`rows R + 1` keys of at most `|R|` parts, so within `(rho dd + 1) * Kd (rho dd)` for a root of `dd`.

- `routeObjs_card_le`: the keys of the edges to the roots `X` on the way are within the second sum
  of `Hglob`.
- `relObjs_sub_routeObjs`: the keys `rel` of a root, after the root above it, are among them.
- `route_key_mem`: the keys `route` interns for a read are among those of the innermost root of its
  path, when the root of its node is the empty key or a root on that path.
- `globRoute_card_le_walk`: the objects of the global walks with the keys of the edges are within
  `Hglob` (in the form of `globObjs_card_le_walk`). -/

@[expose] public section

open Classical

namespace Lemma.Link.RoomCount

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.BoundProof Lemma.Ir.OutcomeChain
  Lemma.Link.RoomLedger

variable {w : World} {A : Annotations} {L : Limits} {r : Key → Option ReqVal} {ch : Key → Key}

/-- **The lengths at which an edge to a root `R` may start**: the empty key and each root on `R`. -/
noncomputable def baseLens (R : Key) : Finset Nat := insert 0 (rootLens R)

theorem baseLens_card (R : Key) : (baseLens R).card ≤ Key.rows R + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (rootLens_card_le R) 1)

theorem mem_baseLens {R : Key} {i : Nat} (hi : i = 0 ∨ RootAt R i) : i ∈ baseLens R := by
  unfold baseLens
  rcases hi with rfl | hi
  · exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hi⟩)
    obtain ⟨h2, l, -, hp⟩ := hi
    have := (List.getElem?_eq_some_iff.mp hp).1
    omega

/-- **The keys of the edges to a root `R`**: the nonempty prefixes of the parts of `R` after the
empty key or a root on `R`. -/
noncomputable def routeObjs (R : Key) : Finset SObj :=
  (baseLens R).biUnion fun i => ((R.drop i).inits.tail.map SObj.key).toFinset

/-- **The keys of the edges to a root are at most `(rows R + 1) |R|`.** -/
theorem routeObjs_card (R : Key) : (routeObjs R).card ≤ (Key.rows R + 1) * R.length := by
  unfold routeObjs
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ i ∈ baseLens R, (((R.drop i).inits.tail.map SObj.key).toFinset).card
      ≤ ∑ _i ∈ baseLens R, R.length := Finset.sum_le_sum fun i _ => by
        refine (List.toFinset_card_le _).trans ?_
        simp only [List.length_map, List.length_tail, List.length_inits, List.length_drop]
        omega
    _ = (baseLens R).card * R.length := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (Key.rows R + 1) * R.length := Nat.mul_le_mul_right _ (baseLens_card R)

/-- A nonempty prefix of a key is in the tail of its prefixes. -/
theorem mem_inits_tail {k l : Key} (hk : k <+: l) (hne : k ≠ []) : k ∈ l.inits.tail := by
  cases l with
  | nil => exact absurd (List.prefix_nil.mp hk) hne
  | cons a l =>
    cases k with
    | nil => exact absurd rfl hne
    | cons b k =>
      obtain ⟨rfl, hk'⟩ := List.cons_prefix_cons.mp hk
      simp only [List.inits_cons, List.tail_cons]
      exact List.mem_map.mpr ⟨k, (List.mem_inits _ _).mpr hk', rfl⟩

/-- **A key of an edge to `R`**: a nonempty prefix of the parts of `R` after the empty key or a root
on `R`. -/
theorem mem_routeObjs {R : Key} {i : Nat} (hi : i = 0 ∨ RootAt R i) {k : Key} (hk : k <+: R.drop i)
    (hne : k ≠ []) : SObj.key k ∈ routeObjs R := by
  unfold routeObjs
  exact Finset.mem_biUnion.mpr ⟨i, mem_baseLens hi,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, mem_inits_tail hk hne, rfl⟩)⟩

/-- **The keys `rel` of a root are keys of the edges to it**, when the root above it is the empty
key or a root on it (`canonical_child`: the innermost root of the parent). -/
theorem relObjs_sub_routeObjs {pb : Key → Nat} {R : Key} (h : pb R = 0 ∨ RootAt R (pb R)) :
    relObjs pb R ⊆ routeObjs R := by
  intro o ho
  unfold relObjs at ho
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ho)
  unfold routeObjs
  exact Finset.mem_biUnion.mpr ⟨pb R, mem_baseLens h,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, hk, rfl⟩)⟩

/-- A root of a key that ends within its first `n` parts is a root of those parts. -/
theorem rootAt_take_of_le {k : Key} {b n : Nat} (hb : RootAt k b) (hbn : b ≤ n) :
    RootAt (k.take n) b := by
  obtain ⟨h2, l, hl, hp⟩ := hb
  refine ⟨h2, l, ?_, ?_⟩
  · rw [List.getElem?_take_of_lt (by omega)]
    exact hl
  · rw [List.getElem?_take_of_lt (by omega)]
    exact hp

/-- **The keys `route` interns for a read are keys of the edges to its innermost root**: the read's
path `k`, the root of its node `b` parts long (the empty key or a root on `k`), its innermost root
`n ≥ b` parts long; `route` interns the nonempty prefixes of `(k.drop b).take (n - b)`. -/
theorem route_key_mem {k : Key} {b n : Nat} (hb : b = 0 ∨ RootAt k b) (hbn : b ≤ n) {k' : Key}
    (hk : k' <+: (k.drop b).take (n - b)) (hne : k' ≠ []) : SObj.key k' ∈ routeObjs (k.take n) := by
  have he : (k.drop b).take (n - b) = (k.take n).drop b := (List.drop_take).symm
  rw [he] at hk
  refine mem_routeObjs ?_ hk hne
  rcases hb with hb | hb
  · exact Or.inl hb
  · exact Or.inr (rootAt_take_of_le hb hbn)

/-- **The keys of the edges to the roots on the way are within the second sum of `Hglob`**: per root
met of `dd`, at most `(rho dd + 1) * Kd (rho dd)` keys (`sited_root_len`: its rows at most
`rho dd`, its parts at most `Kd (rho dd)`), the roots of `dd` at most `rootsMet dd`. -/
theorem routeObjs_card_le (E : Env w A L) (hch : ClassChoice w ch) (hreq : ReqRowsIn r L.rows)
    {X : Finset Key} (hX : RootsWay w A r ch X) (hs : ∀ R ∈ X, Sited w R)
    (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows) :
    (X.biUnion routeObjs).card ≤
      ((List.range w.ctx.prog.definitions.length).map fun dd =>
        rootsMet w.ctx.prog A L.rows dd *
          ((rho w.ctx.prog A L.rows dd + 1) * Kd w.ctx.prog (rho w.ctx.prog A L.rows dd))).sum := by
  refine card_biUnion_roots E hch hreq hX routeObjs
    (fun dd => (rho w.ctx.prog A L.rows dd + 1) * Kd w.ctx.prog (rho w.ctx.prog A L.rows dd))
    fun R hR => ?_
  obtain ⟨κ, l, rfl, -⟩ := hX R hR
  obtain ⟨dd, hdd, hlt, hr, hlen, -⟩ := sited_root_len E (hs _ hR) ⟨κ, l, rfl⟩ (hrows _ hR)
  exact ⟨dd, hdd, hlt, (routeObjs_card _).trans (Nat.mul_le_mul (by omega) hlen)⟩

/-- The first two sums of `Hglob`: the global walks and the keys of the edges. -/
noncomputable def hglob12 (P : Program) (A : Annotations) (N : Nat) : Nat :=
  ((List.range P.definitions.length).map fun d =>
    Cm * P.framesOf A N d *
      (3 + ((P.definitions[d]?).map (·.members.length)).getD 0 + 2 * appsOf P A d)).sum +
  ((List.range P.definitions.length).map fun dd =>
    rootsMet P A N dd * ((rho P A N dd + 1) * Kd P (rho P A N dd))).sum

theorem hglob12_le (P : Program) (A : Annotations) (N : Nat) : hglob12 P A N ≤ Hglob P A N :=
  Nat.le_add_right _ _

/-- **The objects of the global walks with the keys of the edges are within the first two sums of
`Hglob`**: the canonical instances of each definition at most `3/2` of its frames, and the keys
`rel` of the roots among the keys of the edges (`relObjs_sub_routeObjs`), which are within the
second sum. -/
theorem globRoute_card_le12 (E : Env w A L) (hch : ClassChoice w ch) (hreq : ReqRowsIn r L.rows)
    {X : Finset Key} (hX : RootsWay w A r ch X) (hs : ∀ R ∈ X, Sited w R)
    (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows) (CI : Finset Instance) (pb : Key → Nat)
    (hpb : ∀ R ∈ X, pb R = 0 ∨ RootAt R (pb R))
    (hdef : ∀ J ∈ CI, J.definition < w.ctx.prog.definitions.length)
    (hCI : ∀ d, 2 * (CI.filter (·.definition = d)).card ≤ 3 * w.ctx.prog.framesOf A L.rows d) :
    (globObjs w A CI X pb ∪ X.biUnion routeObjs).card ≤ hglob12 w.ctx.prog A L.rows := by
  set P := w.ctx.prog
  let c : Nat → Nat := fun d =>
    4 + 2 * ((P.definitions[d]?).map (·.members.length)).getD 0 + 2 * appsOf P A d
  have hI : (CI.biUnion (instObjs w A)).card ≤
      ∑ d ∈ Finset.range P.definitions.length, (CI.filter (·.definition = d)).card * c d := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum fun J _ => instObjs_card w A J).trans (le_of_eq ?_)
    rw [← Finset.sum_fiberwise_of_maps_to (g := (·.definition))
      (t := Finset.range P.definitions.length) fun J hJ => Finset.mem_range.mpr (hdef J hJ)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_congr rfl fun J hJ => by rw [(Finset.mem_filter.mp hJ).2], Finset.sum_const,
      smul_eq_mul]
  have hfib : ∀ d, (CI.filter (·.definition = d)).card * c d ≤
      Cm * P.framesOf A L.rows d *
        (3 + ((P.definitions[d]?).map (·.members.length)).getD 0 + 2 * appsOf P A d) := by
    intro d
    have hx := hCI d
    set x := (CI.filter (·.definition = d)).card
    set M := ((P.definitions[d]?).map (·.members.length)).getD 0
    set a := appsOf P A d
    set F := P.framesOf A L.rows d
    have e1 : x * c d = (2 * x) * (2 + M + a) := by simp only [c]; ring
    have e2 : Cm * F * (3 + M + 2 * a) = (3 * F) * (3 + M + 2 * a) := by unfold Cm; ring
    rw [e1, e2]
    exact Nat.mul_le_mul hx (by omega)
  have h1 : (CI.biUnion (instObjs w A)).card ≤
      ((List.range P.definitions.length).map fun d =>
        Cm * P.framesOf A L.rows d *
          (3 + ((P.definitions[d]?).map (·.members.length)).getD 0 + 2 * appsOf P A d)).sum := by
    rw [list_sum_range]
    exact hI.trans (Finset.sum_le_sum fun d _ => hfib d)
  have h2 := routeObjs_card_le E hch hreq hX hs hrows
  have hsub : globObjs w A CI X pb ∪ X.biUnion routeObjs ⊆
      CI.biUnion (instObjs w A) ∪ X.biUnion routeObjs := by
    intro o ho
    unfold globObjs at ho
    rcases Finset.mem_union.mp ho with ho | ho
    · rcases Finset.mem_union.mp ho with ho | ho
      · exact Finset.mem_union_left _ ho
      · obtain ⟨R, hR, hoR⟩ := Finset.mem_biUnion.mp ho
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨R, hR, relObjs_sub_routeObjs (hpb R hR) hoR⟩)
    · exact Finset.mem_union_right _ ho
  unfold hglob12
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2))

/-- **The objects of the global walks with the keys of the edges are within `Hglob`**
(`globRoute_card_le12`). -/
theorem globRoute_card_le (E : Env w A L) (hch : ClassChoice w ch) (hreq : ReqRowsIn r L.rows)
    {X : Finset Key} (hX : RootsWay w A r ch X) (hs : ∀ R ∈ X, Sited w R)
    (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows) (CI : Finset Instance) (pb : Key → Nat)
    (hpb : ∀ R ∈ X, pb R = 0 ∨ RootAt R (pb R))
    (hdef : ∀ J ∈ CI, J.definition < w.ctx.prog.definitions.length)
    (hCI : ∀ d, 2 * (CI.filter (·.definition = d)).card ≤ 3 * w.ctx.prog.framesOf A L.rows d) :
    (globObjs w A CI X pb ∪ X.biUnion routeObjs).card ≤ Hglob w.ctx.prog A L.rows :=
  (globRoute_card_le12 E hch hreq hX hs hrows CI pb hpb hdef hCI).trans (hglob12_le _ _ _)

/-- **`globRoute_card_le` from the walk** (the form of `globObjs_card_le_walk`): the canonical
instances are instances of the walks whose roots are the first of the roots met `T`, under the
first root met of each class of a table the run keeps (`GoodMet`), whatever roots `X` the walks met
on the way, with the root above each the empty key or a root on it. -/
theorem globRoute_card_le_two (E : Env w A L) (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hreq : ReqRowsIn r L.rows) {T : List Key} (hGM : GoodMet w T) {X : Finset Key}
    (hX : RootsWay w A r (firstMet w T) X) (hs : ∀ R ∈ X, Sited w R)
    (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows) (CI : Finset Instance)
    (hCI : ∀ J ∈ CI, QueryWorld.WalkInst w J ∧ QueryWorld.RootsFirst w T J.path)
    (pb : Key → Nat) (hpb : ∀ R ∈ X, pb R = 0 ∨ RootAt R (pb R)) :
    (globObjs w A CI X pb ∪ X.biUnion routeObjs).card ≤ hglob12 w.ctx.prog A L.rows := by
  have hch := firstMet_choice E (goodMet_roots hGM)
  have hok : ∀ J ∈ CI, KeyOK w A r (firstMet w T) J.path :=
    fun J hJ => walkInst_keyOK E hrq (hCI J hJ).1 (hCI J hJ).2
  refine globRoute_card_le12 E hch hreq hX hs hrows CI pb hpb (fun J hJ => ?_)
    (walkInsts_card_le_two E hch hreq CI (fun J hJ => (hCI J hJ).1) hok)
  exact (ck_cases E (hok J hJ) (walkInst_site E (hCI J hJ).1)).1

/-- **`globRoute_card_le_two` within `Hglob`.** -/
theorem globRoute_card_le_walk (E : Env w A L) (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hreq : ReqRowsIn r L.rows) {T : List Key} (hGM : GoodMet w T) {X : Finset Key}
    (hX : RootsWay w A r (firstMet w T) X) (hs : ∀ R ∈ X, Sited w R)
    (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows) (CI : Finset Instance)
    (hCI : ∀ J ∈ CI, QueryWorld.WalkInst w J ∧ QueryWorld.RootsFirst w T J.path)
    (pb : Key → Nat) (hpb : ∀ R ∈ X, pb R = 0 ∨ RootAt R (pb R)) :
    (globObjs w A CI X pb ∪ X.biUnion routeObjs).card ≤ Hglob w.ctx.prog A L.rows :=
  (globRoute_card_le_two E hrq hreq hGM hX hs hrows CI hCI pb hpb).trans (hglob12_le _ _ _)

end Lemma.Link.RoomCount
