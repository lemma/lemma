module
public import Proofs.Query.RoomLedgerWalkGlobRetry

/-! The room of the walks, route B (rw-run-6): **the choice of `CI T` and `Xr T` of `UnivRun`**.

`walkCI w T` is the set of the instances of the walks (`WalkInst`) whose roots are the first of the
table `T` with their keys (`RootsFirst`), finite by `walkInsts_finite`. It is both what
`UnivRun.robj_card` takes (`walkCI_sub`) and what `walkGCover_of_univRun` takes (`walkCI_cover`).

`walkXr w A r N T` is the set of the roots `κ ++ [label l, position 0]`, sited, with at most `N`
rows, whose path `κ` is `PathOK` and whose roots are roots of the world with at most `rowLimit`
rows, each the first of `T` with its key (`RootIn`). It is finite (every finite subset is a
`RootsWay` set under the first roots of the roots of `T`, so at most `Sw`, `roots_card_le`),
grows with the table (`walkXr_mono`, so `Univ.reachedMono` holds), is a `RootsWay` set under
`firstMet w T` with sited roots of at most `N` rows (`walkXr_way`, what `UnivRun.robj_card` and
`UnivRun.reached_card` take), and holds every root a global walk meets under `T`
(`globalRoot_mem_walkXr`), so `GlobRootsReached` holds when `U.reached T = walkXr .. T`
(`globRootsReached_of`).

The keys of `zero_to_one` of an instance of the walks (`ZCover`) are keys of the instances of
`walkCI w T` on its way (`zcover_of_walkCI`): every nonempty prefix of `zeroToOne I.path` is the
key of `zeroToOne J.path` or its part before the last of an instance `J` that `AInstanceAt` passes
on the way to `I`, itself an instance of the walks with its roots first in `T`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomUnit Lemma.Ir.Hnf Lemma.Link.RoomLedger Lemma.Ir.Room
  Lemma.Link.RoomCount Lemma.Link.QueryMust

variable {w : World} {A : Annotations} {L : Limits} {r : Key → Option ReqVal}

/-! ## The instances of the walks under a table -/

/-- **`CI T`**: the instances of the walks whose roots are the first of `T` with their keys. -/
noncomputable def walkCI (w : World) (T : List Key) : Finset Instance :=
  if h : (WalkInsts w).Finite then h.toFinset.filter (fun J => RootsFirst w T J.path) else ∅

theorem mem_walkCI (E : Demand.Env w A L) {T : List Key} {J : Instance} :
    J ∈ walkCI w T ↔ WalkInst w J ∧ RootsFirst w T J.path := by
  unfold walkCI
  split
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  · exact absurd (walkInsts_finite E) ‹_›

/-- `UnivRun.robj_card`'s `hCI` at `CI := walkCI w`. -/
theorem walkCI_sub (E : Demand.Env w A L) (T : List Key) :
    ∀ J ∈ walkCI w T, WalkInst w J ∧ RootsFirst w T J.path :=
  fun _ hJ => (mem_walkCI E).mp hJ

/-- `walkGCover_of_univRun`'s `hCI` at `CI := walkCI w`. -/
theorem walkCI_cover (E : Demand.Env w A L) (G : List Key → Prop) :
    ∀ T' I, G T' → WalkInst w I → RootsFirst w T' I.path → I ∈ walkCI w T' :=
  fun _ _ _ hw hr => (mem_walkCI E).mpr ⟨hw, hr⟩

/-! ## The roots charged against a table -/

/-- **A root charged against the table `T`**: sited, at most `N` rows, of the form
`κ ++ [label l, position 0]` with `κ` `PathOK` and the roots of `κ` roots of the world with at most
`rowLimit` rows, each the first of `T` with its key. -/
def RootIn (w : World) (A : Annotations) (r : Key → Option ReqVal) (N : Nat) (T : List Key)
    (R : Key) : Prop :=
  Sited w R ∧ Key.rows R ≤ N ∧ ∃ κ l, R = κ ++ [.label l, .position 0] ∧ PathOK w A r κ ∧
    ∀ n, RootAt κ n → (∃ dd, IsRoot w (κ.take n) dd) ∧ Key.rows (κ.take n) ≤ w.rowLimit ∧
      T.find? (fun y => decide (SameKey w (κ.take n) y)) = some (κ.take n)

theorem rootIn_mono {N : Nat} {T T' : List Key} (hT : T <+: T') {R : Key}
    (h : RootIn w A r N T R) : RootIn w A r N T' R := by
  obtain ⟨h1, h2, κ, l, e, hp, hr⟩ := h
  refine ⟨h1, h2, κ, l, e, hp, fun n hn => ?_⟩
  obtain ⟨a, b, c⟩ := hr n hn
  exact ⟨a, b, find_of_prefix hT c⟩

/-- A `PathOK` key whose roots are the first of `M` is `KeyOK` under the first roots met of `M`. -/
theorem keyOK_of_find {M : List Key} {κ : Key} (hp : PathOK w A r κ)
    (hr : ∀ n, RootAt κ n → (∃ dd, IsRoot w (κ.take n) dd) ∧ Key.rows (κ.take n) ≤ w.rowLimit ∧
      M.find? (fun y => decide (SameKey w (κ.take n) y)) = some (κ.take n)) :
    KeyOK w A r (firstMet w M) κ :=
  ⟨fun n hn => let ⟨a, b, c⟩ := hr n hn; ⟨a, firstMet_find c, b⟩, hp.req, hp.opn⟩

/-- The first of a list with `q` is the first of the part of the list with `p`, when it has `p`. -/
theorem find_filter_of {p q : Key → Bool} {T : List Key} {x : Key} (h : T.find? q = some x)
    (hp : p x = true) : (T.filter p).find? q = some x := by
  induction T with
  | nil => simp at h
  | cons a t ih =>
    by_cases hq : q a = true
    · rw [List.find?_cons_of_pos hq] at h
      cases h
      rw [List.filter_cons_of_pos hp, List.find?_cons_of_pos hq]
    · rw [List.find?_cons_of_neg hq] at h
      by_cases hpa : p a = true
      · rw [List.filter_cons_of_pos hpa, List.find?_cons_of_neg hq]
        exact ih h
      · rw [List.filter_cons_of_neg hpa]
        exact ih h

/-- **The roots charged against a table are finitely many**: a finite set of them is a `RootsWay`
set under the first roots met of the roots of `T`, so at most `Sw` (`roots_card_le`). -/
theorem rootIn_finite (E : Demand.Env w A L) (hreq : ReqRowsIn r L.rows) (N : Nat)
    (T : List Key) : {R | RootIn w A r N T R}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (Sw w.ctx.prog A L.rows + 1)
  let M := T.filter (fun x => decide (∃ dd, IsRoot w x dd))
  have hch : ClassChoice w (firstMet w M) :=
    firstMet_choice E fun R hR => of_decide_eq_true (List.mem_filter.mp hR).2
  have hX : RootsWay w A r (firstMet w M) t := fun R hR => by
    obtain ⟨-, -, κ, l, e, hp, hr⟩ := ht hR
    refine ⟨κ, l, e, keyOK_of_find hp fun n hn => ?_⟩
    obtain ⟨a, b, c⟩ := hr n hn
    exact ⟨a, b, find_filter_of c (decide_eq_true a)⟩
  have := roots_card_le E hch hreq hX fun R hR => (ht hR).1
  omega

/-- **`Xr T`**: the roots charged against the table `T` (`RootIn`). -/
noncomputable def walkXr (w : World) (A : Annotations) (r : Key → Option ReqVal) (N : Nat)
    (T : List Key) : Finset Key :=
  if h : {R | RootIn w A r N T R}.Finite then h.toFinset else ∅

theorem mem_walkXr (E : Demand.Env w A L) (hreq : ReqRowsIn r L.rows) {N : Nat} {T : List Key}
    {R : Key} : R ∈ walkXr w A r N T ↔ RootIn w A r N T R := by
  unfold walkXr
  split
  · rw [Set.Finite.mem_toFinset]
    rfl
  · exact absurd (rootIn_finite E hreq N T) ‹_›

/-- `Univ.reachedMono` at `reached := walkXr w A r N`. -/
theorem walkXr_mono (E : Demand.Env w A L) (hreq : ReqRowsIn r L.rows) (N : Nat) :
    ∀ T T', T <+: T' → walkXr w A r N T ⊆ walkXr w A r N T' :=
  fun _ _ hT _ hR => (mem_walkXr E hreq).mpr (rootIn_mono hT ((mem_walkXr E hreq).mp hR))

/-- **What `UnivRun.robj_card` and `UnivRun.reached_card` take of `Xr T`**: a `RootsWay` set under
the first roots met of `T`, sited, with at most `N` rows. -/
theorem walkXr_way (E : Demand.Env w A L) (hreq : ReqRowsIn r L.rows) (N : Nat) (T : List Key) :
    RootsWay w A r (firstMet w T) (walkXr w A r N T) ∧ (∀ R ∈ walkXr w A r N T, Sited w R) ∧
      ∀ R ∈ walkXr w A r N T, Key.rows R ≤ N := by
  refine ⟨fun R hR => ?_, fun R hR => ((mem_walkXr E hreq).mp hR).1,
    fun R hR => ((mem_walkXr E hreq).mp hR).2.1⟩
  obtain ⟨-, -, κ, l, e, hp, hr⟩ := (mem_walkXr E hreq).mp hR
  exact ⟨κ, l, e, keyOK_of_find hp hr⟩

/-- A key with a root at `n` is its part before `n - 2` and the label and position `0` there. -/
theorem take_root_eq {κ : Key} {n : Nat} {l : Nat} (h2 : 2 ≤ n)
    (hl : κ[n - 2]? = some (.label l)) (h0 : κ[n - 1]? = some (.position 0)) :
    κ.take n = κ.take (n - 2) ++ [.label l, .position 0] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega] at hl h0 ⊢
  rw [List.take_add_one, List.take_add_one, h0, hl]
  simp

/-- **A root a global walk meets under `T` is charged against `T`** (`RootIn`): it is a root of the
world on the path of an instance `AInstanceAt` reaches at a sited key, whose shorter roots are the
first of `T` with their keys (`GlobalRootAt`); the path is `PathOK` (`worldCheck_kc`). -/
theorem globalRoot_rootIn (E : Demand.Env w A L) (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    {d l : Nat} {T : List Key} {R : Key} (h : GlobalRootAt w d l T R) :
    RootIn w A r L.rows T R := by
  obtain ⟨f, κ, i, rs, n, -, hai, hs, hn, -, hfst, rfl⟩ := h
  obtain ⟨⟨dd, hR⟩, -, hrw⟩ := globalRoot_good E hai hs hn
  have hP : PathOK w A r κ := by
    have h := (aInst_hold E (worldCheck_kc E hrq) hai hs).1.holds.2.2
    rwa [aInst_path hai] at h
  obtain ⟨h2, l0, hl, h0⟩ := hn
  have hlen := (RootAt.le_length ⟨h2, l0, hl, h0⟩)
  refine ⟨sited_iff.mpr ⟨dd, isRoot_site E hR⟩, hrw.trans (le_of_eq E.hyp.rows), κ.take (n - 2),
    l0, take_root_eq h2 hl h0, hP.prefix (List.take_prefix _ _), fun m hm => ?_⟩
  have hml := hm.le_length
  rw [List.length_take, Nat.min_eq_left (by omega)] at hml
  have hmκ : RootAt κ m := by
    have := (rootAt_append (x := κ.drop (n - 2))
      (by rw [List.length_take]; omega)).mpr hm
    rwa [List.take_append_drop] at this
  have htk : (κ.take (n - 2)).take m = κ.take m := by
    rw [List.take_take, Nat.min_eq_left hml]
  rw [htk]
  obtain ⟨a, -, b⟩ := globalRoot_good E hai hs hmκ
  exact ⟨a, b, hfst m hmκ (by omega)⟩

/-- `GlobalRootAt` roots are in `walkXr`. -/
theorem globalRoot_mem_walkXr (E : Demand.Env w A L) (hreq : ReqRowsIn r L.rows)
    (hrq : ∀ k v, w.ctx.req k = some v → r k = some v) {d l : Nat} {T : List Key} {R : Key}
    (h : GlobalRootAt w d l T R) : R ∈ walkXr w A r L.rows T :=
  (mem_walkXr E hreq).mpr (globalRoot_rootIn E hrq h)

/-- **`GlobRootsReached`** when the ledger charges `walkXr` against each table. -/
theorem globRootsReached_of {Λ : Ledg} (E : Demand.Env w A L) (hreq : ReqRowsIn r L.rows)
    (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hU : ∀ T, Λ.U.reached T = walkXr w A r L.rows T) : GlobRootsReached Λ w :=
  fun _ _ T _ _ hR => by
    rw [hU T]
    exact globalRoot_mem_walkXr E hreq hrq hR

/-! ## The keys of `zero_to_one` (`ZCover`) -/

theorem zeroToOne_append' (a b : Key) :
    Demand.zeroToOne (a ++ b) = Demand.zeroToOne a ++ Demand.zeroToOne b := by
  unfold Demand.zeroToOne
  exact List.map_append

theorem zeroToOne_length' (a : Key) : (Demand.zeroToOne a).length = a.length := by
  unfold Demand.zeroToOne
  exact List.length_map _

/-- A prefix of `X ++ Y` is a prefix of `X` or `X ++ Y` up to a length past `X`. -/
theorem prefix_append_cases {k' X Y : Key} (hk : k' <+: X ++ Y) :
    k' <+: X ∨ ∃ m, X.length < m ∧ m ≤ X.length + Y.length ∧ k' = (X ++ Y).take m := by
  by_cases hle : k'.length ≤ X.length
  · exact .inl (List.prefix_of_prefix_length_le hk (List.prefix_append _ _) hle)
  · refine .inr ⟨k'.length, by omega, ?_, List.prefix_iff_eq_take.mp hk⟩
    have := hk.length_le
    rw [List.length_append] at this
    exact this

/-- The roots of a key are the first of `T` with their keys at every prefix. -/
theorem rootsFirst_prefix_key {T : List Key} {p x : Key} (hF : RootsFirst w T (p ++ x)) :
    RootsFirst w T p := fun m hm => by
  have := hF m ((rootAt_append hm.le_length).mpr hm)
  rwa [List.take_append_of_le_length hm.le_length] at this

/-- `zprefix_walkCI` for keys of at most `N` segments. -/
theorem zprefix_walkCI_le (E : Demand.Env w A L) {T : List Key} (N : Nat) :
    ∀ {κ : Key} {I : Instance} {rs : List Place}, κ.length ≤ N → AInstanceAt w κ I rs →
      Sited w κ → RootsFirst w T κ → ∀ k', k' <+: Demand.zeroToOne κ → k' ≠ [] →
        ∃ J ∈ walkCI w T, k' = Demand.zeroToOne J.path ∨
          k' = (Demand.zeroToOne J.path).dropLast := by
  induction N with
  | zero =>
    intro κ I rs hN hai hs hF k' hk hne
    have : κ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact absurd (List.prefix_nil.mp hk) hne
  | succ N ih =>
    intro κ I rs hN hai hs hF k' hk hne
    cases hai with
    | root => exact absurd (List.prefix_nil.mp hk) hne
    | @app p i j n l e rs hi he hm hp =>
      have hJ : I ∈ walkCI w T := (mem_walkCI E).mpr
        ⟨⟨⟨_, by rw [hp]; exact .app hi he hm hp⟩, by rw [hp]; exact hs⟩, by rw [hp]; exact hF⟩
      rw [zeroToOne_append'] at hk
      rcases prefix_append_cases hk with h1 | ⟨m, hm1, hm2, rfl⟩
      · simp only [List.length_append, List.length_cons, List.length_nil] at hN
        exact ih (by omega) hi (sited_prefix hs (aInst_boundary hi)) (rootsFirst_prefix_key hF)
          k' h1 hne
      · refine ⟨I, hJ, .inl ?_⟩
        have hl : (Demand.zeroToOne p ++ Demand.zeroToOne [.application n]).length = m := by
          simp only [List.length_append, zeroToOne_length', List.length_cons, List.length_nil]
            at hm1 hm2 ⊢
          omega
        rw [← hl, List.take_length, hp, zeroToOne_append']
    | @row p i r0 l0 k0 D m0 t rs hi hD hmm hr ht hf hp =>
      have hJ : I ∈ walkCI w T := (mem_walkCI E).mpr
        ⟨⟨⟨_, by rw [hp]; exact .row hi hD hmm hr ht hf hp⟩, by rw [hp]; exact hs⟩,
          by rw [hp]; exact hF⟩
      rw [zeroToOne_append'] at hk
      rcases prefix_append_cases hk with h1 | ⟨m, hm1, hm2, rfl⟩
      · simp only [List.length_append, List.length_cons, List.length_nil] at hN
        exact ih (by omega) hi (sited_prefix hs (aInst_boundary hi)) (rootsFirst_prefix_key hF)
          k' h1 hne
      · simp only [zeroToOne_length', List.length_cons, List.length_nil] at hm1 hm2
        refine ⟨I, hJ, ?_⟩
        rw [hp, zeroToOne_append']
        by_cases hmx : m = p.length + 2
        · refine .inl ?_
          have hl : (Demand.zeroToOne p ++ Demand.zeroToOne [.label l0, .position k0]).length =
              m := by
            simp only [List.length_append, zeroToOne_length', List.length_cons, List.length_nil]
            omega
          rw [← hl, List.take_length]
        · refine .inr ?_
          rw [List.dropLast_eq_take]
          congr 1
          simp only [List.length_append, zeroToOne_length', List.length_cons, List.length_nil]
          omega

/-- **Every nonempty prefix of `zeroToOne κ` of an instance of the walks with its roots first in
`T` is the key `zeroToOne J.path` or its part before the last of an instance `J ∈ walkCI w T`**
that `AInstanceAt` passes on the way. -/
theorem zprefix_walkCI (E : Demand.Env w A L) {T : List Key} {κ : Key} {I : Instance}
    {rs : List Place} (hai : AInstanceAt w κ I rs) (hs : Sited w κ) (hF : RootsFirst w T κ) :
    ∀ k', k' <+: Demand.zeroToOne κ → k' ≠ [] → ∃ J ∈ walkCI w T,
      k' = Demand.zeroToOne J.path ∨ k' = (Demand.zeroToOne J.path).dropLast :=
  zprefix_walkCI_le E κ.length le_rfl hai hs hF

/-- **`ZCover` at every instance of the walks with its roots first in the table**, when
`CI := walkCI w`: the keys are objects of `instObjs` of an instance of `walkCI w T'`, charged
against `T'` (`UnivRun.glob`). -/
theorem zcover_of_walkCI (E : Demand.Env w A L) {U : Univ} {M : Memo} {atOf : Key → ReadAt}
    {ks : List Key} {Xr : List Key → Finset Key} {pb : Key → Nat}
    (hU : QueryClose.UnivRun U w A M atOf ks Xr (walkCI w) pb) (G : List Key → Prop) :
    ∀ T' I, G T' → WalkInst w I → RootsFirst w T' I.path → ZCover U T' I.path := by
  rintro T' I - ⟨⟨rs, hai⟩, hs⟩ hF k' hk hne
  obtain ⟨J, hJ, h⟩ := zprefix_walkCI E hai hs hF k' hk hne
  refine .inr (hU.glob T' (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨J, hJ, ?_⟩)))
  rcases h with rfl | rfl <;> simp [instObjs]

/-- The root instance is in the global walk charge at every table, including the empty table. -/
theorem root_mem_walk_robj (E : Demand.Env w A L) {U : Univ} {M : Memo} {atOf : Key → ReadAt}
    {ks : List Key} {Xr : List Key → Finset Key} {pb : Key → Nat}
    (hU : QueryClose.UnivRun U w A M atOf ks Xr (walkCI w) pb) (T : List Key) :
    SObj.inst (.mk w.ctx.prog.root [] []) ∈ U.robj T := by
  have hr := (mem_walkCI E).mpr (walkInst_root w T)
  exact hU.glob T (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hr, by simp [instObjs]⟩))

/-- A state before a global child root has only shorter roots, all first in the current table. -/
theorem globalPrefix_mem_walkCI (E : Demand.Env w A L) {d l : Nat} {T : List Key} {R : Key}
    (h : GlobalRootAt w d l T R) {i : Nat} (hi : i < R.length) {J : Instance}
    {rs : List Place} (hj : AInstanceAt w (R.take i) J rs) : J ∈ walkCI w T :=
  (mem_walkCI E).mpr (globalPrefix_instance h hi hj)

/-- The root and each application or row read of its exact walk are covered at the pre-insertion
table. The open given supplies the places demanded by this walk. -/
theorem globalWalkCoverAt_of (E : Demand.Env w A L) {U : Univ} {M : Memo} {atOf : Key → ReadAt}
    {ks : List Key} {Xr : List Key → Finset Key} {pb : Key → Nat}
    (u : QueryClose.UnivRun U w A M atOf ks Xr (walkCI w) pb)
    {d l : Nat} {T : List Key} {R : Key} (g : GlobalRootAt w d l T R) (hx : R ∈ Xr T)
    {child : Instance} {reads : List Place} (hc : AInstanceAt w R child reads)
    {s : Finset Place} (places : ∀ π, GlobalSlot w [] T π → GlobalDem w d l π → π ∈ s) :
    WalkCoverAt {U with places := s} w T R := by
  refine ⟨fun _ => Or.inr (root_mem_walk_robj E u T), fun i I hi atI => ?_⟩
  obtain ⟨p, rs, eq, reached⟩ := atI
  change p = R.take i at eq
  subst p
  have path := ainst_path reached
  obtain ⟨wi,roots⟩ := globalPrefix_instance g hi reached
  have inst := globInstCoverAt_of (U := {U with places := s}) (units := []) E (u.glob T) (globalPrefix_mem_walkCI E g hi reached)
    (reads := GlobalDem w d l) (fun π slot h => places π ⟨I,wi,roots,slot⟩ h)
  have next {s} (hs : R[i]? = some s) : R.take i ++ [s] <+: R := by
    have h := List.take_prefix (i + 1) R
    simpa [List.take_add_one, hs] using h
  constructor
  · intro n hn _
    change AppCover ({U with places := s} : Univ) w T I n
    apply inst.2.1
    rintro π ⟨o, e, he, rfl⟩
    exact globalDem_toRoot g (.app reached (next hn) he)
  · intro a ha _
    change RowsCover ({U with places := s} : Univ) w T I a
    refine ⟨fun _ => Or.inr (u.root hx ((rootObjs_cover R).1 _ (path ▸ next ha))), ?_⟩
    intro D m hD hm hr
    have pos : ∃ j, R[i + 1]? = some (.position j) := by
      by_contra! h
      exact no_wat_bad (w := w) (wild := false) hi (ainst_walkable reached)
        (noStep_label ha h) child ⟨R, reads, rfl, hc⟩
    obtain ⟨j, hj⟩ := pos
    have row : ToRoot R (R.take i ++ [.label a, .position j]) := by
      have h := List.take_prefix (i + 1 + 1) R
      simpa [ToRoot, List.take_add_one, ha, hj, List.append_assoc] using h
    apply (inst.2.2 a D m hD hm ?_).2 D m hD hm hr
    rintro π ⟨D', m', hd', hm', hr', hπ⟩
    apply globalDem_toRoot g
    rcases hπ with rfl | ⟨e, F, ht, rfl⟩
    · exact .list reached row hd' hm' hr'
    · exact .elem reached row hd' hm' hr' ht

end Lemma.Link.QueryWorld
