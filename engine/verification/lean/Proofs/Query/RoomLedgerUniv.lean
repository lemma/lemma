module
public import Proofs.Query.RoomLedgerUnitObjects
public import Proofs.Query.RoomLedgerWalkGlob
public import Proofs.Query.RoomCountReqObjs
public import Proofs.Query.RustCloseVisitInputL
public import Proofs.Room.RouteObjs
public import Proofs.Room.GivenRelCover
public import Proofs.Query.RustCloseVisitLoopL

/-! **the objects of the universe of a run** and the covers
of the keys of the roots.

- `U.obj` holds the request objects and matching wildcard objects and is fixed for the run; the
  objects of the roots and of the global walks are charged against the table of roots met
  (`U.robj T`): `RObjs w A X CI pb`, the objects of the roots `X` (`rootObjs`: their
  prefixes, those of their keys with positions `0` made `1`, the instance at each) and of the global
  walks (`globObjs`), with `X = Xr T` and `CI = CI T` given per table. `UnivRun U ..` says so. It
  gives `LedgOk.reqSub` (`UnivRun.reqSub`), `UnivFits.obj` (`UnivRun.obj_card`) and the field
  `LedgerInv.robj` for a table (`UnivRun.robj_card`, from `globObjs_card_le_walk` and
  `rootObjs_card_le_Hpath`). The roots of the table `reached` are charged per table too
  (`U.reached T = Xr T`), counted by `UnivRun.reached_card` (`roots_card_le`).
- Why the roots are not a fixed part of `U.obj`: the universe is fixed for
  the run, the roots met depend on the order the run meets them. Why `Xr T` holds more than the
  roots of `T`: `World::class_root` interns the keys of `zero_to_one(root)` and the
  instance at the root (`make_instance` in `root_reached`) before the root is in the table, and
  `root_reached` may then give a place on the walk with the table unchanged
  (`class_root_ledger_spec`, case `Err`); so `Xr T` must hold the roots the run meets next from `T`
  (`CanonCover`'s `RootCover`, `GlobalRootsCover`).
- `TabCover U w T` (RustCloseBaseL): the objects of every root of the table `T` are charged
  against `T`. The covers of the keys that `close` interns from roots reduce to it: `RootsCover` of
  the places of a `Globals` (`rootsCover_of`, from `PlacesWf`), `EdgesCover` of its edges
  (`edgesCover_of`), both in RustCloseGlobalsL, and the innermost root of a canonical place
  (`done_cover`). `UnivRun` gives `TabCover` for every table whose roots are in `Xr T`
  (`UnivRun.tabCover`).
- `tabCover_run`: every table of a run is covered, from `AskCover` (the roots a loop meets,
  `CanonCover`'s `RootCover`, `rootObjs_sub_of_cover`) and `GlobalRootsCover` (the roots met at the
  units of a supplied amount, the step `Demand.Run.global`), by `Univ.robjMono`. -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link.RoomLedger Lemma.Link.RoomCount
  Lemma.Link.QueryWorld Lemma.Ir.FramesSitedProof

/-! ## The objects of a run -/

/-- **The objects charged against a table** (form): of the roots `X`
(`rootObjs`), of the global walks over the canonical instances `CI` (`globObjs`), of the edges
to the roots `X` from the empty key or a root on them (`routeObjs`, the keys
`Machine::route` interns, which may span more than one region), and the keys below the roots `X`
at the places `Ps` (`givenRelObjs`, the keys `Machine::visit_given` interns at a free
`given`). -/
noncomputable def RObjs (w : World) (A : Annotations) (X : Finset Key) (CI : Finset Instance)
    (pb : Key → Nat) (Ps : Finset Place) : Finset SObj :=
  X.biUnion (rootObjs w) ∪
    (globObjs w A CI X pb ∪ X.biUnion routeObjs ∪ X.biUnion (givenRelObjs Ps))

/-- **The universe of a run**: the request has its literal objects in `Sreq`, and the
fixed heap also holds the matching objects of its wildcard walks. The
objects charged against a table `T` are `RObjs` of the roots `Xr T`, the canonical instances
`CI T` and the places of the universe (`U.places`). -/
structure UnivRun (U : Univ) (w : World) (A : Annotations) (M : Memo) (atOf : Key → ReadAt)
    (ks : List Key) (Xr : List Key → Finset Key) (CI : List Key → Finset Instance)
    (pb : Key → Nat) : Prop where
  req : U.req = (Sreq w.ctx M atOf ks).toFinset
  obj : ∀ x, x ∈ U.obj ↔ x ∈ U.req ∨ x ∈ UnitObjects w
  robj : ∀ T, U.robj T = RObjs w A (Xr T) (CI T) pb U.places ∪ U.rawRoutes
  /-- The roots reached charged against `T` are the roots `Xr T`. -/
  reached : ∀ T, U.reached T = Xr T

variable {U : Univ} {w : World} {A : Annotations} {M : Memo} {atOf : Key → ReadAt}
  {ks : List Key} {Xr : List Key → Finset Key} {CI : List Key → Finset Instance} {pb : Key → Nat}

/-- **The objects of the request are objects of the universe** (`LedgOk.reqSub`). -/
theorem UnivRun.reqSub (h : UnivRun U w A M atOf ks Xr CI pb) : ∀ o ∈ U.req, o ∈ U.obj := by
  intro o ho
  exact (h.obj o).mpr (.inl ho)

theorem UnivRun.units (h : UnivRun U w A M atOf ks Xr CI pb) : ∀ o ∈ UnitObjects w, o ∈ U.obj :=
  fun o ho => (h.obj o).mpr (.inr ho)

/-- The objects of a root of `Xr T` are charged against `T`. -/
theorem UnivRun.root (h : UnivRun U w A M atOf ks Xr CI pb) {T : List Key} {R : Key}
    (hR : R ∈ Xr T) : rootObjs w R ⊆ U.robj T := by
  intro o ho
  rw [h.robj]
  apply Finset.mem_union_left
  unfold RObjs
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨R, hR, ho⟩)

/-- The objects of the global walks under `T` are charged against `T`. -/
theorem UnivRun.glob (h : UnivRun U w A M atOf ks Xr CI pb) (T : List Key) :
    globObjs w A (CI T) (Xr T) pb ⊆ U.robj T := by
  intro o ho
  rw [h.robj]
  apply Finset.mem_union_left
  unfold RObjs
  exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ ho))

/-- The keys of the edges to the roots of `Xr T` are charged against `T`. -/
theorem UnivRun.route (h : UnivRun U w A M atOf ks Xr CI pb) (T : List Key) :
    (Xr T).biUnion routeObjs ⊆ U.robj T := by
  intro o ho
  rw [h.robj]
  apply Finset.mem_union_left
  unfold RObjs
  exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ ho))

/-- The keys below the roots of `Xr T` at the places of the universe are charged against `T`. -/
theorem UnivRun.given (h : UnivRun U w A M atOf ks Xr CI pb) (T : List Key) :
    (Xr T).biUnion (givenRelObjs U.places) ⊆ U.robj T := by
  intro o ho
  rw [h.robj]
  apply Finset.mem_union_left
  unfold RObjs
  exact Finset.mem_union_right _ (Finset.mem_union_right _ ho)

/-- **`RelCover` from the run** (by `relCover_of`): a place of the universe
whose innermost root, when it has one, is a root of `Xr T`. -/
theorem UnivRun.relCover (h : UnivRun U w A M atOf ks Xr CI pb) {T : List Key} {σ : Place}
    (hσ : σ ∈ U.places)
    (hX : ∀ b, Innermost (Place.path σ) b → 0 < b → (Place.path σ).take b ∈ Xr T) :
    RelCover U T σ :=
  relCover_of (h.given T) hσ hX

/-- **A route covered by the run** (`RouteCover`, from `route_key_mem`): when the root
of the node is the empty key or a root on the path of the read, and every innermost root of the
read is at least as long and a root of `Xr T`, the keys `route` interns are charged against `T`. -/
theorem UnivRun.routeCover (h : UnivRun U w A M atOf ks Xr CI pb) {T : List Key} {b : Nat}
    {ρ : Place} (hb : b = 0 ∨ RootAt ρ.frame.instance.path b)
    (hX : ∀ n, RootAt ρ.frame.instance.path n → (∀ m, RootAt ρ.frame.instance.path m → m ≤ n) →
      b ≤ n ∧ ρ.frame.instance.path.take n ∈ Xr T) :
    RouteCover U T b ρ := by
  intro _ n hn hmax k hk hne
  obtain ⟨hbn, hmem⟩ := hX n hn hmax
  exact Or.inr (h.route T (Finset.mem_biUnion.mpr ⟨_, hmem, route_key_mem hb hbn hk hne⟩))

/-- A root of a key is a root of every key its part up to that root is a prefix of. -/
theorem rootAt_of_take_prefix {k k' : Key} {b : Nat} (hb : RootAt k b) (hp : k.take b <+: k') :
    RootAt k' b := by
  obtain ⟨h2, l, hl, hz⟩ := hb
  have hlen : b ≤ k.length := by
    have := (List.getElem?_eq_some_iff.mp hz).1
    omega
  have ht : k.take b = k'.take b := by
    have e := List.prefix_iff_eq_take.mp hp
    rw [List.length_take_of_le hlen] at e
    exact e
  have hg : ∀ i, i < b → k'[i]? = k[i]? := by
    intro i hi
    rw [← List.getElem?_take_of_lt (l := k') hi, ← ht, List.getElem?_take_of_lt hi]
  exact ⟨h2, l, by rw [hg _ (by omega)]; exact hl, by rw [hg _ (by omega)]; exact hz⟩

/-- **The roots of a visited place in the roots charged against the table** (the
premise left of `RelCover` and `ReadsCover`): the place is a place of the universe, and its
innermost root and the innermost root of each of its own reads, when they have one, are roots of
`Xr T`. -/
def VisitRoots (U : Univ) (w : World) (G : List Key → Prop) (Xr : List Key → Finset Key) (T : List Key) (σ : Place) :
    Prop :=
  σ ∈ U.places ∧ (∀ b, Innermost (Place.path σ) b → 0 < b → (Place.path σ).take b ∈ Xr T) ∧
    ∀ b, Innermost (Place.path σ) b → 0 < b → ∀ ρ, MayReadOwn w σ ρ →
      ∀ Tf π', T <+: Tf → G Tf → Done w Tf ρ π' → ∀ n, RootAt ρ.frame.instance.path n →
      (∀ m, RootAt ρ.frame.instance.path m → m ≤ n) → ρ.frame.instance.path.take n ∈ Xr Tf

/-- **`ReadsCover` from the run**: the root of the node of a visited place (its
innermost root) is the empty key or a root on the path of each of its own reads (`read_below`, the
check of the regions), no longer than the innermost root of the read; so the keys `route` interns
for the read are charged against `T` when that innermost root is a root of `Xr T`
(`UnivRun.routeCover`). -/
theorem UnivRun.readsCover {G : List Key → Prop} (h : UnivRun U w A M atOf ks Xr CI pb) {L : Limits}
    (E : Demand.Env w A L) {T : List Key} {σ : Place} (hF : HoldF (Region w) σ.frame)
    (hX : ∀ b, Innermost (Place.path σ) b → 0 < b → ∀ ρ, MayReadOwn w σ ρ →
      ∀ Tf π', T <+: Tf → G Tf → Done w Tf ρ π' → ∀ n, RootAt ρ.frame.instance.path n →
      (∀ m, RootAt ρ.frame.instance.path m → m ≤ n) → ρ.frame.instance.path.take n ∈ Xr Tf) :
    ReadsCover U w G T σ := by
  intro b hb ρ hρ Tf π' hpre hG hd hpos
  have hlen : ((Place.path σ).take b).length = b :=
    List.length_take_of_le (innermost_le_length hb)
  have hB : (Place.path σ).take b <+: Place.path ρ :=
    read_below E hF (by rw [hlen]; exact hb) (List.take_prefix _ _) hρ
  have hb' : b = 0 ∨ RootAt ρ.frame.instance.path b := by
    rcases hb with ⟨h0, -⟩ | ⟨hr, -⟩
    · exact Or.inl h0
    · exact Or.inr (rootAt_of_take_prefix hr hB)
  apply h.routeCover hb' _ hpos
  intro n hn hmax
  refine ⟨?_, hX b hb hpos ρ hρ Tf π' hpre hG hd n hn hmax⟩
  rcases hb' with h0 | hr
  · omega
  · exact hmax b hr

/-- **`PlaceCover` from the run**: `RelCover` by `UnivRun.relCover`, `ReadsCover` by
`UnivRun.readsCover`, for a visited place whose roots are in `Xr T` (`VisitRoots`). -/
theorem UnivRun.placeCover {G : List Key → Prop} (h : UnivRun U w A M atOf ks Xr CI pb) {L : Limits}
    (E : Demand.Env w A L) {T : List Key} {σ : Place} (hF : HoldF (Region w) σ.frame)
    (hV : VisitRoots U w G Xr T σ) : PlaceCover U w G T σ :=
  placeCover_of (h.relCover hV.1 hV.2.1) (h.readsCover E hF hV.2.2)

/-- The literal request and its wildcard walks spend distinct parts of the
fixed allowance. Their intersection is charged only once. -/
theorem UnivRun.obj_card_at {cells : Nat} {L : Limits} (h : UnivRun U w A M atOf ks Xr CI pb)
    (units : UnitBudget w A L.rows cells) (hS : (Sreq w.ctx M atOf ks).length ≤ Hsup w.ctx.prog cells) :
    U.obj.card ≤ Hsup w.ctx.prog cells + Hureq w.ctx.prog A L.rows (cells / 24) := by
  obtain ⟨S,exactSet,card⟩ := units
  have eq : U.obj = U.req ∪ S := by
    ext x
    rw [h.obj,Finset.mem_union,exactSet]
  rw [eq,h.req]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add ((List.toFinset_card_le _).trans hS) card)

theorem UnivRun.obj_card {L : Limits} (h : UnivRun U w A M atOf ks Xr CI pb)
    (units : UnitBudget w A L.rows) (hS : (Sreq w.ctx M atOf ks).length ≤ Hsup w.ctx.prog) :
    U.obj.card ≤ Hsup w.ctx.prog + Hureq w.ctx.prog A L.rows :=
  h.obj_card_at (L := L) (cells := reqCap) units hS

/-- **The count of the objects charged against a table** (`LedgerInv.robj`): the roots of `Xr T`
on the way under the first root met of each class of `T` (`RootsWay`), sited and within the rows,
within `Hpath` (`rootObjs_card_le_Hpath`); the canonical instances of `CI T` instances of the walks
with their roots first met in `T`, within `Hglob` with the keys `rel` of the roots, the edges to the
roots and the keys below the roots at the places of the universe (`globRouteGiven_card_le_walk`, under `GivenRelCount`). -/
theorem legacy_robj_card {L : Limits} (E : Env w A L)
    {r : Key → Option ReqVal} (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hreq : ReqRowsIn r L.rows) {T : List Key} (hGM : GoodMet w T)
    (hX : RootsWay w A r (firstMet w T) (Xr T)) (hs : ∀ R ∈ Xr T, Sited w R)
    (hrows : ∀ R ∈ Xr T, Key.rows R ≤ L.rows)
    (hCI : ∀ J ∈ CI T, QueryWorld.WalkInst w J ∧ QueryWorld.RootsFirst w T J.path)
    (hpb : ∀ R ∈ Xr T, pb R = 0 ∨ RootAt R (pb R)) (hc : GivenRelCount w A L U.places (Xr T)) :
    (RObjs w A (Xr T) (CI T) pb U.places).card ≤ Hpath w.ctx.prog A L.rows + Hglob w.ctx.prog A L.rows := by
  unfold RObjs
  have h1 := rootObjs_card_le_Hpath E (firstMet_choice E (goodMet_roots hGM)) hreq hX hs hrows
  have h2 := globRouteGiven_card_le_walk E hrq hreq hGM hX hs hrows (CI T) hCI pb hpb U.places hc
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)

theorem UnivRun.robj_card {L : Limits} (h : UnivRun U w A M atOf ks Xr CI pb) (E : Env w A L)
    {r : Key → Option ReqVal} (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hreq : ReqRowsIn r L.rows) {T : List Key} (hGM : GoodMet w T)
    (hX : RootsWay w A r (firstMet w T) (Xr T)) (hs : ∀ R ∈ Xr T, Sited w R)
    (hrows : ∀ R ∈ Xr T, Key.rows R ≤ L.rows)
    (hCI : ∀ J ∈ CI T, QueryWorld.WalkInst w J ∧ QueryWorld.RootsFirst w T J.path)
    (hpb : ∀ R ∈ Xr T, pb R = 0 ∨ RootAt R (pb R)) (hc : GivenRelCount w A L U.places (Xr T))
    (hraw : U.rawRoutes.card ≤ routeRoom w.ctx.prog A L.rows) :
    (U.robj T).card ≤ objectRoom w.ctx.prog A L.rows := by
  rw [h.robj]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (legacy_robj_card E hrq hreq hGM hX hs hrows hCI hpb hc) hraw)

/-- **The count of the roots reached charged against a table** (`LedgerInv.reachedCard`): the roots of `Xr T`, on the way under the first root met of each class of `T`
(`RootsWay`) and sited, are at most `Sw` (`roots_card_le`). -/
theorem UnivRun.reached_card {L : Limits} (h : UnivRun U w A M atOf ks Xr CI pb) (E : Env w A L)
    {r : Key → Option ReqVal} (hreq : ReqRowsIn r L.rows) {T : List Key} (hGM : GoodMet w T)
    (hX : RootsWay w A r (firstMet w T) (Xr T)) (hs : ∀ R ∈ Xr T, Sited w R) :
    (U.reached T).card ≤ Sw w.ctx.prog A L.rows := by
  rw [h.reached]
  exact roots_card_le E (firstMet_choice E (goodMet_roots hGM)) hreq hX hs

/-! ## The roots of a table covered -/

/-- A table whose roots are in `Xr T` is covered by the universe of the run. -/
theorem UnivRun.tabCover (h : UnivRun U w A M atOf ks Xr CI pb) {T : List Key}
    (hT : ∀ R ∈ T, R ∈ Xr T) : TabCover U w T :=
  fun R hR => h.root (hT R hR)

/-! ## Every table of a run covered -/

/-- **The objects of a root covered for `class_root` (`RootCover`) are charged against the table**:
`rootObjs` holds exactly the keys and the instance `RootCover` asks for. -/
theorem rootObjs_sub_of_cover {Wk : Key → Prop} {T : List Key} {R : Key}
    (h : RootCover U w Wk T R) : rootObjs w R ⊆ U.robj T := by
  obtain ⟨-, h1, h2, h3, -⟩ := h
  intro o ho
  unfold rootObjs at ho
  rcases Finset.mem_union.mp ho with ho | ho
  · rcases Finset.mem_union.mp ho with ho | ho
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ho)
      exact h1 k ((List.mem_inits _ _).mp hk)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ho)
      exact h2 k ((List.mem_inits _ _).mp hk)
  · cases hs : w.ctx.evidence.site (zeroToOne R) with
    | none => simp [hs] at ho
    | some dd =>
      simp only [hs, Finset.mem_singleton] at ho
      rw [ho]
      exact h3 dd hs

/-- **The roots a run meets at the units of a supplied amount are covered** (the step
`Demand.Run.global`: the root of the key of a unit at an instance of the size read): their objects
are charged against the table they are met from. -/
def GlobalRootsCover (U : Univ) (w : World) (Ask : List Key → Place → Prop) : Prop :=
  ∀ (T : List Key) (ρ c : Place) (f : Key × Nat × Nat × Int) (κ : Key) (i : Instance)
    (rs : List Place) (n : Nat), Demand.Run w Ask T → Ask T ρ → Done w T ρ c → UnitKey w c f →
    AInstanceAt w κ i rs → Sited w κ → RootAt κ n → ToUnit f.1 κ →
    (∀ n', RootAt κ n' → n' < n →
      T.find? (fun y => decide (SameKey w (κ.take n') y)) = some (κ.take n')) →
    rootObjs w (κ.take n) ⊆ U.robj T

/-- **Every table of a run is covered**: a root a loop meets from a place asked for is covered by
the model of canonicalizing that place (`AskCover.canon`, `CanonCover`: `RootCover`), a root met at
the units of a supplied amount by `GlobalRootsCover`, each against the table it is met from, and
what is charged against a table is charged against the tables that extend it (`Univ.robjMono`). -/
theorem tabCover_run {nodes : List ir.program.Node} {P : Program} {N : Nat} {wid : Bool}
    {Wk : Key → Prop} {Ask : List Key → Place → Prop}
    (hA : AskCover nodes P A N U w wid Wk (Demand.Run w Ask) Ask) (hg : GlobalRootsCover U w Ask) :
    ∀ T, Demand.Run w Ask T → TabCover U w T := by
  intro T hT
  induction hT with
  | nil => intro R hR; simp at hR
  | @meet T ρ π s n hT hρ hl hf ih =>
    intro R hR
    have hm := U.robjMono _ _ (ins_prefix w T ((Place.path π).take n))
    rcases mem_ins hR with h | rfl
    · exact (ih R h).trans hm
    · obtain ⟨H, -, hCC, hHT, -⟩ := hA.canon T ρ hT hρ
      exact (rootObjs_sub_of_cover (hCC.1 T π s n hHT hl hf).1).trans hm
  | @global T ρ c f κ i rs n hT hρ hd hfu hi hs hn hu hfx ih =>
    intro R hR
    have hm := U.robjMono _ _ (ins_prefix w T (κ.take n))
    rcases mem_ins hR with h | rfl
    · exact (ih R h).trans hm
    · exact (hg T ρ c f κ i rs n hT hρ hd hfu hi hs hn hu hfx).trans hm

end Lemma.Link.QueryClose
