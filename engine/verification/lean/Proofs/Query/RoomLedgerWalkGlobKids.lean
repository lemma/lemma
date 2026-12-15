module
public import Proofs.Query.RoomCountRenGlobSwap
public import Proofs.Query.RoomLedgerWalkGlobChoice
public import Proofs.Query.RustCloseVisitGlobalL
public import Proofs.Query.RoomCountRenRegion
public import Proofs.Query.RoomLedgerWalkRaw

/-! **The children of a global walk covered**
(`ChildrenCover`) and **the cover of the walks** (`WalkGCover`) from the universe of the run, under
choice `CI := walkCI w`, `Xr := walkXr w A r L.rows`, `pb := rootPb`.

`canonical_child` makes keys only when the innermost root `cb` of the child is deeper than the
innermost root `pb` of its parent (`GlobCoverAt`, restated to that in RoomLedgerWalkGlobChild). Then
`cb` is the whole path of the child, a row at the position `0` (`child_root`), the root met
`R = I.path` is a root the global walk meets (`GlobalRootAt`), so a root of `walkXr T`
(`globalRoot_mem_walkXr`), and `pb` is the innermost root of `R` before its last row
(`rootPb_child`). So:

- the key `rel = segs[pb..cb]` and its prefixes are `relObjs rootPb R`, objects of the global walks
  charged against `T` (`UnivRun.glob`): `rel_cover`;
- the keys and the instance `class_root` makes at `R` are `rootObjs w R` (`UnivRun.root`),
  `R ∈ U.reached T` (`UnivRun.reached`), the roots reached under the table with `R` at most
  `Sw ≤ U.rmax` (`UnivRun.reached_card`, `walkXr_way`);
- the table with `R` is a table of the run (`hGc`), so its length and the objects charged against
  it are the counts of the run's tables (`hGl`, `hGo`);
- the representative belongs to the post-table. Its argument-free instance is one of
  that root's objects in `TabCover`.

`pb := rootPb` also meets `UnivRootsQ`'s `pb R = 0 ∨ RootAt R (pb R)` (`rootPb_cases`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomUnit Lemma.Ir.Hnf Lemma.Link.RoomLedger Lemma.Ir.Room
  Lemma.Link.RoomCount Lemma.Link.QueryMust

/-! ## The innermost root as a function, and `pb` -/

/-- **`pb` of the universe** (the first representative choice): the innermost root of a root before its last row, the
root of the parent from which `canonical_child` makes the key `rel` of the root. -/
noncomputable def rootPb (R : Key) : Nat := innerOf R.dropLast

/-- A root of a key is a root of every key that extends it. -/
theorem rootAt_of_prefix {k k' : Key} {n : Nat} (hn : RootAt k n) (hp : k <+: k') : RootAt k' n := by
  obtain ⟨t, rfl⟩ := hp
  exact (rootAt_append hn.le_length).mpr hn

/-- **`UnivRootsQ`'s and `UnivRun.robj_card`'s `hpb`**: `rootPb R` is `0` or a root of `R`. -/
theorem rootPb_cases (R : Key) : rootPb R = 0 ∨ RootAt R (rootPb R) := by
  rcases innermost_innerOf R.dropLast with ⟨h0, -⟩ | ⟨hr, -⟩
  · exact .inl h0
  · exact .inr (rootAt_of_prefix hr (List.dropLast_prefix R))

/-- The roots of `Kp ++ [label l]` are those of `Kp`. -/
theorem rootAt_label_iff {Kp : Key} {l n : Nat} :
    RootAt (Kp ++ [.label l]) n ↔ RootAt Kp n := by
  constructor
  · intro h
    by_cases hle : n ≤ Kp.length
    · exact (rootAt_append hle).mp h
    · have hl := h.le_length
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      obtain ⟨-, -, -, hz⟩ := h
      have hn : n - 1 = Kp.length := by omega
      rw [hn, List.getElem?_append_right (le_refl _)] at hz
      simp at hz
  · intro h
    exact (rootAt_append h.le_length).mpr h

theorem innermost_label {Kp : Key} {l pb : Nat} (h : Innermost Kp pb) :
    Innermost (Kp ++ [.label l]) pb := by
  rcases h with ⟨h0, hn⟩ | ⟨hr, hm⟩
  · exact .inl ⟨h0, fun n hr => hn n (rootAt_label_iff.mp hr)⟩
  · exact .inr ⟨rootAt_label_iff.mpr hr, fun n hn => hm n (rootAt_label_iff.mp hn)⟩

/-- **At a child whose innermost root is deeper than its parent's, `pb` of the root met is the
innermost root of the parent**, and the root met is the whole path of the child. -/
theorem rootPb_child {Kp : Key} {I : Instance}
    (hstep : (∃ n, I.path = Kp ++ [.application n]) ∨ ∃ l j, I.path = Kp ++ [.label l, .position j])
    {pb cb : Nat} (hp : Innermost Kp pb) (hc : Innermost I.path cb) (hlt : pb < cb) :
    I.path.take cb = I.path ∧ rootPb (I.path.take cb) = pb := by
  obtain ⟨hr, hcb, -⟩ := child_root hstep hp hc hlt
  have ht : I.path.take cb = I.path := by rw [hcb, List.take_length]
  refine ⟨ht, ?_⟩
  rw [ht]
  rcases hstep with ⟨n, he⟩ | ⟨l, j, he⟩
  · have hr' : RootAt (Kp ++ [.application n] ++ ([] : List Nat).map Segment.position) cb := by
      simpa [he] using hr
    have h1 := (rootAt_app hr').1
    have h2 : cb = Kp.length + 1 := by rw [hcb, he]; simp
    omega
  · have hd : I.path.dropLast = Kp ++ [.label l] := by
      rw [he]
      simp
    unfold rootPb
    rw [hd]
    exact innermost_unique (innermost_innerOf _) (innermost_label hp)

/-! ## The key `rel` -/

variable {w : World} {A : Annotations} {L : Limits} {r : Key → Option ReqVal}

/-- **The prefixes of `rel` are objects of the global walks under `T`**: `relObjs rootPb R` of the
root met `R ∈ walkXr T`. -/
theorem rel_cover (E : Demand.Env w A L) (hreq : ReqRowsIn r L.rows)
    (hrq : ∀ k v, w.ctx.req k = some v → r k = some v) {U : Univ} {M : Memo}
    {atOf : Key → ReadAt} {ks : List Key}
    (hU : QueryClose.UnivRun U w A M atOf ks (walkXr w A r L.rows) (walkCI w) rootPb)
    {d l : Nat} {T : List Key} {Kp : Key} {I : Instance}
    (hstep : (∃ n, I.path = Kp ++ [.application n]) ∨ ∃ l j, I.path = Kp ++ [.label l, .position j])
    {pb cb : Nat} (hp : Innermost Kp pb) (hc : Innermost I.path cb) (hlt : pb < cb)
    (hGR : GlobalRootAt w d l T (I.path.take cb)) :
    ∀ k', k' <+: (I.path.drop pb).take (cb - pb) → k' ≠ [] → SObj.key k' ∈ U.robj T := by
  intro k' hk hne
  obtain ⟨ht, hpb⟩ := rootPb_child hstep hp hc hlt
  have hX := globalRoot_mem_walkXr E hreq hrq hGR
  have hrel : SObj.key k' ∈ relObjs rootPb (I.path.take cb) := by
    unfold relObjs
    rw [hpb, List.drop_take]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨k', mem_inits_tail hk hne, rfl⟩)
  exact hU.glob T (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hX, hrel⟩))

/-! ## The root met -/

/-- The regional memo cover for a general renaming of a row-root child, used by
`RoomCountRenGlobSwapRun` to count both subobjects. -/
def GlobSwapMemo (U : Univ) (w : World) (d l : Nat) (G : List Key → Prop) : Prop :=
  ∀ (T : List Key) (I : Instance) (rs : List Place), G T → AInstanceAt w I.path I rs →
    Sited w I.path → GlobalRootAt w d l T I.path →
    firstMet w (ins w T I.path) I.path ≠ I.path →
    ∀ o, SubStar (.inst I) o → (s(I.path, firstMet w (ins w T I.path) I.path), o) ∈ U.memo

/-- The class of a root in the table with it is met: its first root is in the table, with its key. -/
theorem firstMet_ins_mem (T : List Key) (R : Key) :
    firstMet w (ins w T R) R ∈ ins w T R ∧ SameKey w R (firstMet w (ins w T R) R) := by
  obtain ⟨x, hx, hk⟩ := inT_ins_self (w := w) T R
  have hne : ((ins w T R).find? (fun y => decide (SameKey w R y))).isSome := by
    rw [List.find?_isSome]
    exact ⟨x, hx, decide_eq_true hk⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hne
  rw [firstMet_find hz]
  exact ⟨List.mem_of_find?_eq_some hz,
    of_decide_eq_true (List.find?_some (p := fun y => decide (SameKey w R y)) hz)⟩

/-- **A root of a good table, with as many rows as a sited root of at most `L.rows` rows, is at most
`Kq` long.** -/
theorem root_len_kq (E : Demand.Env w A L) {T : List Key} (hG : GoodMet w T) {x : Key}
    (hx : x ∈ T) (hrows : Key.rows x ≤ L.rows) : x.length ≤ Kq w.ctx.prog A L.rows := by
  obtain ⟨⟨dd, hd⟩, -, -⟩ := hG x hx
  obtain ⟨-, -, -, -, -, h⟩ := sited_root_len E (sited_iff.mpr ⟨dd, isRoot_site E hd⟩) hd.shape hrows
  exact h

/-- **The root met at a child is covered** (`ChildRootCover`), at a table of `G` that holds the
counts of the run's tables (`hGl`, `hGo`). The walk uses places of the open given at the current
table (`hPlaces`), and its representative is covered at the post-table (`hTab`). -/
theorem childRootCover_of (E : Demand.Env w A L) (hreq : ReqRowsIn r L.rows)
    (hrq : ∀ k v, w.ctx.req k = some v → r k = some v) {U : Univ}
    {M : Memo} {atOf : Key → ReadAt} {ks : List Key}
    (hU : QueryClose.UnivRun U w A M atOf ks (walkXr w A r L.rows) (walkCI w) rootPb)
    (hrm : Sw w.ctx.prog A L.rows ≤ U.rmax) {d l : Nat} {G : List Key → Prop}
    (hGM : ∀ T, G T → GoodMet w T)
    (hGc : ∀ T R, G T → GlobalRootAt w d l T R → G (ins w T R))
    (hGl : ∀ T, G T → T.length ≤ Sw w.ctx.prog A L.rows)
    (hGo : ∀ T, G T → (U.robj T).card ≤ objectRoom w.ctx.prog A L.rows)
    (hTab : ∀ T, G T → QueryClose.TabCover U w T)
    {T : List Key} (hG : G T) {I : Instance} {rs : List Place} (hai : AInstanceAt w I.path I rs)
    (hsI : Sited w I.path) (hGR : GlobalRootAt w d l T I.path)
    {s : Finset Place} (hPlaces : ∀ π, GlobalSlot w [] T π → GlobalDem w d l π → π ∈ s) :
    ChildRootCover w.ctx.prog A L.rows {U with places := s} w T I I.path := by
  set R := I.path with hRdef
  have hGi : G (ins w T R) := hGc T R hG hGR
  have hGMi := hGM _ hGi
  have hX := globalRoot_mem_walkXr E hreq hrq hGR
  obtain ⟨hc1, hc2, hc3⟩ := rootObjs_cover (w := w) R
  refine ⟨hGMi, ⟨globalWalkCoverAt_of E hU hGR hX hai hPlaces, fun k hk => hU.root hX (hc1 k hk),
    fun k hk => hU.root hX (hc2 k hk), fun dd hdd => hU.root hX (hc3 dd hdd), ?_, ?_⟩,
    hGl _ hGi, hGo _ hGi, ?_⟩
  · rw [hU.reached T]
    exact hX
  · have hw := walkXr_way E hreq L.rows (ins w T R)
    exact (hU.reached_card E hreq hGMi hw.1 hw.2.1).trans hrm
  · obtain ⟨hm, hk⟩ := firstMet_ins_mem (w := w) T R
    obtain ⟨dd, hI, hsite⟩ := walk_root_instance E hai hsI hGR
    apply hTab _ hGi _ hm
    exact (rootObjs_cover _).2.2 _ (hk.1.symm.trans (congrArg Instance.definition hI ▸ hsite))

/-! ## `ChildrenCover` -/

/-- **`ChildrenCover` from the universe of the run** under the first representative choice, at every instance `Kp`
of a walk, over the tables `G` of the run. -/
theorem childrenCover_of (E : Demand.Env w A L) (hreq : ReqRowsIn r L.rows)
    (hrq : ∀ k v, w.ctx.req k = some v → r k = some v) {U : Univ}
    {M : Memo} {atOf : Key → ReadAt} {ks : List Key}
    (hU : QueryClose.UnivRun U w A M atOf ks (walkXr w A r L.rows) (walkCI w) rootPb)
    (hrm : Sw w.ctx.prog A L.rows ≤ U.rmax) {d l : Nat} {G : List Key → Prop}
    (hGM : ∀ T, G T → GoodMet w T)
    (hGc : ∀ T R, G T → GlobalRootAt w d l T R → G (ins w T R))
    (hGl : ∀ T, G T → T.length ≤ Sw w.ctx.prog A L.rows)
    (hGo : ∀ T, G T → (U.robj T).card ≤ objectRoom w.ctx.prog A L.rows)
    (hTab : ∀ T, G T → QueryClose.TabCover U w T)
    (Kp : Key) : ChildrenCover w.ctx.prog A L.rows U w d l G Kp := by
  intro T I rs hG hai hsI hstep s hPlaces pb cb hp hc hlt hGR
  obtain ⟨ht, -⟩ := rootPb_child hstep hp hc hlt
  refine ⟨?_, fun k' hk hne => .inr (rel_cover E hreq hrq hU hstep hp hc hlt hGR k' hk hne)⟩
  rw [ht] at hGR ⊢
  exact childRootCover_of E hreq hrq hU hrm hGM hGc hGl hGo hTab hG hai hsI hGR hPlaces

/-! ## `WalkGCover` -/

/-- **The cover of the walks over the tables `G` of the run** (`WalkGCover`, what
`global_reads_of_L` and `globLedger_holds` take) from the universe of the run under the first representative choice
(`CI := walkCI w`, `Xr := walkXr w A r L.rows`, `pb := rootPb`, `rmax ≥ Sw`): the instances by
`walkCI_cover`, their prefixes by `zcover_of_walkCI`, their children by `childrenCover_of`; the
physical allowance for each extending table by `fund`, and the table counts by `hGl` and `hGo`. -/
theorem walkGCover_of_run (E : Demand.Env w A L) (hreq : ReqRowsIn r L.rows)
    (hrq : ∀ k v, w.ctx.req k = some v → r k = some v) {U : Univ}
    {M : Memo} {atOf : Key → ReadAt} {ks : List Key}
    (hU : QueryClose.UnivRun U w A M atOf ks (walkXr w A r L.rows) (walkCI w) rootPb)
    (hrm : Sw w.ctx.prog A L.rows ≤ U.rmax) {d l : Nat} {G : List Key → Prop}
    (hGM : ∀ T, G T → GoodMet w T)
    (hGc : ∀ T R, G T → GlobalRootAt w d l T R → G (ins w T R))
    (hGl : ∀ T, G T → T.length ≤ Sw w.ctx.prog A L.rows)
    (hGo : ∀ T, G T → (U.robj T).card ≤ objectRoom w.ctx.prog A L.rows)
    (hTab : ∀ T, G T → QueryClose.TabCover U w T)
    {units : List (Usize × Usize × Usize)}
    {old} (fund : ∀ t, G t → GlobalFunds w.ctx.prog A L.rows w units t old)
    :
    WalkGCover w.ctx.prog A L.rows U w d l G units old :=
  walkGCover_of_univRun E hU fund (walkCI_cover E G)
    (zcover_of_walkCI E hU G)
    fun _ _ _ _ _ => childrenCover_of E hreq hrq hU hrm hGM hGc hGl hGo hTab _

/-! ## The choice in `UnivRootsQ`, the roots of a table, the root of a visited place -/

/-- **The body of `UnivRootsQ` at the first representative choice** (`Xr := walkXr w A r L.rows`,
`CI := walkCI w`, `pb := rootPb`), at every table: `walkXr_way`, `walkCI_sub`, `rootPb_cases`. -/
theorem walkChoice_rootsQ (E : Demand.Env w A L) (hreq : ReqRowsIn r L.rows) (T : List Key) :
    RootsWay w A r (firstMet w T) (walkXr w A r L.rows T) ∧
      (∀ R ∈ walkXr w A r L.rows T, Sited w R) ∧
      (∀ R ∈ walkXr w A r L.rows T, Key.rows R ≤ L.rows) ∧
      (∀ J ∈ walkCI w T, WalkInst w J ∧ RootsFirst w T J.path) ∧
      ∀ R ∈ walkXr w A r L.rows T, rootPb R = 0 ∨ RootAt R (rootPb R) :=
  let h := walkXr_way E hreq L.rows T
  ⟨h.1, h.2.1, h.2.2, walkCI_sub E T, fun R _ => rootPb_cases R⟩

/-- The path and proper roots already suffice before the lookup.
The root itself need not be the representative of its class. -/
theorem root_mem_walkXr (E : Demand.Env w A L) (hreq : ReqRowsIn r L.rows) {T : List Key}
    {R : Key} (root : ∃ dd, IsRoot w R dd) (hok : RootsOK w R)
    (hfx : ∀ n, RootAt R n → n < R.length →
      T.find? (fun y => decide (SameKey w (R.take n) y)) = some (R.take n))
    (hPR : PathOK w A r R) (hrows : Key.rows R ≤ w.rowLimit) :
    R ∈ walkXr w A r L.rows T := by
  refine (mem_walkXr E hreq).mpr ?_
  obtain ⟨dd, hd⟩ := root
  obtain ⟨κ, l, rfl⟩ := hd.shape
  refine ⟨sited_iff.mpr ⟨dd, isRoot_site E hd⟩, hrows.trans (le_of_eq E.hyp.rows), κ, l, rfl,
    hPR.prefix (List.prefix_append κ _), fun n hn => ?_⟩
  have hle := hn.le_length
  have hn' : RootAt (κ ++ [.label l, .position 0]) n := (rootAt_append hle).mpr hn
  have hlt : n < (κ ++ [Segment.label l, Segment.position 0]).length := by simp; omega
  have he : (κ ++ [Segment.label l, Segment.position 0]).take n = κ.take n :=
    List.take_append_of_le_length hle
  have h1 := hok n hn'
  have h2 := hfx n hn' hlt
  rw [he] at h1 h2
  exact ⟨h1, (rows_le_prefix ((List.take_prefix n κ).trans
    (List.prefix_append κ [.label l, .position 0]))).trans hrows, h2⟩

/-- **The roots of a good table whose roots are `PathOK` with at most `rowLimit` rows are roots
charged against it** (`T ⊆ walkXr T`; the facts of `RoomCount.run_paths` for the tables of a run):
`UnivRun.tabCover`'s premise at the first representative choice. -/
theorem table_sub_walkXr (E : Demand.Env w A L) (hreq : ReqRowsIn r L.rows) {T : List Key}
    (hG : GoodMet w T) (hP : ∀ x ∈ T, PathOK w A r x ∧ Key.rows x ≤ w.rowLimit) :
    ∀ R ∈ T, R ∈ walkXr w A r L.rows T := by
  intro R hR
  obtain ⟨root,hok,hfx⟩ := hG R hR
  exact root_mem_walkXr E hreq root hok hfx (hP R hR).1 (hP R hR).2

/-- **The innermost root of a place that canonicalizing ends at is a root charged against the
table** (`VisitRoots`' second clause at the first representative choice): every root of the canonical place is the first
of `T` with its key (`loop_inv`, `FixedIn`), so a root of `T`, so in `walkXr T`
(`table_sub_walkXr`). -/
theorem done_root_walkXr (E : Demand.Env w A L) (hreq : ReqRowsIn r L.rows) {T : List Key}
    (hG : GoodMet w T) (hP : ∀ x ∈ T, PathOK w A r x ∧ Key.rows x ≤ w.rowLimit) {ρ σ : Place}
    (hF : Lemma.Ir.FramesSitedProof.HoldF (Region w) ρ.frame) (hd : Done w T ρ σ) :
    ∀ b, Innermost (Place.path σ) b → 0 < b → (Place.path σ).take b ∈ walkXr w A r L.rows T := by
  intro b hb hb0
  obtain ⟨s, hl, hn⟩ := hd
  have hch := firstMet_choice E (goodMet_roots hG)
  have hfx := (loop_inv E hG hch hl hF (fixedIn_zero T _)).2.1
  have hr : RootAt (Place.path σ) b := by
    rcases hb with ⟨h0, -⟩ | ⟨hr, -⟩
    · omega
    · exact hr
  exact table_sub_walkXr E hreq hG hP _ (List.mem_of_find?_eq_some (hfx b hr (hn b hr)))

/-! ## `GlobLedger` at the open `given` of the run of an entry -/

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {wid : Bool}

/-- **`GlobLedgerRun` holds**: `global_reads_L` with the cover of
the walks over the tables of the call from `walkGCover_of_run`, under the universe of the run in
choice (`hU`: `Xr := walkXr w A r L.rows`, `CI := walkCI w`, `pb := rootPb`), `Sw ≤ U.rmax`,
and the counts of the tables of the run of `π₀` (`hGl`: `run_roots_query`; `hGo`:
`RunLedger.robj`); the counts of the `Globals` by `glob_counts_at`, with `GlobRootsReached` from the
choice (`globRootsReached_of`). The input balance and the retry prefix supply the actual lookup
budget. The suspension callback returns a physical step and its restart invariant. -/
theorem globLedgerRun_holds {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {r : Key → Option ReqVal} (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hrr : ReqRowsIn r L.rows)
    (hc : WCtx nodes ctx w) (hpr : WfProgram ctx.program)
    (hann : AnnRep ctx.annotations w.ctx.prog w.ctx.ann)
    (hwann : WfAnnotations ctx.annotations) (hnodes : nodes = ctx.program.exprs.nodes.val)
    (hReach : wid = true → WorldCheck w A' (Reach w))
    (hAR : Annotations.Representable w.ctx.prog w.ctx.ann) (hH : w.ctx.prog.HnfRoom w.ctx.ann)
    (hΛ : Λ.P = w.ctx.prog ∧ Λ.A = A' ∧ Λ.N = L.rows)
    (h64 : Usize.max = 2 ^ 64 - 1) (hq : w.ctx.prog.queryRoom A' L.rows ≤ roomCap)
    {M : Memo} {atOf : Key → ReadAt} {ks : List Key}
    (hU : QueryClose.UnivRun Λ.U w A' M atOf ks (walkXr w A' r L.rows) (walkCI w) rootPb)
    (hrm : Sw w.ctx.prog A' L.rows ≤ Λ.U.rmax) {π₀ : Place}
    (hg : GoodP w A' π₀) (hF : FramesSitedProof.HoldF (Region w) π₀.frame)
    (hcanon : ∀ T, GoodMet w T →
      FinLe (KCanon .query w (firstMet w T) π₀ (ARec.Rep w)) (Dc w.ctx.prog A' L.rows))
    (hGl : ∀ T, QueryClose.GR w π₀ T → T.length ≤ Sw w.ctx.prog A' L.rows)
    (hGo : ∀ T, QueryClose.GR w π₀ T →
      (Λ.U.robj T).card ≤ objectRoom w.ctx.prog A' L.rows)
    (hTab : ∀ T, QueryClose.GR w π₀ T → QueryClose.TabCover Λ.U w T)
    (met : ∀ t, QueryClose.GR w π₀ t → GoodMet w t)
    (counts : ∀ t, QueryClose.GR w π₀ t → PlaceCounts .query w (firstMet w t) π₀
      (QueryTop.EntryRunRec ctx w wid (QueryClose.GR w π₀)) w.ctx.prog A' L.rows) :
    QueryClose.GlobLedgerRun nodes Λ ctx w wid π₀ := by
  intro inv G Ask W heap ps T d l Dd m hGR hgv hGM hM paid hD hm hGc retry hask
  obtain ⟨Φ, fb, ρ, hdef, hopen, src⟩ := hgv
  obtain ⟨hPe, hAe, hNe⟩ := hΛ
  have hroomG : Ins w.ctx.prog A' L.rows + Gst w.ctx.prog A' L.rows + 2 * S Λ.P Λ.A Λ.N + 4 ≤
      Usize.max := by
    rw [hPe, hAe, hNe]
    exact walk_room_of_queryRoom h64 hq
  have hcov : ∀ {Wx heapx slots tableAtAttempt}, MWorldL nodes Λ ctx w wid G Wx heapx slots tableAtAttempt .physical →
      T <+: tableAtAttempt → ps <+: slots → GlobalRunSlots nodes w d.val l.val ps slots tableAtAttempt →
      ∀ units : List (Usize × Usize × Usize), units.map vals3 =
      (if NUGate w.ctx.prog w.ctx.ann d.val l.val then
        nameableUnits w.ctx.prog w.ctx.ann d.val l.val else []) →
      WalkGCover Λ.P Λ.A Λ.N Λ.U w d.val l.val (fun t => G t ∧ tableAtAttempt <+: t) units slots := by
    intro Wx heapx slots tableAtAttempt state grown kept history units hu
    rw [hPe, hAe, hNe]
    refine walkGCover_of_run E hrr hrq hU hrm (fun t ok => hGM t ok.1)
      (fun t R ok root => ⟨hGc t R ok.1 root,ok.2.trans (ins_prefix ..)⟩)
      (fun T' h => hGl T' (hGR T' h.1).1)
      (fun T' h => hGo T' (hGR T' h.1).1)
      (fun T' h => hTab T' (hGR T' h.1).1) ?_
    · intro t h
      exact paid.walkFunds E met hg hF src hopen grown kept (nodes := nodes) (hdef.symm ▸ history)
        h.2 (hGR t h.1).1 (counts t (hGR t h.1).1) (hdef.symm ▸ hu)
  refine spec_mono (global_reads_L E (by rw [hPe,hAe,hNe]; exact hq) hrq hrr hc hpr hann hwann hnodes hReach hAR
    hH (fun T => Or.inr (root_mem_walk_robj E hU T)) hroomG hGM hD hm hGc hcov retry.2 hask hM retry.1) ?_
  rintro res ⟨ps', T', hS, last, slots, calls, hok⟩
  have hGT := hGM T' hS.stateL.run
  obtain ⟨hensured, hcanonical⟩ := visitOrigin_ens_canon E hGT hg hF (src.prefix hS.tpre)
  have hc' := glob_counts_at E hGM (globRootsReached_of E hrr hrq hU.reached) hS hok (by
    intro P Es hE hPwf hreads
    rw [hPe, hAe, hNe]
    exact globReturnedPlaces_at E (hcanon T' hGT) hensured hcanonical hopen hGT
      (fun _ _ => rfl) hE.1 hPwf (hdef.symm ▸ hreads))
  obtain ⟨P, Es, h1, h2, h3, h4, h5, h6, -, rootAt⟩ := hok
  refine ⟨ps', T', hS, last, ?_, ?_, P, Es, h1, h2, h3, h4, h5, h6, rootAt, hc' P Es h1⟩
  · have size := hc' P Es h1
    rw [hPe,hAe,hNe] at calls size
    exact ⟨A',L.rows,Dd,m,P,Es,hD,hm,hq,calls,h1,size⟩
  exact QueryTop.globalRun_physical E hg hF src hS.tpre hopen (hdef.symm ▸ slots)

end Lemma.Link.QueryWorld
