module
public import Proofs.Query.RoomCountWalkObj
public import Proofs.Query.RustWorldGlobalInsts
public import Proofs.Query.RoomCountSupKeys
public import Proofs.Query.RoomCountRun

/-! The room of the walks, route B, layer 5 (rw-run-1): **the objects of the global walks against
`Hglob`** (the premise `hG` of `obj_card_le`, RoomCountWalkObj.lean).

What `global_walk` (world.rs, called by `global_reads_of` inside `compute`) interns, read off the
Rust:
- `global_reads_of`: the root instance (`make_instance(root, 0, [])`);
- per canonical instance `i` walked, `global_children`: the key with every position `0` made `1`
  (`zero_to_one`, `path_of`: the prefixes; the last two parts are new over those of its parent),
  the size frame (`own_sizes`, `make_frame(i, None)`); per application `n` of its definition
  (`global_apps`, `app_children`): the frame `make_frame(i, owner)` and the key
  `path_push(path(i), Application(n))`; per member `l` it reads the rows of (`global_rows`,
  `first_rows`, `rows_place`, `rows_read`, `row_children`): the key `path_push(path(i), Label(l))`
  and the frame `make_frame(i, Some(l))`;
- per child that makes a root (`canonical_child`): the root and the key `from` are prefixes of the
  child's path, which the heap holds; `rel` (the parts from the parent's innermost root to the new
  root, `path_of`) is new: its prefixes; `class_root` and the renamer are counted by `Hpath`
  (`rootObjs`) and `Hren`.

So per canonical instance of `d` at most `4 + 2 * members + 2 * appsOf d` objects (`instObjs`,
the instance itself standing for the root instance), and per root met at most its length
(`relObjs`). `Hglob` gives `Cm * framesOf d * (3 + members + 2 * appsOf d)` per definition: with the
canonical instances of `d` at most `3/2 * framesOf d` (`walkInsts_card_le_two`, from the keys of
the walk: the root, the applications of the parents, at most `2 N` representatives of the roots,
at most `N` request rows, against `framesOf d = .. + 2 N`) the two agree (`globObjs_card_le`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.BoundProof
  Lemma.Ir.FramesSitedProof Lemma.Link.RoomLedger

variable {w : World} {A : Annotations} {L : Limits} {r : Key → Option ReqVal} {ch : Key → Key}

/-! ## The keys of a walk, `3/2` of the frames -/

/-- **A family of keys closed under the parents of applications, each `KeyOK`, has at most
`3/2 * framesOf q` keys of each definition `q`**: the root's `[]` (one, `framesOf root ≥ 1`); the
application keys `κ' ++ [.application n]`, at most `3/2` of the frames of the parents by induction;
the representatives (`2 N`) and the request rows (`N`), `3 N = 3/2 * 2 N`. (`ck_card_le` with the
constant `3/2` in place of `Cm`, for any such family.) -/
theorem keys_card_le_two (E : Env w A L) (hch : ClassChoice w ch) (hreq : ReqRowsIn r L.rows)
    (K : Nat → Finset Key)
    (hok : ∀ q k, k ∈ K q → KeyOK w A r ch k ∧ w.ctx.evidence.site (zeroToOne k) = some q)
    (hcl : ∀ q k k' n p, k ∈ K q → k = k' ++ [.application n] →
      w.ctx.evidence.site (zeroToOne k') = some p → k' ∈ K p) (q : Nat) :
    2 * (K q).card ≤ 3 * w.ctx.prog.framesOf A L.rows q := by
  obtain ⟨ks, hks, hsum⟩ := hreq
  have hsc := E.scope
  have hlt : ∀ q k, k ∈ K q → q < w.ctx.prog.definitions.length := fun q k hk =>
    (ck_cases E (hok q k hk).1 (hok q k hk).2).1
  suffices key : ∀ m q, q < w.ctx.prog.definitions.length →
      w.ctx.prog.definitions.length ≤ w.ctx.prog.dnum A q + m →
      2 * (K q).card ≤ 3 * w.ctx.prog.framesOf A L.rows q by
    by_cases hq : q < w.ctx.prog.definitions.length
    · exact key w.ctx.prog.definitions.length q hq (by omega)
    · have : K q = ∅ := Finset.eq_empty_of_forall_notMem fun k hk => hq (hlt q k hk)
      simp [this]
  intro m
  induction m with
  | zero =>
    intro q hq hle
    have := w.ctx.prog.dnum_lt_length hsc hq
    omega
  | succ m ih =>
    intro q hq hle
    let T1 : Finset Key := if q = w.ctx.prog.root then {[]} else ∅
    let T2 : Finset Key := (w.ctx.prog.definitions.zipIdx.toFinset).biUnion fun x =>
      (appN w.ctx.prog A L.rows x.1 x.2 q).biUnion fun n =>
        (K x.2).image (· ++ [.application n])
    let S3 : Finset Key := (K q).filter fun k =>
      IsRoot w k q ∧ ch k = k ∧ Key.rows k ≤ w.rowLimit
    let nk : Key → Nat := fun k => ((r k).map ReqVal.weight).getD 0
    let T4 : Finset Key := ks.biUnion fun k =>
      (Finset.range (nk k)).image fun j => k ++ [.position (j + 1)]
    let T34 : Finset Key := if w.ctx.prog.RequestRows A q then S3 ∪ T4 else ∅
    have hsub : K q ⊆ T1 ∪ T2 ∪ T34 := by
      intro k hk
      have hs := (hok q k hk).2
      rcases (ck_cases E (hok q k hk).1 hs).2 with ⟨rfl, hr⟩ | ⟨k', n, p, o, args, rfl, hsp, ha⟩ |
          ⟨hR, hc, hrows, hRR⟩ | ⟨k', l, j, n, rfl, hn, hjn, hRR⟩
      · simp [T1, hr]
      · obtain ⟨D, hD, hn, -⟩ := mem_appN E ha
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_biUnion.mpr ⟨(D, p), List.mem_toFinset.mpr
          (List.mem_zipIdx_iff_getElem?.mpr hD), Finset.mem_biUnion.mpr ⟨n, hn, ?_⟩⟩
        exact Finset.mem_image.mpr ⟨k', hcl q _ k' n p hk rfl hsp, rfl⟩
      · refine Finset.mem_union_right _ ?_
        simp only [T34, hRR, ite_true]
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hR, hc, hrows⟩)
      · refine Finset.mem_union_right _ ?_
        simp only [T34, hRR, ite_true]
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k' ++ [.label l],
          hks _ (by rw [hn]; simp), Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, by simp⟩⟩)
        simp only [nk, hn, Option.map_some, Option.getD_some, ReqVal.weight]
        exact hjn
    have h1 : T1.card ≤ if q = w.ctx.prog.root then 1 else 0 := by
      by_cases h : q = w.ctx.prog.root <;> simp [T1, h]
    have h2 : 2 * T2.card ≤ 3 * (w.ctx.prog.definitions.zipIdx.map fun x =>
        ((appOcc w.ctx.prog A L.rows x.1 x.2 q).map (·.2.1)).sum).sum := by
      have hx : ∀ x ∈ w.ctx.prog.definitions.zipIdx.toFinset,
          2 * ((appN w.ctx.prog A L.rows x.1 x.2 q).biUnion fun n =>
            (K x.2).image (· ++ [.application n])).card ≤
          3 * ((appOcc w.ctx.prog A L.rows x.1 x.2 q).map (·.2.1)).sum := by
        intro x hxm
        have hD := List.mem_zipIdx_iff_getElem?.mp (List.mem_toFinset.mp hxm)
        have hle : ∀ n ∈ appN w.ctx.prog A L.rows x.1 x.2 q,
            2 * ((K x.2).image (· ++ [.application n])).card ≤
              3 * w.ctx.prog.framesOf A L.rows x.2 := by
          intro n hn
          have := appN_dnum E hD hn
          exact (Nat.mul_le_mul_left 2 Finset.card_image_le).trans
            (ih x.2 (List.getElem?_eq_some_iff.mp hD).1 (by omega))
        have hb := Finset.card_biUnion_le (s := appN w.ctx.prog A L.rows x.1 x.2 q)
          (t := fun n => (K x.2).image (· ++ [.application n]))
        have hs2 : 2 * ∑ n ∈ appN w.ctx.prog A L.rows x.1 x.2 q,
            ((K x.2).image (· ++ [.application n])).card ≤
            ∑ _n ∈ appN w.ctx.prog A L.rows x.1 x.2 q, 3 * w.ctx.prog.framesOf A L.rows x.2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hle
        rw [Finset.sum_const, smul_eq_mul] at hs2
        have := appN_card_le w.ctx.prog A L.rows x.1 x.2 q
        calc 2 * ((appN w.ctx.prog A L.rows x.1 x.2 q).biUnion fun n =>
              (K x.2).image (· ++ [.application n])).card
            ≤ (appN w.ctx.prog A L.rows x.1 x.2 q).card *
                (3 * w.ctx.prog.framesOf A L.rows x.2) := by omega
          _ = 3 * ((appN w.ctx.prog A L.rows x.1 x.2 q).card *
                w.ctx.prog.framesOf A L.rows x.2) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ this
      calc 2 * T2.card
          ≤ 2 * ∑ x ∈ w.ctx.prog.definitions.zipIdx.toFinset,
              ((appN w.ctx.prog A L.rows x.1 x.2 q).biUnion fun n =>
                (K x.2).image (· ++ [.application n])).card :=
            Nat.mul_le_mul_left 2 Finset.card_biUnion_le
        _ = ∑ x ∈ w.ctx.prog.definitions.zipIdx.toFinset,
              2 * ((appN w.ctx.prog A L.rows x.1 x.2 q).biUnion fun n =>
                (K x.2).image (· ++ [.application n])).card := Finset.mul_sum _ _ _
        _ ≤ ∑ x ∈ w.ctx.prog.definitions.zipIdx.toFinset,
              3 * ((appOcc w.ctx.prog A L.rows x.1 x.2 q).map (·.2.1)).sum := Finset.sum_le_sum hx
        _ = 3 * ∑ x ∈ w.ctx.prog.definitions.zipIdx.toFinset,
              ((appOcc w.ctx.prog A L.rows x.1 x.2 q).map (·.2.1)).sum := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_left 3 (sum_toFinset_le _ _)
    have h34 : T34.card ≤ if w.ctx.prog.RequestRows A q then 3 * L.rows else 0 := by
      by_cases hRR : w.ctx.prog.RequestRows A q
      · simp only [T34, hRR, ite_true]
        refine (Finset.card_union_le _ _).trans ?_
        have h3 : S3.card ≤ 2 * w.rowLimit :=
          reps_card_le hch S3 fun R hR => (Finset.mem_filter.mp hR).2
        have h4 : T4.card ≤ L.rows := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum fun k _ => Finset.card_image_le.trans
            (le_of_eq (Finset.card_range _))).trans ?_
          exact hsum
        rw [E.hyp.rows] at h3
        omega
      · simp [T34, hRR]
    have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [framesOf_eq hsc]
    unfold stepFrames
    have hmid : (w.ctx.prog.definitions.zipIdx.map fun x =>
        ((appOcc w.ctx.prog A L.rows x.1 x.2 q).map (·.2.1)).sum).sum =
        ((w.ctx.prog.definitions.zipIdx).map fun p =>
          ((p.1.roots A p.2).map fun r =>
            ((Expr.occ (w.ctx.prog.framesOf A L.rows p.2) r.2 r.1).filter (isApplyOf q)).map
              (·.2.1)).flatten.sum).sum := by
      congr 1
      exact List.map_congr_left fun x _ => (appOcc_term _ _ _ _ _ _).symm
    rw [hmid] at h2
    split_ifs at h1 h34 ⊢ <;> omega

/-! ## The canonical instances of a walk, `3/2` of the frames -/

/-- The definition of an instance of the walks is that of the site of its path with every
position `0` made `1`. -/
theorem walkInst_site (E : Env w A L) {J : Instance} (hJ : QueryWorld.WalkInst w J) :
    w.ctx.evidence.site (zeroToOne J.path) = some J.definition := by
  obtain ⟨⟨rs, hai⟩, hs⟩ := hJ
  obtain ⟨dd, hdd⟩ := sited_iff.mp hs
  rw [(chain_good E hai hs).2.2.1 dd (zeroToOne J.path) (matches_zeroToOne _) hdd]
  exact hdd

/-- **The path of an instance of the global walks whose roots are the first met is `KeyOK`**
(rw-run-2, job 1) under the first root met of each class (`firstMet T`): its roots are roots of the
world with at most `rowLimit` rows (`globalRoot_good`) and their own representatives
(`RootsFirst`); its rows at positions other than `0` are rows the request gives and the member of
each of its rows is open to the request, since `AInstanceAt` reaches it at a sited key, where the
world keeps the check of the paths (`worldCheck_kc`, `aInst_hold`). -/
theorem walkInst_keyOK (E : Env w A L) (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    {T : List Key} {J : Instance} (hW : QueryWorld.WalkInst w J)
    (hF : QueryWorld.RootsFirst w T J.path) : KeyOK w A r (firstMet w T) J.path := by
  obtain ⟨⟨rs, hai⟩, hs⟩ := hW
  have hP : PathOK w A r J.path := (aInst_hold E (worldCheck_kc E hrq) hai hs).1.holds.2.2
  refine ⟨fun n hn => ?_, hP.req, hP.opn⟩
  obtain ⟨h1, -, h3⟩ := globalRoot_good E hai hs hn
  exact ⟨h1, firstMet_find (hF n hn), h3⟩

/-- **The canonical instances of a global walk of each definition `q` are at most
`3/2 * framesOf q`**, when they are instances of the walks (`WalkInst`) whose paths are `KeyOK`
(their roots are the representatives of their classes, with at most `N` rows; their other rows are
rows the request gives; the member of each row is open to the request). An instance of the walks is
the only one at its path (`aInst_unique`), so they are counted by their paths; the keys counted
are the prefixes of their paths at sites (`keys_card_le_two`), a family closed under the parents of
applications since a prefix of a prefix is one (rw-run-2: no parent closure of the walk needed). -/
theorem walkInsts_card_le_two (E : Env w A L) (hch : ClassChoice w ch)
    (hreq : ReqRowsIn r L.rows) (CI : Finset Instance)
    (hW : ∀ J ∈ CI, QueryWorld.WalkInst w J) (hok : ∀ J ∈ CI, KeyOK w A r ch J.path) (q : Nat) :
    2 * (CI.filter (·.definition = q)).card ≤ 3 * w.ctx.prog.framesOf A L.rows q := by
  let K : Nat → Finset Key := fun q =>
    (CI.biUnion fun J => J.path.inits.toFinset).filter
      fun k => w.ctx.evidence.site (zeroToOne k) = some q
  have hK : ∀ q k, k ∈ K q → (∃ J ∈ CI, k <+: J.path) ∧
      w.ctx.evidence.site (zeroToOne k) = some q := by
    intro q k hk
    obtain ⟨hk, hs⟩ := Finset.mem_filter.mp hk
    obtain ⟨J, hJ, hkJ⟩ := Finset.mem_biUnion.mp hk
    exact ⟨⟨J, hJ, List.mem_inits _ _ |>.mp (List.mem_toFinset.mp hkJ)⟩, hs⟩
  have hinj : Set.InjOn (·.path) (CI.filter (·.definition = q) : Set Instance) := by
    intro J1 h1 J2 h2 he
    have h1' := (Finset.mem_filter.mp h1).1
    have h2' := (Finset.mem_filter.mp h2).1
    obtain ⟨⟨rs1, ha1⟩, hs1⟩ := hW J1 h1'
    obtain ⟨⟨rs2, ha2⟩, -⟩ := hW J2 h2'
    have he' : J2.path = J1.path := he.symm
    rw [he'] at ha2
    exact aInst_unique E J1.path.length le_rfl ha1 ha2 hs1
  have hsub : (CI.filter (·.definition = q)).image (·.path) ⊆ K q := by
    intro k hk
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hJ, hd⟩ := Finset.mem_filter.mp hJ
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨J, hJ, List.mem_toFinset.mpr
      ((List.mem_inits _ _).mpr (List.prefix_refl _))⟩, ?_⟩
    rw [walkInst_site E (hW J hJ), hd]
  have hcard : ((CI.filter (·.definition = q)).image (·.path)).card =
      (CI.filter (·.definition = q)).card := Finset.card_image_of_injOn hinj
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  refine (Nat.mul_le_mul_left 2 hle).trans
    (keys_card_le_two E hch hreq K (fun q k hk => ?_) (fun q k k' n p hk he hs => ?_) q)
  · obtain ⟨⟨J, hJ, hkJ⟩, hs⟩ := hK q k hk
    exact ⟨(hok J hJ).prefix hkJ, hs⟩
  · obtain ⟨⟨J, hJ, hkJ⟩, -⟩ := hK q k hk
    have hk'J : k' <+: J.path := (he ▸ List.prefix_append k' _).trans hkJ
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨J, hJ, List.mem_toFinset.mpr
      ((List.mem_inits _ _).mpr hk'J)⟩, hs⟩

/-! ## The objects of the global walks -/

/-- The names of the applications of the definition `d`, one per occurrence (`appsOf`). -/
noncomputable def appNames (P : Program) (A : Annotations) (d : Nat) : List Nat :=
  match P.definitions[d]? with
  | some D => ((D.occs A d 0).filter fun o => o.1 matches .apply _ _ _).map fun o => nameOf o.1
  | none => []

theorem appNames_length (P : Program) (A : Annotations) (d : Nat) :
    (appNames P A d).length = appsOf P A d := by
  unfold appNames appsOf
  cases P.definitions[d]? with
  | none => rfl
  | some D => simp only [List.length_map]; rfl

/-- The labels of the members of the definition `d`. -/
noncomputable def memLabels (P : Program) (d : Nat) : List Nat :=
  ((P.definitions[d]?).map fun D => D.members.map (·.label)).getD []

theorem memLabels_length (P : Program) (d : Nat) :
    (memLabels P d).length = ((P.definitions[d]?).map (·.members.length)).getD 0 := by
  unfold memLabels
  cases P.definitions[d]? with
  | none => rfl
  | some D => exact List.length_map _

/-- The frame of the application `n` of an instance (`make_frame(i, owner)`). -/
noncomputable def appFrames (w : World) (J : Instance) (n : Nat) : Finset SObj :=
  match w.ctx.evidence.application J.definition n with
  | some (o, _) => {SObj.frame (J.frameOf o)}
  | none => ∅

theorem appFrames_card (w : World) (J : Instance) (n : Nat) : (appFrames w J n).card ≤ 1 := by
  unfold appFrames
  split <;> simp

/-- **The objects `global_walk` interns at a canonical instance `J`**: the instance (the root
instance of `global_reads_of` at the root), its path with the positions `0` made `1` and the part
before its last (the parts `zero_to_one` adds over its parent), its size frame, per member the frame
of its list and its key (`rows_place`, `rows_read`), per application its frame and key
(`app_children`). -/
noncomputable def instObjs (w : World) (A : Annotations) (J : Instance) : Finset SObj :=
  ({SObj.inst J, .key (zeroToOne J.path), .key (zeroToOne J.path).dropLast,
      .frame J.sizeFrame} : Finset SObj) ∪
    ((memLabels w.ctx.prog J.definition).toFinset.biUnion fun l =>
      ({SObj.frame (J.frame l), .key (J.path ++ [.label l])} : Finset SObj)) ∪
    ((appNames w.ctx.prog A J.definition).toFinset.biUnion fun n =>
      insert (SObj.key (J.path ++ [.application n])) (appFrames w J n))

/-- The objects of a canonical instance of `d` are at most `4 + 2 * members + 2 * appsOf d`. -/
theorem instObjs_card (w : World) (A : Annotations) (J : Instance) :
    (instObjs w A J).card ≤ 4 +
      2 * ((w.ctx.prog.definitions[J.definition]?).map (·.members.length)).getD 0 +
      2 * appsOf w.ctx.prog A J.definition := by
  unfold instObjs
  have h1 : ({SObj.inst J, .key (zeroToOne J.path), .key (zeroToOne J.path).dropLast,
      .frame J.sizeFrame} : Finset SObj).card ≤ 4 := Finset.card_le_four
  have h2 : ((memLabels w.ctx.prog J.definition).toFinset.biUnion fun l =>
      ({SObj.frame (J.frame l), .key (J.path ++ [.label l])} : Finset SObj)).card ≤
      (memLabels w.ctx.prog J.definition).toFinset.card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => Finset.card_le_two
  have h3 : ((appNames w.ctx.prog A J.definition).toFinset.biUnion fun n =>
      insert (SObj.key (J.path ++ [.application n])) (appFrames w J n)).card ≤
      (appNames w.ctx.prog A J.definition).toFinset.card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ fun n _ =>
      (Finset.card_insert_le _ _).trans (by have := appFrames_card w J n; omega)
  have h4 := List.toFinset_card_le (memLabels w.ctx.prog J.definition)
  have h5 := List.toFinset_card_le (appNames w.ctx.prog A J.definition)
  rw [memLabels_length] at h4
  rw [appNames_length] at h5
  have hu := Finset.card_union_le
    (({SObj.inst J, .key (zeroToOne J.path), .key (zeroToOne J.path).dropLast,
      .frame J.sizeFrame} : Finset SObj) ∪
    ((memLabels w.ctx.prog J.definition).toFinset.biUnion fun l =>
      ({SObj.frame (J.frame l), .key (J.path ++ [.label l])} : Finset SObj)))
    ((appNames w.ctx.prog A J.definition).toFinset.biUnion fun n =>
      insert (SObj.key (J.path ++ [.application n])) (appFrames w J n))
  have hu2 := Finset.card_union_le
    ({SObj.inst J, .key (zeroToOne J.path), .key (zeroToOne J.path).dropLast,
      .frame J.sizeFrame} : Finset SObj)
    ((memLabels w.ctx.prog J.definition).toFinset.biUnion fun l =>
      ({SObj.frame (J.frame l), .key (J.path ++ [.label l])} : Finset SObj))
  omega

/-- **The keys `canonical_child` interns for a root met `R`**: the prefixes of `rel`, the parts of
`R` after the innermost root of its parent (`pb R` parts). -/
noncomputable def relObjs (pb : Key → Nat) (R : Key) : Finset SObj :=
  ((R.drop (pb R)).inits.tail.map SObj.key).toFinset

theorem relObjs_card (pb : Key → Nat) (R : Key) : (relObjs pb R).card ≤ R.length := by
  unfold relObjs
  refine (List.toFinset_card_le _).trans ?_
  simp only [List.length_map, List.length_tail, List.length_inits, List.length_drop]
  omega

/-- **The objects of the global walks**: those of the canonical instances walked (`CI`) and the
keys `rel` of the roots met (`X`). -/
noncomputable def globObjs (w : World) (A : Annotations) (CI : Finset Instance) (X : Finset Key)
    (pb : Key → Nat) : Finset SObj :=
  CI.biUnion (instObjs w A) ∪ X.biUnion (relObjs pb)

/-- **`hG`: the objects of the global walks are at most `Hglob`**, in the form `obj_card_le`
consumes: the canonical instances of each definition at most `3/2` of its frames
(`walkInsts_card_le_two`), and the roots met on the way (`RootsWay`), sited and within the rows. -/
theorem globObjs_card_le (E : Env w A L) (hch : ClassChoice w ch) (hreq : ReqRowsIn r L.rows)
    {X : Finset Key} (hX : RootsWay w A r ch X) (hs : ∀ R ∈ X, Sited w R)
    (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows) (CI : Finset Instance) (pb : Key → Nat)
    (hdef : ∀ J ∈ CI, J.definition < w.ctx.prog.definitions.length)
    (hCI : ∀ d, 2 * (CI.filter (·.definition = d)).card ≤ 3 * w.ctx.prog.framesOf A L.rows d) :
    (globObjs w A CI X pb).card ≤ Hglob w.ctx.prog A L.rows := by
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
  have h2 : (X.biUnion (relObjs pb)).card ≤
      ((List.range P.definitions.length).map fun dd =>
        rootsMet P A L.rows dd * ((rho P A L.rows dd + 1) * Kd P (rho P A L.rows dd))).sum := by
    refine card_biUnion_roots E hch hreq hX (relObjs pb)
      (fun dd => (rho P A L.rows dd + 1) * Kd P (rho P A L.rows dd)) fun R hR => ?_
    obtain ⟨κ, l, rfl, -⟩ := hX R hR
    obtain ⟨dd, hdd, hlt, -, hlen, -⟩ := sited_root_len E (hs _ hR) ⟨κ, l, rfl⟩ (hrows _ hR)
    exact ⟨dd, hdd, hlt, (relObjs_card pb _).trans
      (hlen.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))⟩
  unfold globObjs Hglob
  exact ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)).trans (Nat.le_add_right _ _)

/-! ## `hG` closed (rw-run-2, job 3) -/

/-- **`hG` from the walk**: the objects of the global walks are at most `Hglob` when their
canonical instances are instances of the walks whose roots are the first of the roots met `T`
(`TourInv`'s `WalkInst ∧ RootsFirst`), under the first root met of each class of a table the run
keeps (`GoodMet`), whatever roots `X` the walks met on the way (`RootsWay`, sited, within the
rows). The keys are `KeyOK` (`walkInst_keyOK`), so the canonical instances of each definition are at
most `3/2` of its frames (`walkInsts_card_le_two`). -/
theorem globObjs_card_le_walk (E : Env w A L) (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hreq : ReqRowsIn r L.rows) {T : List Key} (hGM : GoodMet w T) {X : Finset Key}
    (hX : RootsWay w A r (firstMet w T) X) (hs : ∀ R ∈ X, Sited w R)
    (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows) (CI : Finset Instance)
    (hCI : ∀ J ∈ CI, QueryWorld.WalkInst w J ∧ QueryWorld.RootsFirst w T J.path)
    (pb : Key → Nat) : (globObjs w A CI X pb).card ≤ Hglob w.ctx.prog A L.rows := by
  have hch := firstMet_choice E (goodMet_roots hGM)
  have hok : ∀ J ∈ CI, KeyOK w A r (firstMet w T) J.path :=
    fun J hJ => walkInst_keyOK E hrq (hCI J hJ).1 (hCI J hJ).2
  refine globObjs_card_le E hch hreq hX hs hrows CI pb (fun J hJ => ?_)
    (walkInsts_card_le_two E hch hreq CI (fun J hJ => (hCI J hJ).1) hok)
  exact (ck_cases E (hok J hJ) (walkInst_site E (hCI J hJ).1)).1

/-- **The objects of the universe are at most `Hsup + Hureq + Hpath + Hglob`** (`obj_card_le` with
`hG` discharged): the universe is within the objects of the request (`S`), of the roots met
(`rootObjs`) and of the global walks (`globObjs`), whose canonical instances are instances of the
walks with their roots first met. -/
theorem obj_card_le_glob (E : Env w A L) (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hreq : ReqRowsIn r L.rows) {T : List Key} (hGM : GoodMet w T) {X : Finset Key}
    (hX : RootsWay w A r (firstMet w T) X) (hs : ∀ R ∈ X, Sited w R)
    (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows) (CI : Finset Instance)
    (hCI : ∀ J ∈ CI, QueryWorld.WalkInst w J ∧ QueryWorld.RootsFirst w T J.path)
    (pb : Key → Nat) {S U : Finset SObj}
    (hS : S.card ≤ Hsup w.ctx.prog + Hureq w.ctx.prog A L.rows)
    (hU : U ⊆ S ∪ X.biUnion (rootObjs w) ∪ globObjs w A CI X pb) :
    U.card ≤ Hsup w.ctx.prog + Hureq w.ctx.prog A L.rows + Hpath w.ctx.prog A L.rows +
      Hglob w.ctx.prog A L.rows :=
  obj_card_le E (firstMet_choice E (goodMet_roots hGM)) hreq hX hs hrows hS
    (globObjs_card_le_walk E hrq hreq hGM hX hs hrows CI hCI pb) hU

/-- **The same over the table of the run** (`X = T.toFinset`): every root of a table the run keeps
is `PathOK` with at most `rowLimit` rows (`run_paths`), so it is sited and on the way
(`roots_way`). -/
theorem obj_card_le_table (E : Env w A L) (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hreq : ReqRowsIn r L.rows) {T : List Key} (hGM : GoodMet w T)
    (hP : ∀ x ∈ T, PathOK w A r x ∧ Key.rows x ≤ w.rowLimit) (CI : Finset Instance)
    (hCI : ∀ J ∈ CI, QueryWorld.WalkInst w J ∧ QueryWorld.RootsFirst w T J.path)
    (pb : Key → Nat) {S U : Finset SObj}
    (hS : S.card ≤ Hsup w.ctx.prog + Hureq w.ctx.prog A L.rows)
    (hU : U ⊆ S ∪ T.toFinset.biUnion (rootObjs w) ∪ globObjs w A CI T.toFinset pb) :
    U.card ≤ Hsup w.ctx.prog + Hureq w.ctx.prog A L.rows + Hpath w.ctx.prog A L.rows +
      Hglob w.ctx.prog A L.rows := by
  obtain ⟨hs, hX⟩ := roots_way E hGM hP
  refine obj_card_le_glob E hrq hreq hGM hX (fun R hR => hs R (List.mem_toFinset.mp hR))
    (fun R hR => ?_) CI hCI pb hS hU
  rw [← E.hyp.rows]
  exact (hP R (List.mem_toFinset.mp hR)).2

end Lemma.Link.RoomCount
