module

public import Proofs.QueryOutcomeChainFrames
public import Proofs.QueryDemandEntry
public import Proofs.QueryDemandReached

/-! **The instance check of `ChainClosure`, step (a)**.

`Made` says only that an instance has no argument or is made by an application at a good
place. The closure of the instances of a chain (`Closure`) needs more of every instance it
holds: that it is the root, a row of a definition whose rows a request may give
(`Program.RequestRows`), or made by an application at a good place in a frame whose instance is
again such an instance (`MadeI`), so that the makers of an instance can be followed up to the root or
a row.

Two checks of the world carry it:

- `RegionL`, the check of the regions (`Demand.Region`) without its premise that every root on a
  path is a root of the world (`RootsOK`): an instance is at the site of its path, and an instance
  or a binder of a frame whose path has a root `R` (a label and the position `0`) holds only keys
  below `R`. The world keeps it (`worldCheck_regionL`): the rename of the regions with the swap of
  `R` with itself is the identity, whose laws hold for every root `R` (`wlaws_self`), so
  `Ren.mayOut_ren` needs no root of the world.
- `madeC`: `RegionL` and `MadeI`. The world keeps it (`worldCheck_madeC`). A row of a member that a
  request gives (`WorldCheck.row`) or that may still change (`WorldCheck.sup`) is of a member whose
  key is a key of the request (`Ctx.Intake`) or matches one that the world may supply
  (`Evidence.KeyOf`), so the member is a `given` (the site of the path is the definition of the
  instance, `MS`), and it is open to the request (`Program.OpenTo`), because the instance is
  (`open_of_madeI`): so a member open to the request is a list of the rows (`RequestRows`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

open Ren FramesSitedProof QueryDepthW QueryDepthW.Rank Demand

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The rename that keeps every key -/

section RenId

variable {fk : Key → Key}

mutual

theorem rV_id (h : ∀ k, fk k = k) : ∀ v : Value, rV fk v = v
  | .bool _ => by simp [rV]
  | .num _ => by simp [rV]
  | .amt _ _ => by simp [rV]
  | .radical _ _ => by simp [rV]
  | .text _ => by simp [rV]
  | .range a b => by simp [rV, rV_id h a, rV_id h b]
  | .list ts => by simp [rV, rTs_id h ts]
  | .inst i => by simp [rV, rI_id h i]
  | .keyed rows => by simp [rV, rRows_id h rows]

theorem rT_id (h : ∀ k, fk k = k) : ∀ t : Thunk, rT fk t = t
  | .ready v => by simp [rT, rV_id h v]
  | .pending e Φ => by simp [rT, rF_id h Φ]

theorem rI_id (h : ∀ k, fk k = k) : ∀ i : Instance, rI fk i = i
  | .mk d p args => by simp [rI, h p, rArgs_id h args]

theorem rF_id (h : ∀ k, fk k = k) : ∀ Φ : Frame, rF fk Φ = Φ
  | .mk i bs ow => by simp [rF, rI_id h i, rBs_id h bs]

theorem rTs_id (h : ∀ k, fk k = k) : ∀ ts : List Thunk, rTs fk ts = ts
  | [] => by simp [rTs]
  | t :: ts => by simp [rTs, rT_id h t, rTs_id h ts]

theorem rArgs_id (h : ∀ k, fk k = k) : ∀ xs : List (Nat × Thunk), rArgs fk xs = xs
  | [] => by simp [rArgs]
  | a :: xs => by simp [rArgs, rT_id h a.2, rArgs_id h xs]

theorem rBs_id (h : ∀ k, fk k = k) : ∀ bs : List ((Thunk × Nat) × Expr), rBs fk bs = bs
  | [] => by simp [rBs]
  | b :: bs => by simp [rBs, rT_id h b.1.1, rBs_id h bs]

theorem rRows_id (h : ∀ k, fk k = k) : ∀ rows : List (Instance × List Value), rRows fk rows = rows
  | [] => by simp [rRows]
  | r :: rs => by simp [rRows, rI_id h r.1, rVs_id h r.2, rRows_id h rs]

theorem rVs_id (h : ∀ k, fk k = k) : ∀ vs : List Value, rVs fk vs = vs
  | [] => by simp [rVs]
  | v :: vs => by simp [rVs, rV_id h v, rVs_id h vs]

end

end RenId

/-- The swap of a key with itself keeps every key. -/
theorem swapK_self (R k : Key) : swapK R R k = k := by
  unfold swapK
  by_cases h : R <+: k
  · simp only [h, ↓reduceIte]
    obtain ⟨x, rfl⟩ := h
    simp
  · simp [h]

/-- **The laws of the swap of a root-shaped key with itself**, in a world whose request a plan
accepts: no root of the world is needed. -/
theorem wlaws_self {N : Nat} (hI : w.ctx.Intake N) {R : Key} (hR : ∃ q l, R = q ++ [.label l, .position 0]) :
    WLaws w (swapK R R) (Ren.Below R R) where
  laws :=
    { inv := fun k => by rw [swapK_self, swapK_self]
      keep := fun k hk => by rw [swapK_self]; exact hk
      app := fun k x _ => by rw [swapK_self, swapK_self]
      ext := fun k x hk => below_ext hk x
      req := fun k x hk => req_below hI hR (hk.elim id id |>.trans (List.prefix_append _ _)) }
  sup Φ l _ hs := by rw [rF_id (swapK_self R)]; exact hs
  ch π _ hc := by
    have : rP (swapK R R) π = π := by
      obtain ⟨Φ, e⟩ := π
      simp [rP, rF_id (swapK_self R)]
    rw [this]; exact hc
  rows k _ := by rw [swapK_self]

/-! ## The regions without the roots of the world -/

/-- **The check of the regions without its roots** (`Region` without `RootsOK`): an instance is at
the site of its path and holds only keys below each root on its path; so does a binder of a frame. -/
def RegionL (w : World) : Check where
  inst i := MS w.ctx.evidence i.definition i.path ∧
    ∀ n, RootAt i.path n → oI (Ren.Below (i.path.take n) (i.path.take n)) i
  bind i t := ∀ n, RootAt i.path n → oT (Ren.Below (i.path.take n) (i.path.take n)) t

theorem regionL_inst {i : Instance} (h : HoldI (RegionL w) i) :
    MS w.ctx.evidence i.definition i.path ∧
      ∀ n, RootAt i.path n → oI (Ren.Below (i.path.take n) (i.path.take n)) i :=
  h.holds

/-- A frame that satisfies the check holds only keys below each root on its path. -/
theorem regionL_frame {Φ : Frame} (h : HoldF (RegionL w) Φ) {n : Nat}
    (hn : RootAt Φ.instance.path n) :
    oF (Ren.Below (Φ.instance.path.take n) (Φ.instance.path.take n)) Φ :=
  (oF_iff _ Φ).2 ⟨(regionL_inst h.instance').2 n hn, fun b hb => h.binds b hb n hn⟩

theorem region_regionL {Φ : Frame} (h : HoldF (Region w) Φ) : HoldF (RegionL w) Φ :=
  hold_monoF (C := Region w) (C' := RegionL w) (fun _ hi => ⟨hi.1, hi.2.2⟩) (fun _ _ _ hb => hb) h

/-- **The world keeps the check of the regions without its roots.** -/
theorem worldCheck_regionL (E : Env w A L) : WorldCheck w A (RegionL w) where
  root := ⟨ms_root w.ctx, fun _ hn => (no_root_nil hn).elim⟩
  app {Φ f n args} hg hF _ := by
    have hI := regionL_inst hF.instance'
    refine ⟨ms_apply E.hyp.setup hg hI.1, fun k hk => ?_⟩
    change RootAt (Φ.instance.path ++ [Segment.application n] ++ Φ.positions.map Segment.position) k at hk
    obtain ⟨hle, hk'⟩ := rootAt_app hk
    have hO := regionL_frame hF hk'
    change oI (Ren.Below ((Φ.instance.path ++ [Segment.application n] ++
      Φ.positions.map Segment.position).take k) ((Φ.instance.path ++ [Segment.application n] ++
      Φ.positions.map Segment.position).take k)) (.mk f (Φ.instance.path ++ [Segment.application n] ++
      Φ.positions.map Segment.position) (args.map fun a => (a.1, Thunk.pending a.2 Φ)))
    rw [List.append_assoc, List.take_append_of_le_length hle]
    refine (oI_mk _ _ _ _).2 ⟨Or.inl ((List.take_prefix _ _).trans
      (List.prefix_append _ _)), fun a ha => ?_⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    exact (oT_pending _ _ _).2 hO
  row {Φ l _ D m dd _} _ hF hD hm hT _ _ j _ := by
    have hI := regionL_inst hF.instance'
    refine ⟨ms_row hI.1 hD hm hT (j + 1), fun k hk => ?_⟩
    have hle : k ≤ Φ.instance.path.length := by
      rcases rootAt_row hk with h | ⟨h, -⟩
      · exact h.1
      · omega
    change oI (Ren.Below ((Φ.instance.path ++ [Segment.label l, Segment.position (j + 1)]).take k)
      ((Φ.instance.path ++ [Segment.label l, Segment.position (j + 1)]).take k))
      (.mk dd (Φ.instance.path ++ [Segment.label l, Segment.position (j + 1)]) [])
    rw [List.take_append_of_le_length hle]
    exact (oI_mk _ _ _ _).2 ⟨Or.inl ((List.take_prefix _ _).trans (List.prefix_append _ _)),
      by simp⟩
  sup {Φ l D m dd} hF _ hD hm hT _ _ := by
    have hI := regionL_inst hF.instance'
    have hkey : Φ.keyOf l ++ [Segment.position 0] =
        Φ.instance.path ++ [Segment.label l, Segment.position 0] := by
      simp [Frame.keyOf]
    refine ⟨?_, fun k _ => ?_⟩
    · show MS w.ctx.evidence dd (Φ.keyOf l ++ [Segment.position 0])
      rw [hkey]
      exact ms_row hI.1 hD hm hT 0
    · show oI (Ren.Below ((Φ.keyOf l ++ [Segment.position 0]).take k)
        ((Φ.keyOf l ++ [Segment.position 0]).take k)) (.mk dd (Φ.keyOf l ++ [Segment.position 0]) [])
      exact (oI_mk _ _ _ _).2 ⟨Or.inl (List.take_prefix _ _), by simp⟩
  list {π v ts t} hg hF hm hv ht := fun n hn => by
    have hW := wlaws_self E.hyp.setup.intake (hn.take)
    have ho := (mayOut_ren hW hm (regionL_frame hF hn)).1
    exact oV_asList _ ((oO_val _).1 ho) hv t ht
  pend {Φ e} hF := fun n hn => (oT_pending _ _ _).2 (regionL_frame hF hn)

/-! ## The instances that the world makes, with their makers -/

/-- **An instance made by the world, with its makers**: the root; a row of a definition whose rows a
request may give (`RequestRows`), at the end of a path a label and a position; or the instance that
an application at a good place makes, in a frame of the regions whose instance is again made. A row
at a position other than `0` is a row that the request `rq` gives. -/
inductive MadeI (w : World) (A : Annotations) (rq : Key → Option ReqVal) : Instance → Prop where
  | root : MadeI w A rq (.mk w.ctx.prog.root [] [])
  | row {d : Nat} {q : Key} {l k : Nat} (h : w.ctx.prog.RequestRows A d)
      (hk : k = 0 ∨ ∃ n, rq (q ++ [.label l]) = some (.rows n) ∧ 1 ≤ k ∧ k ≤ n) :
      MadeI w A rq (.mk d (q ++ [.label l, .position k]) [])
  | app {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} (hg : GoodP w A ⟨Φ, .apply f n args⟩)
      (hR : HoldF (RegionL w) Φ) (hi : MadeI w A rq Φ.instance) :
      MadeI w A rq (appInstW Φ f n args)

/-- Every member of the instance with a `given` that no argument binds is open to the request. -/
def OpenAt (w : World) (A : Annotations) (i : Instance) : Prop :=
  ∀ l, i.argument l = none → ∀ (E : Definition) (mm : MemberDecl),
    w.ctx.prog.definitions[i.definition]? = some E → mm ∈ E.members → mm.label = l →
    mm.expr.IsGiven → w.ctx.prog.OpenTo A i.definition l

/-- An application at a good place is an application of the program. -/
theorem good_app {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}
    (hg : GoodP w A ⟨Φ, .apply f n args⟩) :
    ∃ a ∈ w.ctx.prog.applications A, a.2.1 = f ∧ a.2.2.1 = args := by
  obtain ⟨⟨r0, l0, d1, Γ, ns, ops, a, hd1, hoccR, hFT, -⟩, -⟩ := hg.inv
  obtain ⟨D, hD, r, hr, -, F, b, hm, -⟩ := occR_root hoccR (by simp [Expr.IsSizeOf])
  refine ⟨(d1, f, args, b, a), ?_, rfl, rfl⟩
  unfold Program.applications
  refine List.mem_flatMap.mpr ⟨(D, d1), List.mem_zipIdx_iff_getElem?.mpr hD, ?_⟩
  refine List.mem_filterMap.mpr ⟨(Expr.apply f n args, F, b, a), ?_, rfl⟩
  exact List.mem_flatMap.mpr ⟨r.2, List.mem_map.mpr ⟨r, hr, rfl⟩, hm⟩

/-- **A made instance is open to the request** at every member with a `given` that no argument
binds. -/
theorem open_of_madeI {rq : Key → Option ReqVal} {i : Instance} (h : MadeI w A rq i) :
    OpenAt w A i := by
  induction h with
  | root => intro l _ _ _ _ _ _ _; exact Program.OpenTo.root l
  | @row d q l k hr _ =>
    intro l' _ E mm hE hmm hmlab hmg
    obtain ⟨d', D, m, hD, hm, hg, ho, hty⟩ := hr
    exact Program.OpenTo.row d l' d' m.label D m hD hm rfl hg ho hty E mm hE hmm hmlab hmg
  | @app Φ f n args hg _ _ _ =>
    intro l hl _ _ _ _ _ _
    obtain ⟨a, ha, h1, h2⟩ := good_app hg
    refine Program.OpenTo.applied f l a ha h1 ?_
    intro hmem
    rw [h2] at hmem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
    have : (appInstW Φ f n args).argument x.1 ≠ none := by
      unfold Instance.argument appInstW Instance.arguments
      simp only [ne_eq, Option.map_eq_none_iff, List.find?_eq_none, not_forall]
      exact ⟨(x.1, Thunk.pending x.2 Φ), List.mem_map.mpr ⟨x, hx, rfl⟩, by simp⟩
    exact this hl

/-- A list member with a `given` that no argument binds of an instance open to the request: a
member open to the request is a list of its rows. -/
theorem requestRows_of {i : Instance} (hO : OpenAt w A i) {l : Nat} (hb : i.argument l = none)
    {D : Definition} {m : MemberDecl} {dd : Nat}
    (hD : w.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m)
    (hg : m.expr.IsGiven) (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) :
    w.ctx.prog.RequestRows A dd := by
  have hmem := List.mem_of_find?_eq_some hm
  have hlab : m.label = l := by simpa using List.find?_some hm
  exact ⟨i.definition, D, m, hD, hmem, hg, by rw [hlab]; exact hO l hb D m hD hmem hlab hg, hT⟩

/-- A site has no position `0`. -/
theorem site_noZero {P : Program} {ev : Evidence} {p : Key} {d : Nat} (h : Site P ev p d) :
    Segment.position 0 ∉ p := by
  induction h with
  | root => simp
  | app _ _ ih => simp [ih]
  | row _ _ _ _ _ hj ih =>
    simp only [List.mem_append, ih, List.mem_cons, List.not_mem_nil, false_or, or_false]
    rintro (h | h)
    · cases h
    · cases h; omega

/-- A key of a member matches itself. -/
theorem keyOf_matches {k : Key} (h : w.ctx.evidence.KeyOf w.ctx.prog k) : Key.Matches k k := by
  obtain ⟨p, l, d, D, m, rfl, hs, -⟩ := h
  apply Key.matches_self
  have := site_noZero (((Ctx.sitesRight w.ctx) p d).mp hs)
  simp [this]

/-- **A member of an instance at the site of its path whose key matches a key of a member is a
`given`.** -/
theorem given_of_key {i : Instance} (hMS : MS w.ctx.evidence i.definition i.path) {l : Nat}
    {k : Key} (hk : w.ctx.evidence.KeyOf w.ctx.prog k) (hmt : Key.Matches (i.path ++ [.label l]) k)
    {D : Definition} {m : MemberDecl} (hD : w.ctx.prog.definitions[i.definition]? = some D)
    (hm : D.member l = some m) : m.expr.IsGiven := by
  obtain ⟨p, l', d, D', m', rfl, hs, hD', hm', hg, -⟩ := hk
  obtain ⟨a', b', he, ha, hb⟩ := matches_append hmt
  obtain ⟨t, rfl, ht⟩ := matches_one hb
  rw [seg_label ht] at he
  obtain ⟨rfl, hl⟩ := List.append_inj' he rfl
  simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
  subst hl
  have hd : d = i.definition := hMS p ha d hs
  subst hd
  rw [hD] at hD'
  cases hD'
  rw [hm] at hm'
  cases hm'
  exact hg

/-- A member that may still change has a key that matches a key of a member. -/
theorem unsettled_key {N : Nat} (hI : w.ctx.Intake N)
    (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k) {Φ : Frame} {l : Nat} {T : Ty}
    (hs : w.Unsettled Φ l T) : ∃ k, Key.Matches (Φ.keyOf l) k ∧ w.ctx.evidence.KeyOf w.ctx.prog k := by
  rcases hs with ⟨k, hm, ho⟩ | ⟨rv, f, hr, -⟩
  · exact ⟨k, hm, hO k ho⟩
  · have hk := hI.1 _ (by rw [hr]; simp)
    exact ⟨_, keyOf_matches hk, hk⟩

/-! ## The check of the made instances -/

/-- **The check of the made instances**: the check of the regions without its roots, and every
instance made by the world with its makers (`MadeI`). -/
def madeC (w : World) (A : Annotations) (rq : Key → Option ReqVal) : Check where
  inst i := (RegionL w).inst i ∧ MadeI w A rq i
  bind i t := (RegionL w).bind i t

theorem regionL_of_madeC {rq : Key → Option ReqVal} {Φ : Frame} (h : HoldF (madeC w A rq) Φ) :
    HoldF (RegionL w) Φ :=
  hold_monoF (C := madeC w A rq) (C' := RegionL w) (fun _ h => h.1) (fun _ _ _ h => h) h

/-- **The world keeps the check of the made instances**, when every key it may supply is a key of a
member. -/
theorem worldCheck_madeC {rq : Key → Option ReqVal} (E : Env w A L)
    (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k)
    (hrq : ∀ k v, w.ctx.req k = some v → rq k = some v) : WorldCheck w A (madeC w A rq) where
  root := ⟨(worldCheck_regionL E).root, .root⟩
  app {Φ f n args} hg hF ho :=
    ⟨(worldCheck_regionL E).app hg (regionL_of_madeC hF) ho,
      MadeI.app (Φ := Φ) hg (regionL_of_madeC hF) hF.instance'.holds.2⟩
  row {Φ l fb D m dd n} hg hF hD hm hT hb hr j hj := by
    refine ⟨(worldCheck_regionL E).row hg (regionL_of_madeC hF) hD hm hT hb hr j hj,
      MadeI.row ?_ (Or.inr ⟨n, hrq _ _ hr, by omega, by omega⟩)⟩
    have hI := hF.instance'.holds
    have hk := E.hyp.setup.intake.1 _ (by rw [hr]; simp)
    exact requestRows_of (open_of_madeI hI.2) hb hD hm
      (given_of_key hI.1.1 hk (keyOf_matches hk) hD hm) hT
  sup {Φ l D m dd} hF hb hD hm hT hs hrow := by
    refine ⟨(worldCheck_regionL E).sup (regionL_of_madeC hF) hb hD hm hT hs hrow, ?_⟩
    have hI := hF.instance'.holds
    have hkey : Φ.keyOf l ++ [Segment.position 0] =
        Φ.instance.path ++ [Segment.label l, Segment.position 0] := by
      simp [Frame.keyOf]
    show MadeI w A rq (.mk dd (Φ.keyOf l ++ [.position 0]) [])
    rw [hkey]
    refine MadeI.row ?_ (Or.inl rfl)
    obtain ⟨k, hmk, hk⟩ := unsettled_key E.hyp.setup.intake hO hs
    exact requestRows_of (open_of_madeI hI.2) hb hD hm
      (given_of_key hI.1.1 hk (by simpa [Frame.keyOf] using hmk) hD hm) hT
  list hg hF hm hv ht := (worldCheck_regionL E).list hg (regionL_of_madeC hF) hm hv ht
  pend hF := (worldCheck_regionL E).pend (regionL_of_madeC hF)

/-! ## Two checks together -/

/-- Both checks. -/
def bothC (C₁ C₂ : Check) : Check where
  inst i := C₁.inst i ∧ C₂.inst i
  bind i t := C₁.bind i t ∧ C₂.bind i t

mutual

theorem both_V {C₁ C₂ : Check} {v : Value} (h₁ : HoldV C₁ v) : HoldV C₂ v → HoldV (bothC C₁ C₂) v :=
  match h₁ with
  | .bool b => fun _ => .bool b
  | .num q => fun _ => .num q
  | .amt q m => fun _ => .amt q m
  | .radical x d => fun _ => .radical x d
  | .text s => fun _ => .text s
  | .range ha hb => fun h₂ => by
    cases h₂ with
    | range ha' hb' => exact .range (both_V ha ha') (both_V hb hb')
  | .list ht => fun h₂ => by
    cases h₂ with
    | list ht' => exact .list fun t hm => both_T (ht t hm) (ht' t hm)
  | .inst hi => fun h₂ => by
    cases h₂ with
    | inst hi' => exact .inst (both_I hi hi')
  | .keyed hr hv => fun h₂ => by
    cases h₂ with
    | keyed hr' hv' =>
      exact .keyed (fun r hm => both_I (hr r hm) (hr' r hm))
        (fun r hm p hp => both_V (hv r hm p hp) (hv' r hm p hp))
termination_by structural h₁

theorem both_T {C₁ C₂ : Check} {t : Thunk} (h₁ : HoldT C₁ t) : HoldT C₂ t → HoldT (bothC C₁ C₂) t :=
  match h₁ with
  | .ready hv => fun h₂ => by
    cases h₂ with
    | ready hv' => exact .ready (both_V hv hv')
  | .pending hF => fun h₂ => by
    cases h₂ with
    | pending hF' => exact .pending (both_F hF hF')
termination_by structural h₁

theorem both_I {C₁ C₂ : Check} {i : Instance} (h₁ : HoldI C₁ i) : HoldI C₂ i → HoldI (bothC C₁ C₂) i :=
  match h₁ with
  | .mk hc ha => fun h₂ => by
    cases h₂ with
    | mk hc' ha' => exact .mk ⟨hc, hc'⟩ fun a hm => both_T (ha a hm) (ha' a hm)
termination_by structural h₁

theorem both_F {C₁ C₂ : Check} {Φ : Frame} (h₁ : HoldF C₁ Φ) : HoldF C₂ Φ → HoldF (bothC C₁ C₂) Φ :=
  match h₁ with
  | .mk hI ht hc => fun h₂ => by
    cases h₂ with
    | mk hI' ht' hc' =>
      exact .mk (both_I hI hI') (fun b hm => both_T (ht b hm) (ht' b hm))
        fun b hm => ⟨hc b hm, hc' b hm⟩
termination_by structural h₁

end

/-! ## The entries -/

/-- The made instances alone. -/
def madeOnly (w : World) (A : Annotations) (rq : Key → Option ReqVal) : Check where
  inst i := MadeI w A rq i
  bind _ _ := True

theorem madeC_of {rq : Key → Option ReqVal} {Φ : Frame} (h₁ : HoldF (RegionL w) Φ)
    (h₂ : HoldF (madeOnly w A rq) Φ) :
    HoldF (madeC w A rq) Φ :=
  hold_monoF (C := bothC (RegionL w) (madeOnly w A rq)) (C' := madeC w A rq) (fun _ h => h)
    (fun _ _ _ h => h.1) (both_F h₁ h₂)

variable {c : Ctx} {es : List Entry} {e : Entry}

/-- The frame of every entry of an answer satisfies the check of the made instances of a world of
its program and evidence in which the places of the answer are good and in frames of the regions. -/
theorem entry_madeC_of (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (hp : w.ctx.prog = c.prog) (hev : w.ctx.evidence = c.evidence)
    (hgood : ∀ e ∈ es, GoodP w A e.place) (hreg : ∀ e ∈ es, HoldF (RegionL w) e.place.frame)
    (he : e ∈ es) : HoldF (madeC w A c.req) e.place.frame := by
  refine madeC_of (hreg e he) ?_
  have hA := hT.1
  have hroot : (madeOnly w A c.req).inst c.rootInstance := by
    have h0 := MadeI.root (w := w) (A := A) (rq := c.req)
    rw [hp] at h0
    exact h0
  refine hold_all' (C := madeOnly w A c.req) hA (TotalLaw.placedIn hT) (HoldI.mk hroot (by simp))
    (fun i x hi hM hF => ?_) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    _ _ (List.mem_iff_getElem?.mp he).choose_spec
  have hmem := List.mem_of_getElem? hi
  obtain ⟨⟨Φ, ex⟩, o, rds⟩ := x
  have hg := hgood _ hmem
  have hR := hreg _ hmem
  have hs := hA.2 i _ hi
  refine step_hold (C := madeOnly w A c.req) hroot ?_ ?_ (fun _ _ _ _ _ _ _ => trivial) hM hF hs
  · intro f n args hx
    simp only at hx
    subst hx
    exact MadeI.app hg hR hF.instance'.holds
  · intro l fb D m dd n hx hD hm hTy hb hr j hj
    simp only at hx hD hb hr
    refine MadeI.row ?_ (Or.inr ⟨n, hr, by omega, by omega⟩)
    have hk : w.ctx.evidence.KeyOf w.ctx.prog (Φ.instance.path ++ [.label l]) := by
      rw [hp, hev]
      exact hS.intake.1 _ (by rw [hr]; simp)
    rw [← hp] at hD
    exact requestRows_of (open_of_madeI hF.instance'.holds) hb hD hm
      (given_of_key (regionL_inst hR.instance').1 hk (keyOf_matches hk) hD hm) hTy

/-- **The frame of every entry of an answer of `total` satisfies the check of the made instances of
the widening world.** -/
theorem entry_madeC_widening (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : HoldF (madeC (c.widening A L) A c.req) e.place.frame :=
  entry_madeC_of hS hT rfl rfl (answer_good_widening hS _ hT)
    (fun _ he => region_regionL (entry_region_widening hS hT he)) he

/-- **The frame of every entry of an answer of `total` satisfies the check of the made instances of
the accepting world.** -/
theorem entry_madeC_accepting (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : HoldF (madeC (c.accepting A L) A c.req) e.place.frame :=
  entry_madeC_of hS hT rfl rfl (answer_good_accepting hS _ hT)
    (fun _ he => region_regionL (entry_region_accepting hS hT he)) he

/-- Every key the widening world may supply is a key of a member. -/
theorem open_widening (k : Key) (h : (c.widening A L).Open k) :
    (c.widening A L).ctx.evidence.KeyOf (c.widening A L).ctx.prog k :=
  h.2.2

/-- Every key the accepting world may supply is a key of a member. -/
theorem open_accepting (k : Key) (h : (c.accepting A L).Open k) :
    (c.accepting A L).ctx.evidence.KeyOf (c.accepting A L).ctx.prog k :=
  h

end OutcomeChain

end Lemma.Ir
