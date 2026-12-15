module
public import Proofs.Query.RoomCountInst
public import Proofs.QueryDemandReached

/-! Layer 9 of the room (route B), G14 for `query`, lc-run-12's gap 1 (`hrep0`): **a row at the
position `0` among the instances `instS` of a finite set of canonical places of the table of `query`
is the representative of its class and reached.**

- `ancL_prefix`: what is on the way to an instance is a prefix of its path, and what follows it has no
  label (an application adds `application n` and positions). So the row `j` that ends the way of the
  instance of a canonical place `π` is the last root on the path of `π` (`rootAt_le_noLabel`).
- `canon_last`: the end of canonicalizing has its last root fixed by the choice (`ch`): either
  nothing was met, or the last root met is the representative of its class (`ClassChoice.one`), and
  nothing after it is a root. So `ch j.path = j.path` (`row0_fixed`), for any `ClassChoice`.
- `ReachL`: the check of the reached roots (`Reach`, G4) in the frame form; the world keeps it
  (`worldCheck_reachL`), the swap of a root for any root of its class keeps it (`reachL_swap`: the
  root is on the path, so reached, so is the other root, whose instance `AInstanceAt` reaches), so the
  run keeps it (`keeps_reachL`) and every place of the table of `query` is in a frame of it
  (`ids_reachL`): the roots on its path are reached (`row0_reached`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The way of an instance is a prefix of its path -/

/-- A key with no label. -/
def NoLabel (y : Key) : Prop := ∀ l, Segment.label l ∉ y

/-- **What is on the way to `i` is a prefix of its path, followed by no label.** -/
theorem ancL_prefix : ∀ (m : Nat) (i : Instance), i.path.length = m →
    ∀ x ∈ ancL w A i, ∃ y, i.path = x.path ++ y ∧ NoLabel y := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i hm x hx
  rw [ancL_eq] at hx
  split at hx
  · rename_i h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨[], by simp, fun _ h => by simp at h⟩
    · have hsp := Classical.choose_spec h
      obtain ⟨y, hy, hny⟩ := ih _ (by rw [← hm]; exact appMadeL_lt hsp) _ rfl x hx
      obtain ⟨f, n, args, hi, -⟩ := hsp
      have hp := congrArg Instance.path hi
      rw [appInstW_path] at hp
      refine ⟨y ++ ([.application n] ++
        (Classical.choose h).positions.map Segment.position), ?_, ?_⟩
      · rw [hp, hy]
        simp
      · intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · exact hny l hl
        · simp at hl
  · rw [List.mem_singleton] at hx
    subst hx
    exact ⟨[], by simp, fun _ h => by simp at h⟩

/-- **No root on a path after a row followed by no label.** -/
theorem rootAt_le_noLabel {q y : Key} {l0 : Nat} (hy : NoLabel y) :
    ∀ n, RootAt (q ++ [.label l0, .position 0] ++ y) n → n ≤ q.length + 2 := by
  rintro n ⟨h2, l, hl, -⟩
  by_contra hlt
  rcases Nat.lt_or_ge (n - 2) (q.length + 2) with h | h
  · have e : n - 2 = q.length + 1 := by omega
    rw [e, List.append_assoc, List.getElem?_append_right (by omega)] at hl
    simp at hl
  · rw [List.getElem?_append_right (by simp; omega)] at hl
    exact hy l (List.mem_of_getElem? hl)

/-! ## The last root of a canonical place is fixed -/

section Canon

variable {ch : Key → Key}

/-- **The end of canonicalizing has its last root fixed by the choice**: either nothing was met
(the end is the start, with no root after `s`), or the end has a last root, fixed by `ch`. -/
theorem canon_last (hch : ClassChoice w ch) {s : Nat} {π c : Place} (h : Canon w ch s π c) :
    (c = π ∧ ∀ n, RootAt (Place.path π) n → n ≤ s) ∨
    ∃ t, RootAt (Place.path c) t ∧ (∀ n, RootAt (Place.path c) n → n ≤ t) ∧
      ch ((Place.path c).take t) = (Place.path c).take t := by
  induction h with
  | stop hst => exact Or.inl ⟨rfl, hst⟩
  | @swap s n π π' hf hs hr hb h ih =>
    rcases ih with ⟨rfl, hall⟩ | hex
    · right
      have hn := hf.1.le_length
      by_cases he : ch ((Place.path π).take n) = (Place.path π).take n
      · rw [next_self he] at hall ⊢
        rw [he, List.length_take, min_eq_left hn] at hall
        exact ⟨n, hf.1, hall, he⟩
      · rw [next_swap he] at hall ⊢
        obtain ⟨dd, hrr⟩ := hr he
        have hO := hch.rep _ dd hrr
        have hpath : Place.path (rP (swapK ((Place.path π).take n)
            (ch ((Place.path π).take n))) π) =
            ch ((Place.path π).take n) ++ (Place.path π).drop n := by
          rw [path_rP, swap_one (List.take_prefix _ _), List.length_take, min_eq_left hn]
        rw [hpath] at hall ⊢
        obtain ⟨hrt, htk⟩ := rootAt_of_prefix hO.root2 (List.prefix_append _ _)
        refine ⟨_, hrt, hall, ?_⟩
        rw [htk]
        exact hch.one _ _ dd hO
    · exact Or.inr hex

/-- **The last row of the path of a canonical place is the representative of its class.** -/
theorem row0_fixed (hch : ClassChoice w ch) {π : Place} (hc : Canon w ch 0 π π) {q y : Key}
    {l : Nat} (hp : Place.path π = q ++ [.label l, .position 0] ++ y) (hy : NoLabel y) :
    ch (q ++ [.label l, .position 0]) = q ++ [.label l, .position 0] := by
  have hroot : RootAt (Place.path π) (q.length + 2) := by
    rw [hp]
    refine ⟨by omega, l, ?_, ?_⟩
    · rw [List.append_assoc, List.getElem?_append_right (by omega)]
      simp
    · rw [List.append_assoc, List.getElem?_append_right (by omega)]
      simp
  have hmax : ∀ n, RootAt (Place.path π) n → n ≤ q.length + 2 := by
    rw [hp]
    exact rootAt_le_noLabel hy
  have htake : (Place.path π).take (q.length + 2) = q ++ [.label l, .position 0] := by
    rw [hp, List.take_append_of_le_length (by simp)]
    have e : q.length + 2 = (q ++ [Segment.label l, Segment.position 0]).length := by simp
    rw [e, List.take_length]
  rcases canon_last hch hc with ⟨-, hall⟩ | ⟨t, ht, htm, hfix⟩
  · have := hall _ hroot
    omega
  · have e : t = q.length + 2 := le_antisymm (hmax t ht) (htm _ hroot)
    subst e
    rwa [htake] at hfix

end Canon

/-! ## From a check of `FramesSited` to a `FrameHold` check -/

section OfR

variable {C : FrameHold.Check} {C' : FramesSitedProof.Check}

mutual

theorem ofRV (hi : ∀ i, C'.inst i → C.inst i)
    (hb : ∀ Φ op t j, C'.bind Φ.instance t → C.bind Φ op t j) {v : Value}
    (h : FramesSitedProof.HoldV C' v) : FrameHold.HoldV C v :=
  match h with
  | .bool b => .bool b
  | .num q => .num q
  | .amt q m => .amt q m
  | .text s => .text s
  | .range ha hb' => .range (ofRV hi hb ha) (ofRV hi hb hb')
  | .list ht => .list fun t h' => ofRT hi hb (ht t h')
  | .inst hI => .inst (ofRI hi hb hI)
  | .keyed hr hv =>
    .keyed (fun r h' => ofRI hi hb (hr r h')) (fun r h' p hp => ofRV hi hb (hv r h' p hp))
termination_by structural h

theorem ofRT (hi : ∀ i, C'.inst i → C.inst i)
    (hb : ∀ Φ op t j, C'.bind Φ.instance t → C.bind Φ op t j) {t : Thunk}
    (h : FramesSitedProof.HoldT C' t) : FrameHold.HoldT C t :=
  match h with
  | .ready hv => .ready (ofRV hi hb hv)
  | .pending hF => .pending (ofRF hi hb hF)
termination_by structural h

theorem ofRI (hi : ∀ i, C'.inst i → C.inst i)
    (hb : ∀ Φ op t j, C'.bind Φ.instance t → C.bind Φ op t j) {i : Instance}
    (h : FramesSitedProof.HoldI C' i) : FrameHold.HoldI C i :=
  match h with
  | .mk hc ha => .mk (hi _ hc) fun a h' => ofRT hi hb (ha a h')
termination_by structural h

theorem ofRF (hi : ∀ i, C'.inst i → C.inst i)
    (hb : ∀ Φ op t j, C'.bind Φ.instance t → C.bind Φ op t j) {Φ : Frame}
    (h : FramesSitedProof.HoldF C' Φ) : FrameHold.HoldF C Φ :=
  match h with
  | .mk hI hbs hcs =>
    .mk (ofRI hi hb hI) (fun b h' => ofRT hi hb (hbs b h')) fun _ b hk =>
      hb _ _ _ _ (hcs b (List.mem_of_getElem? hk))
termination_by structural h

end

end OfR

/-! ## The reached roots in the frame form -/

/-- **The check of the reached roots** (`Reach`, G4), on the binders the check of the regions. -/
def ReachL (w : World) : Check where
  inst i := (Reach w).inst i
  bind Φ _ t _ := (Reach w).bind Φ.instance t

theorem reachF {Φ : Frame} (h : HoldF (ReachL w) Φ) : FramesSitedProof.HoldF (Reach w) Φ :=
  MadeXProof.toRF (C := ReachL w) (C' := Reach w) (fun _ h => h) (fun _ _ _ _ h => h) h

variable {c : Ctx}

/-- **The widening world keeps `ReachL`.** -/
theorem worldCheck_reachL (hS : Setup c A L) :
    WorldCheck (c.widening A L) A (ReachL (c.widening A L)) where
  root := (worldCheck_reach hS).root
  app hg hF hm := (worldCheck_reach hS).app hg (reachF hF) hm
  row hg hF hD hm hT hb hr j hj := (worldCheck_reach hS).row hg (reachF hF) hD hm hT hb hr j hj
  sup hF hb hD hm hT hs hN := (worldCheck_reach hS).sup (reachF hF) hb hD hm hT hs hN
  list hg hF _ hm hv ht _ _ _ :=
    (worldCheck_reach hS).list hg (reachF hF) hm hv (List.mem_of_getElem? ht)
  pend _ _ hF := (worldCheck_reach hS).pend (reachF hF)

/-- **The swap of a root for a root of its class keeps a frame of `ReachL`** below the root: the root
is on the path of the frame, so reached, and so is the other root of its class, whose instance
`AInstanceAt` reaches, so its roots are roots and reached. -/
theorem reachL_swap (hS : Setup c A L) {R R' : Key} {dd : Nat}
    (hO : OneClass (c.widening A L) R R' dd) {Φ : Frame} (hF : HoldF (ReachL (c.widening A L)) Φ)
    (ho : oF (Below R R) Φ) : HoldF (ReachL (c.widening A L)) (rF (swapK R R') Φ) := by
  have E := env_widening hS
  have hFR := reachF hF
  have hp : R <+: Φ.instance.path := (oI_path _ ((oF_iff _ Φ).1 ho).1).elim id id
  obtain ⟨hn, ht⟩ := rootAt_of_prefix hO.root1 hp
  obtain ⟨dd', hR', hre⟩ := hFR.instance'.holds.2.2 _ hn
  rw [ht] at hR' hre
  have he := isRoot_unique E hO.root1 hR'
  subst he
  obtain ⟨rs, hA⟩ := hO.reached.mp hre
  have hI := (aInst_hold E (worldCheck_reach hS) hA
    (sited_iff.mpr ⟨_, isRoot_site E hO.root2⟩)).1.holds
  exact Lemma.Ir.FrameHold.hold_rF (K := Below R R) (C := ReachL (c.widening A L))
    (C' := ReachL (c.widening A L))
    (fun _ hi hoi => reach_inst_swap E hO hI.1.2.1 hI.2.2 hi hoi)
    (fun _ _ _ _ hc hΨ ht => by
      show (Reach (c.widening A L)).bind (rF (swapK R R') _).instance _
      rw [OutcomeChain.rF_instance]
      exact bind_swap hO hc (oF_instance _ hΨ) ht) hF ho

/-- **The run keeps `ReachL`** in the widening world. -/
theorem keeps_reachL (hS : Setup c A L) : Keeps (c.widening A L) A (ReachL (c.widening A L)) :=
  keeps_of (env_widening hS) (worldCheck_reachL hS) fun hO _ hF ho => reachL_swap hS hO hF ho

/-- The frame of every entry of the answer of `total` satisfies `ReachL` in the widening world. -/
theorem entry_reachL {es : List Entry} {e : Entry} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    HoldF (ReachL (c.widening A L)) e.place.frame :=
  ofRF (C := ReachL (c.widening A L)) (C' := Reach (c.widening A L)) (fun _ h => h)
    (fun _ _ _ _ h => h) (entry_reach hS hT he)

variable {es : List Entry} {e : Entry} {ch : Key → Key} {rec : Place → ARec → Prop}

/-- **Every place of the table of `query` is in a frame of `ReachL`**, when the records of the run
are exact. -/
theorem ids_reachL (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) {π : Place}
    (h : Ids .query (c.widening A L) ch e.place rec π) :
    HoldF (ReachL (c.widening A L)) π.frame := by
  have E : Env (c.widening A L) A L := env_widening hS
  exact (ids_hold E (keeps_reachL hS) hch
    (fun σ a hg hF ha => rep_hold (worldCheck_reachL hS) E.ranked hg hF (hrep σ a ha))
    (answer_good_widening hS (chOf c A L) hT e he) (entry_reachL hS hT he) h).2

/-! ## `hrep0` -/

/-- **`hrep0`: a row at the position `0` among the instances of a finite set of canonical places of
the table of `query` is the representative of its class and reached.** -/
theorem rowsS_rep0 (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) (s : Finset Place)
    (hs : ∀ π ∈ s, π ∈ KCanon .query (c.widening A L) ch e.place rec) (d : Nat) :
    ∀ j ∈ rowsS (c.widening A L) A s d, ∀ q l, j.path = q ++ [.label l, .position 0] →
      ch j.path = j.path ∧ Ren.Reached (c.widening A L) j.path d := by
  intro j hj q l hq
  have E : Env (c.widening A L) A L := env_widening hS
  have hjS := (Finset.mem_filter.mp hj).1
  obtain ⟨⟨π, hπ, hx⟩, -⟩ := mem_instS.mp hjS
  obtain ⟨y, hy, hny⟩ := ancL_prefix _ _ rfl j hx
  have hp : Place.path π = q ++ [.label l, .position 0] ++ y := by
    show π.frame.instance.path = _
    rw [hy, hq]
  have hfix := row0_fixed hch (hs π hπ).2 hp hny
  rw [hq]
  refine ⟨hfix, ?_⟩
  have hroot : RootAt (Place.path π) (q.length + 2) := by
    rw [hp]
    refine ⟨by omega, l, ?_, ?_⟩
    · rw [List.append_assoc, List.getElem?_append_right (by omega)]
      simp
    · rw [List.append_assoc, List.getElem?_append_right (by omega)]
      simp
  have htake : (Place.path π).take (q.length + 2) = q ++ [.label l, .position 0] := by
    rw [hp, List.take_append_of_le_length (by simp)]
    have e : q.length + 2 = (q ++ [Segment.label l, Segment.position 0]).length := by simp
    rw [e, List.take_length]
  have hF := reachF (ids_reachL hS hT he hch hrep (hs π hπ).1)
  obtain ⟨dd', hR', hre⟩ := hF.instance'.holds.2.2 _ hroot
  rw [htake] at hR' hre
  have hcw : ∀ π ∈ s, HoldF (CW (c.widening A L) A) π.frame :=
    fun π hπ => (ids_cw_widening hS hT he hch hrep (hs π hπ).1).2
  obtain ⟨q', l', k, hje, -, hk⟩ := rowsS_cases hcw hj
  have hq' := hq
  rw [hje] at hq'
  simp only [Instance.path] at hq'
  obtain ⟨hqq, hll⟩ := List.append_inj' hq' rfl
  simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at hll
  obtain ⟨rfl, rfl⟩ := hll
  subst hqq
  rcases hk with ⟨-, hroot', -⟩ | ⟨n, -, h1, -⟩
  · have := isRoot_unique E hroot' hR'
    subst this
    exact hre
  · omega

/-- **`canon` of `PlaceCounts` for `query`, the rows done**: `canon_widening_reps` with `hrep0`
discharged (`rowsS_rep0`); left is type soundness at the nodes of the bound (`hwithin`). -/
theorem canon_widening_within (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a)
    (hwithin : ∀ s : Finset Place,
      (∀ π ∈ s, π ∈ KCanon .query (c.widening A L) ch e.place rec) →
      ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (gMemo (c.widening A L) A)
        (instS (c.widening A L) A s d) (c.prog.framesOf A L.rows d) ro,
      ∀ Φ ∈ n.2.2.2.2, lenOf (tMemo (c.widening A L) A ⟨Φ, n.1⟩) ≤ n.2.2.2.1.length) :
    FinLe (KCanon .query (c.widening A L) ch e.place rec) (Dc c.prog A L.rows) :=
  canon_widening_reps hS hT he hch hrep
    (fun s hs d => rowsS_rep0 hS hT he hch hrep s hs d) hwithin

end Lemma.Link.RoomCount
