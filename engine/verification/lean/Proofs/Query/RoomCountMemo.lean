module
public import Proofs.Query.RoomCountCanon
public import Proofs.QueryRoomCover
public import Proofs.QueryPinnedUnique
public import Proofs.Query.RoomCountLegitMust

/-! Layer 9 of the room (route B), G14 for `query`, the first piece of lc-run-9's gap 1: **the memo
`M` of the bound and the cover `hX`**, and the premise `hrec` of `canon_widening` from the records
of the run.

- The records (`rep_hold`): a record exact for its place (`ARec.Rep`) reads by `MayReadOwn`
  (`readsOwn`) and reaches its families by `MayReadOwn` (`familiesRead`), and every such read is a
  read of the world (`Record.mayReadOwn_mayRead`), so any check the world keeps
  (`FrameHold.WorldCheck`) holds at the reads and families of the record of a good place in a frame
  that satisfies it (`hold_mayRead`, `RankedWorld.read`). With the run's records exact
  (`ARec.Rep`, what `WorldRep.finished`, `materialize_spec` and `compute` give), `hrec` holds.
- The list places of the binders are good (`Pin`): a binder at a position `j + 1` is over a good
  list place (`FrameHold.WorldCheck.list` has the place good); the run keeps it (`keeps_pin`).
- The memo (`liftMemo`): at a lifted place `⟨liftF Φ, x⟩` with `Φ` legit with `ZeroCh`
  (`LiftSrc`, on which `liftF` is injective, `liftF_inj`), the one thunk `.pending x Φ` when
  `⟨Φ, x⟩` changes, else an outcome of `⟨Φ, x⟩`; in the widening and the accepting worlds a good
  place that does not change has one outcome (`pinned_unique`, `pinned_uniqueA`), so the memo holds
  it (`PinnedMemo`, `pinnedMemo_widening`, `pinnedMemo_accepting`).
- The binders (`bindsIn_lift`): every binder of a frame that is legit, has `ZeroCh` and `Pin` is
  bound in `liftMemo` as `BindsIn` asks: at `0` to the one thunk of the list that changes, at
  `j + 1` to the element `j` of the one outcome of the list that does not.
- The cover (`lift_cover`): a good place in such a frame whose instance is in `I` is, lifted, a
  place the bound counts (`cover_occR`, with the occurrence of `TiedW`).
- `canon_widening_rep`: `canon_widening` with `M := liftMemo`, no `hrec` (the run's records are
  exact) and no `hX` (the instances of the frames of the canonical places are in `I`). Left: `I`,
  `hI`, `hn`.
- `must` (`canon_accepting_split`): the canonical places of the table of `must` split by their
  frame: legit in the accepting world (`KCanonL`: `liftP` injective, `ZeroCh` from
  `changes_accepting`, the same cover; at most `bound` per family of at most `framesOf` instances,
  two families), or with a binder of the entry that the accepting world does not make (`KCanonE`,
  an `EntryBind`: a premise `FinLe .. bound`), so `Dc = Cm * bound` with `Cm = 3`. Left: the two
  families with `hI`, `hn`, and the count of `KCanonE`. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key}

/-! ## The records of the run -/

/-- **The reads and families of an exact record keep every check the world keeps**: they are
reached by reads of the world (`readsOwn`, `familiesRead`). -/
theorem rep_hold {C : Check} (H : WorldCheck w A C) (hR : RankedWorld w A) {σ : Place} {a : ARec}
    (hg : GoodP w A σ) (hF : HoldF C σ.frame) (ha : ARec.Rep w σ a) :
    ∀ π ∈ a.reads ++ a.families, GoodP w A π ∧ HoldF C π.frame := by
  have step : ∀ {ρ ρ' : Place}, GoodP w A ρ → HoldF C ρ.frame → MayReadOwn w ρ ρ' →
      GoodP w A ρ' ∧ HoldF C ρ'.frame := fun hg hF h =>
    ⟨(hR.read hg (Record.mayReadOwn_mayRead h)).1,
      hold_mayRead H hR (Record.mayReadOwn_mayRead h) hg hF⟩
  have chain : ∀ {ρ : Place}, Relation.ReflTransGen (MayReadOwn w) σ ρ →
      GoodP w A ρ ∧ HoldF C ρ.frame := by
    intro ρ hr
    induction hr with
    | refl => exact ⟨hg, hF⟩
    | tail _ hs ih => exact step ih.1 ih.2 hs
  intro π hπ
  rcases List.mem_append.mp hπ with h | h
  · exact step hg hF (ha.readsOwn π h)
  · exact chain (ha.familiesRead π h)

/-! ## The list places of the binders are good -/

/-- The check: a binder at a position other than `0` is over a good list place. -/
def Pin (w : World) (A : Annotations) : Check where
  inst _ := True
  bind Φ op _ j := j = 0 ∨ ∃ l b, op.bodyOp? = some (l, b) ∧ GoodP w A ⟨Φ, l⟩

/-- **The world keeps `Pin`.** -/
theorem worldCheck_pin : WorldCheck w A (Pin w A) where
  root := trivial
  app := fun _ _ _ => trivial
  row := fun _ _ _ _ _ _ _ _ _ => trivial
  sup := fun _ _ _ _ _ _ _ => trivial
  list := by
    intro π v ts j t hg _ _ _ _ _ op b hb
    obtain ⟨Φ, l⟩ := π
    exact Or.inr ⟨l, b, hb, hg⟩
  pend := fun _ _ _ => Or.inl rfl

/-- **The swap of a root for a root of its class keeps `Pin`** at a frame below the root. -/
theorem pin_swap (E : Env w A L) {R R' : Key} {dd : Nat} (hO : OneClass w R R' dd) {Φ : Frame}
    (hF : HoldF (Pin w A) Φ) (ho : oF (Below R R) Φ) : HoldF (Pin w A) (rF (swapK R R') Φ) := by
  have hW := E.wlaws hO
  have hrw : ∀ k, Below R R' k → Key.rows (swapK R R' k) = Key.rows k :=
    fun k hk => rows_swap hO hk
  refine Lemma.Ir.FrameHold.hold_rF (K := Below R R') (fun _ _ _ => trivial)
    (fun Ψ op t j hc hΨ _ => ?_) hF (oF_mono (fun _ hk => hk.elim Or.inl Or.inl) ho)
  rcases hc with rfl | ⟨l, b, hb, hg⟩
  · exact Or.inl rfl
  · have hp : oP (Below R R') (⟨Ψ, l⟩ : Place) := hΨ
    exact Or.inr ⟨l, b, hb, (goodP_iff hW.laws hrw hp).mpr hg⟩

/-- **The run keeps `Pin`.** -/
theorem keeps_pin (E : Env w A L) : Keeps w A (Pin w A) where
  world := worldCheck_pin
  swap hO _ hF ho := pin_swap E hO hF ho
  cond hg hF _ hl hv hk :=
    HoldF.extend hF (HoldV.asList_inv (hold_mayOut worldCheck_pin E.ranked hl hg hF) hv _
      (List.mem_of_getElem? hk)) (Or.inr ⟨_, _, rfl, hg⟩)

/-- **The frame of every entry of the answer of `total` satisfies `Pin` in the widening world**:
the list place of a binder of the answer is an entry of the answer, good there. -/
theorem entry_pin_widening {c : Ctx} {es : List Entry} {e : Entry} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    HoldF (Pin (c.widening A L) A) e.place.frame :=
  entry_hold_answer hT he (fun _ => trivial)
    (fun _ _ l b _ _ _ _ a hb ham hap _ _ _ =>
      Or.inr ⟨l, b, hb, hap ▸ answer_good_widening hS (chOf c A L) hT a ham⟩)

/-! ## The memo -/

/-- The frames a lifted frame is told from: legit, with every binder at `0` over a list that
changes. `liftF` is injective on them (`liftF_inj`). -/
def LiftSrc (w : World) (Φ : Frame) : Prop := HoldF (Legit w) Φ ∧ ZeroCh w Φ

/-- **The memo of the bound**: at the lift of a place in a frame of `LiftSrc`, the one thunk
`.pending x Φ` when the place changes (the list its binder at `0` stands for), else an outcome of
the place; nothing elsewhere. -/
noncomputable def liftMemo (w : World) : Memo := fun π =>
  if h : ∃ Φ, LiftSrc w Φ ∧ liftF Φ = π.frame then
    if w.Changes ⟨h.choose, π.expr⟩ then some (.val (.list [.pending π.expr h.choose]))
    else if h' : ∃ o, MayOut w ⟨h.choose, π.expr⟩ o then some h'.choose else none
  else none

theorem liftMemo_eq {Φ : Frame} (hΦ : LiftSrc w Φ) (x : Expr) :
    liftMemo w ⟨liftF Φ, x⟩ = if w.Changes ⟨Φ, x⟩ then some (.val (.list [.pending x Φ]))
      else if h' : ∃ o, MayOut w ⟨Φ, x⟩ o then some h'.choose else none := by
  have h : ∃ Φ', LiftSrc w Φ' ∧ liftF Φ' = liftF Φ := ⟨Φ, hΦ, rfl⟩
  have he : h.choose = Φ :=
    liftF_inj h.choose_spec.1.1 hΦ.1 h.choose_spec.1.2 hΦ.2 h.choose_spec.2
  unfold liftMemo
  rw [dite_eq_left_of_eq_true (eq_true h)]
  simp only [he]

/-- At a place that changes, the memo holds the one thunk of the list. -/
theorem liftMemo_changes {Φ : Frame} (hΦ : LiftSrc w Φ) {x : Expr} (hc : w.Changes ⟨Φ, x⟩) :
    liftMemo w ⟨liftF Φ, x⟩ = some (.val (.list [.pending x Φ])) := by
  rw [liftMemo_eq hΦ, ite_eq_left_of_eq_true _ _ (eq_true hc)]

/-- **At a good place that does not change, the memo holds its one outcome**: what a world where a
good place with one outcome is one that may have no `present` source, and a good place that may have
one changes, gives (`pinnedMemo_of`). -/
def PinnedMemo (w : World) (A : Annotations) : Prop :=
  ∀ {Φ : Frame} {x : Expr} {o : Outcome}, LiftSrc w Φ → GoodP w A ⟨Φ, x⟩ → ¬ w.Changes ⟨Φ, x⟩ →
    MayOut w ⟨Φ, x⟩ o → liftMemo w ⟨liftF Φ, x⟩ = some o

theorem pinnedMemo_of
    (huniq : ∀ π, GoodP w A π → ¬ MayBePresent w π → ∀ o o', MayOut w π o → MayOut w π o' →
      o = o')
    (hfix : ∀ π, GoodP w A π → MayBePresent w π → w.Changes π) : PinnedMemo w A := by
  intro Φ x o hΦ hg hnc ho
  have hex : ∃ o, MayOut w ⟨Φ, x⟩ o := ⟨o, ho⟩
  rw [liftMemo_eq hΦ, ite_eq_right_of_eq_false _ _ (eq_false hnc),
    dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg some (huniq _ hg (fun hm => hnc (hfix _ hg hm)) _ _ hex.choose_spec ho)

/-- **In the widening world, at a good place that does not change, the memo holds its one
outcome** (`pinned_unique`, `changes_widening`). -/
theorem pinnedMemo_widening {c : Ctx} (hS : Setup c A L) : PinnedMemo (c.widening A L) A :=
  pinnedMemo_of (fun _ hg hnp _ _ h h' => pinned_unique hS hg hnp h h') (changes_widening hS)

/-- **In the accepting world, at a good place that does not change, the memo holds its one
outcome** (`pinned_uniqueA`, `changes_accepting`). -/
theorem pinnedMemo_accepting {c : Ctx} (hS : Setup c A L) : PinnedMemo (c.accepting A L) A :=
  pinnedMemo_of (fun _ hg hnp _ _ h h' => pinned_uniqueA hS hg hnp h h') (changes_accepting hS)

/-! ## The binders are bound in the memo -/

/-- **Every binder of a legit frame with `ZeroCh` and `Pin` is bound in `liftMemo`**: at `0` to the
one thunk of its list, which changes (`ZeroCh`); at `j + 1` to the element `j` of the one outcome of
its list, which is good (`Pin`) and does not change (`Legit`). -/
theorem bindsIn_lift (hPM : PinnedMemo w A) (i : Instance) (ow : Option Nat) :
    ∀ bs : List ((Thunk × Nat) × Expr), HoldF (Legit w) (.mk i bs ow) → ZeroCh w (.mk i bs ow) →
      (∀ (k : Nat) (b : (Thunk × Nat) × Expr), bs[k]? = some b →
        (Pin w A).bind (outside i bs ow k) b.2 b.1.1 b.1.2) →
      BindsIn (liftMemo w) i ow bs
  | [], _, _, _ => trivial
  | ((t, j), op) :: bs, hL, hz, hP => by
    have hLt := holdF_tail hL
    have hzt := zeroCh_tail hz
    refine ⟨bindsIn_lift hPM i ow bs hLt hzt fun k b hk => hP (k + 1) b hk, ?_⟩
    have hsrc : LiftSrc w (.mk i bs ow) := ⟨hLt, hzt⟩
    obtain ⟨l, b, hb, h⟩ := holdF_head hL
    rcases h with ⟨rfl, rfl, -⟩ | ⟨j', rfl, hnc, v, ts, hm, hv, ht⟩
    · obtain ⟨l', b', hb', hch⟩ := hz 0 _ op rfl
      rw [hb] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      exact ⟨l, b, .list [.pending l (.mk i bs ow)], [.pending l (.mk i bs ow)], hb,
        liftMemo_changes hsrc hch, rfl, by simp⟩
    · rcases hP 0 _ rfl with h0 | ⟨l', b', hb', hg⟩
      · simp at h0
      · rw [hb] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact ⟨l, b, v, ts, hb, hPM hsrc hg hnc hm, hv, by simpa using ht⟩

/-! ## The cover -/

/-- **The cover of the bound for a place of the world**: a good place in a frame that is legit, has
`ZeroCh` and `Pin`, whose instance is among the instances `I` of its definition, is, lifted, a place
of the nodes of the roots or of the sizes with the memo `liftMemo` (`cover_occR`, with the
occurrence its tie gives). -/
theorem lift_cover (hsh : Shaped w.ctx.prog A) (hPM : PinnedMemo w A) (N : Nat)
    (I : Nat → Finset Instance) {π : Place} (hg : GoodP w A π) (hL : HoldF (Legit w) π.frame)
    (hz : ZeroCh w π.frame) (hP : HoldF (Pin w A) π.frame)
    (hI : π.frame.instance ∈ I π.frame.instance.definition) :
    liftP π ∈ BoundProof.rootPlaces w.ctx.prog A N (liftMemo w) I ∨
      liftP π ∈ sizeOfPlaces w.ctx.prog I := by
  obtain ⟨⟨i, bs, ow⟩, x⟩ := π
  cases hg with
  | mk ht _ =>
    obtain ⟨r, l, d, Γ, ns, ops, a, hd, hocc, -, -⟩ := ht
    have hid : i.definition = d := hd.symm
    have hi : i ∈ I d := hid ▸ hI
    exact cover_occR (I := I) (N := N) (M := liftMemo w) hsh hocc i bs hi hid rfl
      (bindsIn_lift hPM i ow bs hL hz hP.binds)

/-! ## `canon` of `PlaceCounts` for `query`, the memo and the cover given -/

/-- **`canon_widening` with the memo and the cover discharged**: the canonical places of the table
of `query` from an entry of the answer of `total`, whose records are exact (`ARec.Rep`), are held by
a finset of at most `Dc` places when the instances `I` hold the instance of the frame of every
canonical place (`hIX`), have at most `framesOf` instances per definition (`hI`), and the nodes of
`liftMemo` at most their frames (`hn`). -/
theorem canon_widening_rep {c : Ctx} {es : List Entry} {e : Entry} {rec : Place → ARec → Prop}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) (I : Nat → Finset Instance)
    (hI : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      (I d).card ≤ c.prog.framesOf A L.rows d)
    (hn : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (liftMemo (c.widening A L)) (I d)
        (c.prog.framesOf A L.rows d) ro, n.2.2.2.2.card ≤ n.2.1)
    (hIX : ∀ π ∈ KCanon .query (c.widening A L) ch e.place rec,
      π.frame.instance ∈ I π.frame.instance.definition) :
    FinLe (KCanon .query (c.widening A L) ch e.place rec) (Dc c.prog A L.rows) := by
  have E := env_widening hS
  have hg0 := answer_good_widening hS (chOf c A L) hT e he
  have hrecL : ∀ σ a, GoodP (c.widening A L) A σ → HoldF (Legit (c.widening A L)) σ.frame →
      rec σ a → ∀ π ∈ a.reads ++ a.families, GoodP (c.widening A L) A π ∧
        HoldF (Legit (c.widening A L)) π.frame :=
    fun σ a hg hF ha => rep_hold worldCheck_legit E.ranked hg hF (hrep σ a ha)
  have hrecP : ∀ σ a, GoodP (c.widening A L) A σ → HoldF (Pin (c.widening A L) A) σ.frame →
      rec σ a → ∀ π ∈ a.reads ++ a.families, GoodP (c.widening A L) A π ∧
        HoldF (Pin (c.widening A L) A) π.frame :=
    fun σ a hg hF ha => rep_hold worldCheck_pin E.ranked hg hF (hrep σ a ha)
  refine canon_widening hS hT he hch hrecL (liftMemo (c.widening A L)) I hI hn ?_
  intro π hπ
  have hL := ids_legit E hch hrecL hg0 (entry_legit_widening hS hT he) hπ.1
  have hP := ids_hold E (keeps_pin E) hch hrecP hg0 (entry_pin_widening hS hT he) hπ.1
  exact lift_cover hS.planned.haccepted.hshaped (pinnedMemo_widening hS) L.rows I hL.1 hL.2
    (zeroCh_of_legit (changes_widening hS) (OutcomeChain.goodP_frame hL.1) hL.2) hP.2
    (hIX π hπ)

/-! ## `canon` of `PlaceCounts` for `must`, split by the binders of the entry -/

/-- **The frame of every entry of the answer of `total` satisfies `Pin` in the accepting world**:
the list place of a binder of the answer is an entry of the answer, good there. -/
theorem entry_pin_accepting {c : Ctx} {es : List Entry} {e : Entry} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    HoldF (Pin (c.accepting A L) A) e.place.frame :=
  entry_hold_answer hT he (fun _ => trivial)
    (fun _ _ l b _ _ _ _ a hb ham hap _ _ _ =>
      Or.inr ⟨l, b, hb, hap ▸ answer_good_accepting hS (chOfA c A L) hT a ham⟩)

/-- The canonical places of the table of `must` in a frame that is legit in the accepting world. -/
def KCanonL (w : World) (ch : Key → Key) (π₀ : Place) (rec : Place → ARec → Prop) : Set Place :=
  {π | π ∈ KCanon .must w ch π₀ rec ∧ HoldF (Legit w) π.frame}

/-- The other canonical places of the table of `must`: in a frame with a binder of the entry that the
accepting world does not make (`EntryBind`). -/
def KCanonE (w : World) (ch : Key → Key) (π₀ : Place) (rec : Place → ARec → Prop) : Set Place :=
  {π | π ∈ KCanon .must w ch π₀ rec ∧ ¬ HoldF (Legit w) π.frame}

/-- **The legit part of `canon` for `must`, for one family of instances**: the canonical places of
the table of `must`, from an entry of the answer of `total`, whose records are exact, in a frame
that is legit in the accepting world and whose instance is in `I`, are held by a finset of at most
`bound` places when `I` has at most `framesOf` instances per definition (`hI`) and the nodes of
`liftMemo` at most their frames (`hn`). -/
theorem canonL_accepting {c : Ctx} {es : List Entry} {e : Entry} {rec : Place → ARec → Prop}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hch : ClassChoice (c.accepting A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.accepting A L) σ a) (I : Nat → Finset Instance)
    (hI : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      (I d).card ≤ c.prog.framesOf A L.rows d)
    (hn : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (liftMemo (c.accepting A L)) (I d)
        (c.prog.framesOf A L.rows d) ro, n.2.2.2.2.card ≤ n.2.1) :
    FinLe {π | π ∈ KCanonL (c.accepting A L) ch e.place rec ∧
      π.frame.instance ∈ I π.frame.instance.definition} (c.prog.bound A L.rows) := by
  have E := env_accepting hS
  have hg0 := answer_good_accepting hS (chOfA c A L) hT e he
  have hrecP : ∀ σ a, GoodP (c.accepting A L) A σ → HoldF (Pin (c.accepting A L) A) σ.frame →
      rec σ a → ∀ π ∈ a.reads ++ a.families, GoodP (c.accepting A L) A π ∧
        HoldF (Pin (c.accepting A L) A) π.frame :=
    fun σ a hg hF ha => rep_hold worldCheck_pin E.ranked hg hF (hrep σ a ha)
  have hrecM : ∀ σ a, GoodP (c.accepting A L) A σ →
      HoldF (LegitM (c.accepting A L) (c.widening A L)) σ.frame → rec σ a →
      ∀ π ∈ a.reads ++ a.families, GoodP (c.accepting A L) A π ∧
        HoldF (LegitM (c.accepting A L) (c.widening A L)) π.frame :=
    fun σ a hg hF ha => rep_hold worldCheck_legitM E.ranked hg hF (hrep σ a ha)
  have hgood : ∀ π ∈ KCanonL (c.accepting A L) ch e.place rec, GoodP (c.accepting A L) A π :=
    fun π hπ => (ids_legitM_accepting hS hT he E hch hrecM hπ.1.1).1
  have hz : ∀ π ∈ KCanonL (c.accepting A L) ch e.place rec, ZeroCh (c.accepting A L) π.frame :=
    fun π hπ => zeroCh_of_legit (changes_accepting hS) (OutcomeChain.goodP_frame (hgood π hπ)) hπ.2
  have hinj : Set.InjOn liftP {π | π ∈ KCanonL (c.accepting A L) ch e.place rec ∧
      π.frame.instance ∈ I π.frame.instance.definition} :=
    liftP_injOn fun π hπ => ⟨hπ.1.2, hz π hπ.1⟩
  refine finLe_bound c.prog A L.rows (liftMemo (c.accepting A L)) I _ hinj hI hn ?_
  intro π hπ
  have hP := ids_hold E (keeps_pin E) hch hrecP hg0 (entry_pin_accepting hS hT he) hπ.1.1.1
  exact lift_cover hS.planned.haccepted.hshaped (pinnedMemo_accepting hS) L.rows I
    (hgood π hπ.1) hπ.1.2 (hz π hπ.1) hP.2 hπ.2

/-- **`canon` of `PlaceCounts` for `must`, split by the binders of the entry**: the canonical places
in a legit frame are at most `2 * bound` when their instances lie in two families `I₁`, `I₂` of at
most `framesOf` instances per definition each (`canonL_accepting`; the accepting world has up to
`2 * N` representatives of the rows of a definition and the rows the entry reaches, against
`framesOf`'s `2 * N`, g14.md G14 run 1), so with the places in a frame with a binder of the entry
at most `bound` (`hE`) they are at most `Dc = Cm * bound`, `Cm = 3`. -/
theorem canon_accepting_split {c : Ctx} {es : List Entry} {e : Entry} {rec : Place → ARec → Prop}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hch : ClassChoice (c.accepting A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.accepting A L) σ a) (I₁ I₂ : Nat → Finset Instance)
    (hI₁ : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      (I₁ d).card ≤ c.prog.framesOf A L.rows d)
    (hn₁ : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (liftMemo (c.accepting A L)) (I₁ d)
        (c.prog.framesOf A L.rows d) ro, n.2.2.2.2.card ≤ n.2.1)
    (hI₂ : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      (I₂ d).card ≤ c.prog.framesOf A L.rows d)
    (hn₂ : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (liftMemo (c.accepting A L)) (I₂ d)
        (c.prog.framesOf A L.rows d) ro, n.2.2.2.2.card ≤ n.2.1)
    (hIX : ∀ π ∈ KCanonL (c.accepting A L) ch e.place rec,
      π.frame.instance ∈ I₁ π.frame.instance.definition ∨
        π.frame.instance ∈ I₂ π.frame.instance.definition)
    (hE : FinLe (KCanonE (c.accepting A L) ch e.place rec) (c.prog.bound A L.rows)) :
    FinLe (KCanon .must (c.accepting A L) ch e.place rec) (Dc c.prog A L.rows) := by
  have h₁ := canonL_accepting hS hT he hch hrep I₁ hI₁ hn₁
  have h₂ := canonL_accepting hS hT he hch hrep I₂ hI₂ hn₂
  refine (FinLe.mono ((h₁.union h₂).union hE) ?_).le ?_
  · intro π hπ
    by_cases h : HoldF (Legit (c.accepting A L)) π.frame
    · rcases hIX π ⟨hπ, h⟩ with hi | hi
      · exact Or.inl (Or.inl ⟨⟨hπ, h⟩, hi⟩)
      · exact Or.inl (Or.inr ⟨⟨hπ, h⟩, hi⟩)
    · exact Or.inr ⟨hπ, h⟩
  · simp only [Dc, Cm]
    omega

end Lemma.Link.RoomCount
