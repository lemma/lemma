module
public import Proofs.QueryOutcomeChainSibWA
public import Proofs.QueryOutcomeChainSkel

/-! Part OE of goal 5, run 28, step (b): **the binder case of the siblings** (`OutcomeSib.sib_step`).

`SibG K`: a frame `K` that holds (`HeldO`, the failure of `avoidO` with the makers of the accepting
world) a frame of an instance `i'` with its owner, or an instance made on the path of an instance made
in such a frame, where `i'` has the skeleton of the instance of `K`, has `i'.path = K.instance.path`.

`sib_step`: `SibG K` from `SibG` of the smaller frames of the world and the argument case (`hArg`, a
premise here: what the arguments of the instance of `K` hold). The other ways `K` may hold it:

- its own owner pair: `i' = K.instance`;
- an application on the path of its instance made in a frame of `i'`: the path of `i'` would be
  shorter than that of the instance, but one skeleton has one length;
- a binder at the position `0`: the list place in the frame outside it (`GoodB.zero`), smaller;
- a binder at a position `j + 1`: the element `j` of a source list (`madeXC`) at the list place `κ` in
  the frame outside it. The element satisfies the check of `κ` (`sib_hold` in the accepting world;
  `sib_hold_wa` in the widening world, and for a source of the widening world in the accepting world),
  whose owner part is `Rk` (false: `not_rk_own`, `κ` has the owner of `K` and `i'` the definition and
  the rows of its instance) or `HeldOwn`: the frame outside holds it, smaller. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeSib

open QueryDepthW QueryDepthW.Rank OutcomeChain OutcomeChain.MadeXProof Demand QueryFinitePattern

/-! ## Frames outside a binder -/

theorem outside_outside (i : Instance) (bs : List ((Thunk × Nat) × Expr)) (o : Option Nat)
    (k k' : Nat) : outside i (bs.drop (k + 1)) o k' = outside i bs o (k + 1 + k') := by
  simp only [outside, List.drop_drop]
  congr 2

theorem holdF_outside {C : FrameHold.Check} {i : Instance} {bs : List ((Thunk × Nat) × Expr)}
    {o : Option Nat} (h : FrameHold.HoldF C (.mk i bs o)) (k : Nat) :
    FrameHold.HoldF C (outside i bs o k) := by
  show FrameHold.HoldF C (.mk i (bs.drop (k + 1)) o)
  refine FrameHold.HoldF.mk h.instance' (fun b hb => h.bound b (List.mem_of_mem_drop hb)) ?_
  intro k' b hk
  have h1 : bs[k + 1 + k']? = some b := by
    rw [List.getElem?_drop] at hk
    rw [← hk]
  have := h.binds (k + 1 + k') b h1
  rw [← outside_outside] at this
  exact this

theorem goodF_outside {w : World} {A : Annotations} {i : Instance}
    {bs : List ((Thunk × Nat) × Expr)} {o : Option Nat} (h : GoodF w A (.mk i bs o)) (k : Nat) :
    GoodF w A (outside i bs o k) := by
  show GoodF w A (.mk i (bs.drop (k + 1)) o)
  cases h with
  | mk hi hb =>
  refine GoodF.mk hi fun k' t j op hk => ?_
  have h1 : bs[k + 1 + k']? = some ((t, j), op) := by
    rw [List.getElem?_drop] at hk
    rw [← hk]
  cases hb _ t j op h1 with
  | zero hbo hg =>
    rw [← outside_outside] at hg ⊢
    exact .zero hbo hg
  | pos hbo hj ht =>
    rw [← outside_outside] at ht
    exact .pos hbo hj ht

theorem sizeOf_outside_lt {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {o : Option Nat}
    {k : Nat} {b : (Thunk × Nat) × Expr} (hk : bs[k]? = some b) :
    sizeOf (outside i bs o k) < sizeOf (Frame.mk i bs o) := by
  have e : b :: bs.drop (k + 1) = bs.drop k := (drop_cons_of_getElem? hk).symm
  have h1 := sizeOf_suffix_le (bs.take k) (bs.drop k)
  rw [List.take_append_drop, ← e] at h1
  simp only [List.cons.sizeOf_spec] at h1
  simp only [outside, Frame.mk.sizeOf_spec]
  omega

/-! ## What a frame holds -/

variable {c : Ctx} {A : Annotations} {L : Limits}

/-- **`K` holds a frame with the owner pair `(i, o)`, or an instance made on its path in such a
frame**, with the makers of the accepting world. -/
def HeldO (c : Ctx) (A : Annotations) (L : Limits) (K : Frame) (i : Instance) (o : Option Nat) :
    Prop :=
  ¬ FrameOwn.HoldF (avoidO (c.accepting A L) A (SrcC (c.accepting A L) A c L) i o) K

/-- **The siblings at a frame**: an instance of the skeleton of the instance of `K` whose frame with the
owner of `K` (or a maker on whose path) `K` holds has the path of the instance of `K`. -/
def SibG (c : Ctx) (A : Annotations) (L : Limits) (K : Frame) : Prop :=
  ∀ i', HeldO c A L K i' K.owner → skelI i' = skelI K.instance → i'.path = K.instance.path

/-- The ways a frame may fail `avoidO`. -/
theorem not_holdF_avoidO {wm : World} {Src : Place → Value → Prop} {i' : Instance}
    {o : Option Nat} {K : Frame} (h : ¬ FrameOwn.HoldF (avoidO wm A Src i' o) K) :
    (K.instance = i' ∧ K.owner = o) ∨
    (∃ X M, Anc wm A Src X M K.instance ∧ M.instance = i' ∧ M.owner = o) ∨
    (∃ a ∈ K.instance.arguments, ¬ FrameOwn.HoldT (avoidO wm A Src i' o) a.2) ∨
    (∃ (k : Nat) (b : (Thunk × Nat) × Expr), K.bound[k]? = some b ∧ ¬ FrameOwn.HoldT (avoidO wm A Src i' o) b.1.1) := by
  by_contra hn
  simp only [not_or, not_exists, not_and] at hn
  obtain ⟨h1, h2, h3, h4⟩ := hn
  obtain ⟨⟨d, p, args⟩, bs, ow⟩ := K
  apply h
  refine FrameOwn.HoldF.mk (fun ⟨hi, ho⟩ => h1 hi ho)
    (FrameOwn.HoldI.mk (fun X M hA ⟨hi, ho⟩ => h2 X M hA hi ho) fun a ha => ?_) (fun b hb => ?_)
    (fun _ _ _ => trivial)
  · by_contra hna
    exact h3 a ha hna
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hb
    by_contra hnb
    exact h4 k b hk hnb

/-- **An element that satisfies the check of `κ` and holds the owner pair `(i', o)` makes the frame
of `κ` hold it**, when the rank part fails. -/
theorem heldOwn_of_relT {w0 wm : World} {Src : Place → Value → Prop} {B : FrameHold.Check}
    {Rk0 : Place → Instance → Option Nat → Prop} {κ : Place} {t : Thunk} {i' : Instance}
    {o : Option Nat} (ht : FrameOwn.HoldT (relCheck w0 A Src wm B Rk0 κ) t) (hRk : ¬ Rk0 κ i' o)
    (hn : ¬ FrameOwn.HoldT (avoidO wm A Src i' o) t) : HeldOwn wm A Src κ i' o := by
  intro hK
  apply hn
  refine FrameOwn.HoldT.mono ?_ (fun _ _ _ _ _ => trivial) ?_ ht
  · intro J ⟨_, hJ⟩ X M hA ⟨hi, ho⟩
    rcases hJ X M hA with ⟨_, hok⟩ | hh
    · subst hi ho
      rcases hok with h | h
      · exact hRk h
      · exact h hK
    · exact heldOwn_of_ancHeld hA.1 hi ho hh hK
  · intro i o' hok ⟨hi, ho⟩
    subst hi ho
    rcases hok with h | h
    · exact hRk h
    · exact h hK

theorem rigid_asList {v : Value} (h : v.Rigid) : v.asList? = none := by
  cases h with
  | scalar h =>
    cases v <;> simp_all [view, Value.asList?]
  | range => rfl

/-- A list place is no size of a unit. -/
theorem not_sizeOf_of_list {w : World} {κ : Place} {v : Value} {ts : List Thunk}
    (hm : MayOut w κ (.val v)) (hv : v.asList? = some ts) : ∀ m u, κ.expr ≠ .sizeOf m u := by
  intro m u he
  obtain ⟨Φ, e⟩ := κ
  simp only at he
  subst he
  have := rigid_asList (QuerySimGiven.mayOut_sizeOf_scalar hm v rfl)
  rw [hv] at this
  cases this

/-- **The element of a list place `κ` that satisfies its check and holds a frame of a sibling with the
owner of `κ` makes the frame of `κ` hold it.** -/
theorem held_of_elem {w0 : World} {B : FrameHold.Check} (H0 : TS.Hyp w0 A L) {κ : Place}
    {t : Thunk} {i' : Instance} {v : Value} {ts : List Thunk}
    (ht : FrameOwn.HoldT (relCheck w0 A (SrcC (c.accepting A L) A c L) (c.accepting A L) B
      (Rk w0 A) κ) t)
    (hgκ : GoodP w0 A κ) (hm : MayOut w0 κ (.val v)) (hv : v.asList? = some ts)
    (hd : i'.definition = κ.frame.instance.definition)
    (hrows : Key.rows i'.path = Key.rows κ.frame.instance.path)
    (hn : ¬ FrameOwn.HoldT (avoidO (c.accepting A L) A (SrcC (c.accepting A L) A c L) i'
      κ.frame.owner) t) :
    HeldO c A L κ.frame i' κ.frame.owner := by
  refine heldOwn_of_relT ht ?_ hn
  cases ho : κ.frame.owner with
  | none => exact fun h => h
  | some Y => exact not_rk_own H0 hgκ (not_sizeOf_of_list hm hv) ho hd hrows

/-! ## The step -/

/-- **The binder case**: `SibG K` from `SibG` of the smaller frames of the world and the argument
case. -/
theorem sib_step (hS : Setup c A L) {w : World} (hw : w = c.widening A L ∨ w = c.accepting A L)
    {K : Frame} (hF : FrameHold.HoldF (madeXC w A c L) K) (hg : GoodF w A K)
    (IH : ∀ K' : Frame, sizeOf K' < sizeOf K → FrameHold.HoldF (madeXC w A c L) K' →
      GoodF w A K' → SibG c A L K')
    (hArg : ∀ i', skelI i' = skelI K.instance → ∀ a ∈ K.instance.arguments,
      ¬ FrameOwn.HoldT (avoidO (c.accepting A L) A (SrcC (c.accepting A L) A c L) i' K.owner) a.2 →
        i'.path = K.instance.path) :
    SibG c A L K := by
  intro i' hH hsk
  have hlen : i'.path.length = K.instance.path.length := by
    have := congrArg (fun x => x.2.length) hsk
    simpa [skelI, finPZero] using this
  have hd : i'.definition = K.instance.definition := congrArg Prod.fst hsk
  have hrows : Key.rows i'.path = Key.rows K.instance.path := by
    have := congrArg (fun x => Key.rows x.2) hsk
    simpa [skelI, finP_rows_zero] using this
  rcases not_holdF_avoidO hH with ⟨hi, -⟩ | ⟨X, M, hA, hMi, -⟩ | ⟨a, ha, hna⟩ | ⟨k, b, hk, hnb⟩
  · rw [hi]
  · exfalso
    obtain ⟨⟨f, n, args, hX, -⟩, hp⟩ := hA
    have h1 := hp.length_le
    rw [hX, appInstW_path, hMi] at h1
    simp only [List.length_append, List.length_cons, List.length_nil] at h1
    omega
  · exact hArg i' hsk a ha hna
  · obtain ⟨⟨t, j⟩, op⟩ := b
    obtain ⟨i, bs, o⟩ := K
    simp only [Frame.instance, Frame.owner, Frame.bound] at hH hsk hk hnb hlen hd hrows IH ⊢
    have hlt := sizeOf_outside_lt (i := i) (o := o) hk
    have hFo := holdF_outside hF k
    have hgo := goodF_outside hg k
    have hB : GoodB w A i bs o k t j op := by
      cases hg with
      | mk _ hb => exact hb k t j op hk
    cases hB with
    | zero hbo hgl =>
      have hno : HeldO c A L (outside i bs o k) i' o := fun h => hnb (.pending h)
      exact IH _ hlt hFo hgo i' hno hsk
    | @pos _ _ _ _ _ _ _ l0 b0 hbo hj ht0 =>
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨l, b', v, ts, hbo', hsrc, hv, htj⟩ := (hF.binds k _ hk).2 j' rfl
      have hmem : t ∈ ts := List.mem_of_getElem? htj
      refine IH _ hlt hFo hgo i' ?_ hsk
      rcases hsrc with ⟨hgκ, -, hmo⟩ | ⟨-, hwa, hsw, hW⟩
      · rcases hw with rfl | rfl
        · exact held_of_elem (TS.hyp_widening hS (chOf c A L))
            ((sib_hold_wa hS _ hgκ hFo).2 t (.list hmo hv hmem)) hgκ hmo hv hd hrows hnb
        · exact held_of_elem (TS.hyp_accepting hS (chOfA c A L))
            ((sib_hold (env_accepting hS) (pinS_srcC hS (.inr rfl) pinCross)
              (TS.hyp_accepting hS (chOfA c A L)) _ hgκ hFo).2 t (.list hmo hv hmem))
            hgκ hmo hv hd hrows hnb
      · exact held_of_elem (TS.hyp_widening hS (chOf c A L))
          ((sib_hold_wa hS _ hsw.1 (madeXC_wid_of_W hW)).2 t (.list hsw.2.2 hv hmem))
          hsw.1 hsw.2.2 hv hd hrows hnb

end OutcomeSib

end Lemma.Ir
