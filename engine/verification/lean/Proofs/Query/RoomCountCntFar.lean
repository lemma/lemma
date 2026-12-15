module
public import Proofs.Query.RoomCountCntMat
public import Proofs.QueryOutcomeStepPrefix

/-! Layer 9 of the room (route B), CNT for `query`: **which reads of a place leave its path**
(`FarRead`), the kinds that the count of the non-canonical reads of the canonical places (`NCR`,
`read_of_weights`) has to bound per occurrence.

A read of a place in a legit frame is on the path of its instance, or it is (`read_near_far`):
- `thunk`: the place of the thunk a binder `k` is bound to, or of the argument of a bound `given`
  (`Step.binder`, `Step.givenBound`): one place;
- `elem`: the place of an element of a list at a place in the instance (`first`, `last`, `find`,
  `unique`, `index`, the picks, `MayReadOwn.element`, `pick`, `keyElem`): the elements of the list
  of the unknown element are those of the list outside the binder (`LegitBind` at `0`);
- `inst`: a place in an instance that a place in the instance may be, or that an element of a list
  there forces to (the member a projection reads, the size of a unit, the members of the key that
  `unique` and `index` read);
- `supplied`, `unitReads`: what reading a value the request supplies to a `given` reads (`SupVia`,
  `UnitReads`).

So the non-canonical reads of a canonical place are of these kinds (`ncr_far`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain

variable {w : World} {A : Annotations} {L : Limits}

/-- An instance that a place of the instance of `π` may be, or that an element of a list at a place
of that instance forces to. -/
def InstOf (w : World) (π : Place) (j : Instance) : Prop :=
  (∃ Φ e, Φ.instance = π.frame.instance ∧ MayOut w ⟨Φ, e⟩ (.val (.inst j))) ∨
    ∃ Φ l t, Φ.instance = π.frame.instance ∧ ElemFrom w ⟨Φ, l⟩ t ∧ ForceOut w t (.val (.inst j))

/-- **The reads of `π` off the path of its instance**, by kind. -/
inductive FarRead (w : World) (π : Place) : Place → Prop where
  | thunk {t : Thunk} {σ : Place}
      (ht : (∃ k, π.expr = .binder k ∧ π.frame.binders[k]? = some t) ∨
        ∃ l fb, π.expr = .given l fb ∧ π.frame.instance.argument l = some t) (hσ : σ ∈ t.reads) :
      FarRead w π σ
  | elem {Φ : Frame} {l : Expr} {t : Thunk} {σ : Place} (hΦ : Φ.instance = π.frame.instance)
      (hl : ElemFrom w ⟨Φ, l⟩ t) (hσ : σ ∈ t.reads) : FarRead w π σ
  | inst {j : Instance} {σ : Place} (hj : InstOf w π j) (hσ : σ.frame.instance = j) :
      FarRead w π σ
  | supplied {M : Memo} {pre : List Place} {l : Nat} {fb : Option Expr} {rv : ReqVal} {σ : Place}
      (he : π.expr = .given l fb) (hv : StepPrefix.SupVia w.ctx M pre rv σ) : FarRead w π σ
  | unitReads {l : Nat} {fb : Option Expr} {f : Key × Nat × Nat × Int} {rs : List Place}
      {σ : Place} (he : π.expr = .given l fb) (hu : UnitReads w f rs) (hσ : σ ∈ rs) :
      FarRead w π σ

/-- A place of the keys of an instance is in that instance. -/
theorem keyPlaces_inst {P : Program} {j : Instance} {ps : List Place} {σ : Place}
    (h : keyPlaces P j = some ps) (hσ : σ ∈ ps) : σ.frame.instance = j := by
  obtain ⟨-, -, -, -, -, -, rfl⟩ := Lemma.Ir.keyPlaces_mem h hσ
  rfl

/-- What a forced thunk gives from a memo of outcomes of the world is an outcome of the world. -/
theorem forceOut_of_forces {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome}
    (h : Forces M t rt o) (hM : ∀ r ∈ rt, ∀ o', M r = some o' → MayOut w r o') : ForceOut w t o := by
  cases h with
  | ready => exact .ready
  | pending hm => exact .pending (hM _ (List.mem_singleton_self _) _ hm)

/-- The reads of `KeysW`: the places of the elements and the places of the keys of the instances
the elements force to. -/
theorem keysW_reads {ts : List Thunk} {rs : List Place} {os : List Outcome} (h : KeysW w ts rs os)
    {σ : Place} (hσ : σ ∈ rs) :
    (∃ t ∈ ts, σ ∈ t.reads) ∨
      ∃ t ∈ ts, ∃ j ps, ForceOut w t (.val (.inst j)) ∧ keyPlaces w.ctx.prog j = some ps ∧ σ ∈ ps := by
  induction ts generalizing rs os with
  | nil =>
    cases h
    simp at hσ
  | cons t0 rest ih =>
    cases h with
    | cons hf hp _ _ hr =>
      rcases List.mem_append.mp hσ with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact Or.inl ⟨_, List.mem_cons_self, h2⟩
        · exact Or.inr ⟨_, List.mem_cons_self, _, _, hf, hp, h2⟩
      · rcases ih hr h1 with ⟨t, ht, h3⟩ | ⟨t, ht, j, ps, h3, h4, h5⟩
        · exact Or.inl ⟨t, List.mem_cons_of_mem _ ht, h3⟩
        · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, j, ps, h3, h4, h5⟩
    | none _ _ hr =>
      rcases List.mem_append.mp hσ with h1 | h1
      · exact Or.inl ⟨_, List.mem_cons_self, h1⟩
      · rcases ih hr h1 with ⟨t, ht, h3⟩ | ⟨t, ht, j, ps, h3, h4, h5⟩
        · exact Or.inl ⟨t, List.mem_cons_of_mem _ ht, h3⟩
        · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, j, ps, h3, h4, h5⟩

/-- The places of the conditions of `find` are on the path of its place. -/
theorem elementPlaces_path {op : Expr} {Φ : Frame} {ts : List Thunk} {e : Expr} {σ : Place}
    (h : σ ∈ elementPlaces op Φ ts e) : σ.frame.instance = Φ.instance := by
  unfold elementPlaces at h
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp h
  rfl

/-- **A read of the concrete rule of a place, read after `pre`, is on the path of its instance or
off it by kind.** -/
theorem readVia_far {M : Memo} {pre : List Place} {π σ : Place}
    (hM : ∀ r ∈ pre, ∀ o', M r = some o' → MayOut w r o')
    (h : StepPrefix.ReadVia w.ctx M pre π σ) :
    σ.frame.instance = π.frame.instance ∨ FarRead w π σ := by
  cases h with
  | part _ _ => exact Or.inl rfl
  | size _ _ _ _ => exact Or.inl rfl
  | «name» _ _ _ => exact Or.inl rfl
  | binder he ht hσ => exact Or.inr (.thunk (Or.inl ⟨_, he, ht⟩) hσ)
  | arg he hb hσ => exact Or.inr (.thunk (Or.inr ⟨_, _, he, hb⟩) hσ)
  | member _ hp hj _ _ =>
    exact Or.inr (.inst (Or.inl ⟨_, _, rfl, hM _ hp _ hj⟩) rfl)
  | elem _ _ _ _ _ => exact Or.inl rfl
  | pick _ hp hl hv ht hσ =>
    exact Or.inr (.elem rfl (.list (hM _ hp _ hl) hv ht) hσ)
  | keyPlace _ hp hl hv ht hj hrt hk hσ =>
    exact Or.inr (.inst (Or.inr ⟨_, _, _, rfl, .list (hM _ hp _ hl) hv ht,
      forceOut_of_forces hj fun r hr => hM r (hrt r hr)⟩) (keyPlaces_inst hk hσ))
  | unitSize _ _ hp hj => exact Or.inr (.inst (Or.inl ⟨_, _, rfl, hM _ hp _ hj⟩) rfl)
  | supplied he _ _ _ _ hv => exact Or.inr (.supplied he hv)

/-- **A read of a place of a world in a legit frame is on the path of its instance, or off it by
kind (`FarRead`).** -/
theorem read_near_far {π σ : Place} (hL : HoldF (Legit w) π.frame) (h : MayReadOwn w π σ) :
    σ.frame.instance = π.frame.instance ∨ FarRead w π σ := by
  cases h with
  | step h hr hρ =>
    cases h with
    | step hs _ _ _ =>
      obtain ⟨k, hk, he⟩ := List.getElem_of_mem hρ
      have hk' : _ = some σ := List.getElem?_eq_some_iff.mpr ⟨hk, he⟩
      exact readVia_far (fun r h o' hm => hr r (List.mem_of_mem_take h) o' hm)
        (StepPrefix.step_readVia hs hk')
    | supplied _ _ _ _ _ => simp at hρ
    | member hj _ _ _ =>
      rcases List.mem_cons.mp hρ with rfl | h1
      · exact Or.inl rfl
      · rw [List.mem_singleton] at h1
        subst h1
        exact Or.inr (.inst (Or.inl ⟨_, _, rfl, hj⟩) rfl)
    | head hl hv hf =>
      rcases List.mem_cons.mp hρ with rfl | h1
      · exact Or.inl rfl
      · rw [StepPrefix.forces_reads' hf] at h1
        exact Or.inr (.elem rfl (.list hl hv List.mem_cons_self) h1)
    | tail hl hv ht hf =>
      rcases List.mem_cons.mp hρ with rfl | h1
      · exact Or.inl rfl
      · rw [StepPrefix.forces_reads' hf] at h1
        exact Or.inr (.elem rfl (.list hl hv (List.mem_of_getLast? ht)) h1)
    | found hl hv ht _ _ hf _ =>
      rcases List.mem_append.mp hρ with h1 | h1
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact Or.inl rfl
        · exact Or.inl (elementPlaces_path h2)
      · rw [StepPrefix.forces_reads' hf] at h1
        exact Or.inr (.elem rfl (.list hl hv (List.mem_of_getElem? ht)) h1)
    | keys _ hl hv hk _ =>
      rcases List.mem_cons.mp hρ with rfl | h1
      · exact Or.inl rfl
      · rcases keysW_reads hk h1 with ⟨t, ht, h2⟩ | ⟨t, ht, j, ps, h2, h3, h4⟩
        · exact Or.inr (.elem rfl (.list hl hv ht) h2)
        · exact Or.inr (.inst (Or.inr ⟨_, _, _, rfl, .list hl hv ht, h2⟩) (keyPlaces_inst h3 h4))
  | listOf _ _ => exact Or.inl rfl
  | body _ _ _ => exact Or.inl rfl
  | @element Φ k l Ψ op e Ψ' hk ht =>
    right
    obtain ⟨l', b, -, hb⟩ := hL.binds k _ hk
    rcases hb with ⟨-, hΨ, -⟩ | ⟨j', hj, -⟩
    · cases hΨ
      exact .elem (Φ := outside Φ.instance Φ.bound Φ.owner k) rfl ht List.mem_cons_self
    · cases hj
  | pick _ _ _ ht => exact Or.inr (.elem rfl ht List.mem_cons_self)
  | keyElem _ _ _ ht => exact Or.inr (.elem rfl ht List.mem_cons_self)
  | keyPlace _ _ _ ht hj hk hρ =>
    exact Or.inr (.inst (Or.inr ⟨_, _, _, rfl, ht, hj⟩) (keyPlaces_inst hk hρ))
  | supplied _ _ _ _ _ _ hu hρ => exact Or.inr (.unitReads rfl hu hρ)

variable {c : Ctx} {es : List Entry} {e : Entry} {rec : Place → ARec → Prop}

/-- **The non-canonical reads of a canonical place of the table of `query` are off the path of its
instance**, by kind, with the run's choice of representatives. -/
theorem ncr_far (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {T : List Key} (hG : GoodMet (c.widening A L) T)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) {π' π : Place}
    (hK : π' ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec)
    (hN : π ∈ NCR (c.widening A L) (firstMet (c.widening A L) T) π') :
    FarRead (c.widening A L) π' π := by
  have E : Env (c.widening A L) A L := env_widening hS
  have hch := firstMet_choice E (goodMet_roots hG)
  have hfx := fixed_of_canon E hG (ids_region hS hT he hch hrep hK.1) hK.2
  have hL : HoldF (Legit (c.widening A L)) π'.frame :=
    ReachHold.monoF (C := CW (c.widening A L) A) (C' := Legit (c.widening A L))
      (fun _ _ => trivial) (fun _ _ _ _ h => h.2.1) (ids_cw_widening hS hT he hch hrep hK.1).2
  rcases read_near_far hL hN.1 with hp | hf
  · exact absurd (canonical_samePath hfx (by simp only [Place.path, hp])) hN.2
  · exact hf

end Lemma.Link.RoomCount
