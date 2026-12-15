module
public import Proofs.Query.RoomCountCntCanon
public import Proofs.Query.RoomCountCntFamStep

/-! Layer 9 of the room (route B), CNT for `query`, job 2 of lc-run-6: **what the places of `KMat`
are**, and why the records of the run must say more about their families than `ARec.Rep` does.

- `kMat_cases`: a place of `KMat` of `query` is a non-canonical place that an element rule of a
  canonical place of the table recalls outside the instance of that place (`ElemFar`: a member at an
  instance of the operand of a projection, or a pending element of a list a pick takes, its head, its
  last element, or an element `find` may find), or a read or a family of the record of an ensured
  place. The element rules that stay in the instance (`pickList`, `bodyList`, `keyList`, `operand`,
  `binderList`, `cond`, `fallback`) give canonical places (`elemSrc_near`), which `KMat` excludes.
- `rep_add_family`: `ARec.Rep` bounds the families of a record only by what the place reaches by
  reads and may be `present`: a place that the record's place reaches, that may be `present` and whose
  ready elements are elements of the record's place can be added to the families of an exact record,
  and the record stays exact. So the families, and with them `KMat`, are not bounded by `hrep` alone;
  the count `Cm * matSum` needs what the Rust adds to the families (`compute`: the place itself when
  `Top`, and the families of the records of the places its element rules recall, `Elems::add`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Places on the path of a canonical place -/

/-- A place on the path of a place whose roots are fixed is canonical. -/
theorem canonical_samePath {ch : Key → Key} {π π' : Place} (hfx : FixedFrom w ch 0 (Place.path π'))
    (hp : Place.path π = Place.path π') : Canon w ch 0 π π :=
  canon_of_fixedFrom (by rw [hp]; exact hfx)

/-- **An element rule of a place in a legit frame either stays on its path or leaves its
instance (`ElemFar`).** The list of the unknown element is in the frame outside the binder
(`LegitBind` at the position `0`). -/
theorem elemSrc_near {π' π : Place} (hL : HoldF (Legit w) π'.frame) (h : ElemSrc w π' π) :
    Place.path π = Place.path π' ∨ ElemFar w π' π := by
  cases h with
  | pickList _ => exact Or.inl rfl
  | bodyList _ => exact Or.inl rfl
  | keyList _ => exact Or.inl rfl
  | operand => exact Or.inl rfl
  | member hj hD hm => exact Or.inr (.member hj hD hm)
  | @binderList Φ k l Ψ op hk =>
    left
    obtain ⟨l', b, -, hb⟩ := hL.binds k _ hk
    rcases hb with ⟨-, ht, -⟩ | ⟨j', hj, -⟩
    · cases ht
      cases Φ
      rfl
    · cases hj
  | picked hx hl => exact Or.inr (.picked hx hl)
  | head hl hv => exact Or.inr (.head hl hv)
  | tail hl hv hlt => exact Or.inr (.tail hl hv hlt)
  | cond _ _ _ _ =>
    left
    rfl
  | found hl hv hk => exact Or.inr (.found hl hv hk)
  | fallback => exact Or.inl rfl

variable {c : Ctx} {es : List Entry} {e : Entry} {rec : Place → ARec → Prop}

/-- **Every place of `KMat` of `query` is a non-canonical place that an element rule of a canonical
place of the table recalls outside its instance, or a read or a family of the record of an ensured
place**, with the run's choice of representatives. -/
theorem kMat_cases (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {T : List Key} (hG : GoodMet (c.widening A L) T)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) {π : Place}
    (h : π ∈ KMat .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec) :
    ¬ Canon (c.widening A L) (firstMet (c.widening A L) T) 0 π π ∧
      ((∃ π', π' ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec ∧
        ElemFar (c.widening A L) π' π) ∨
      ∃ τ a, Ens .query (c.widening A L) (firstMet (c.widening A L) T) e.place τ ∧ rec τ a ∧
        π ∈ a.reads ++ a.families) := by
  have E : Env (c.widening A L) A L := env_widening hS
  have hch := firstMet_choice E (goodMet_roots hG)
  obtain ⟨-, hnc, -, hm⟩ := h
  refine ⟨hnc, ?_⟩
  rcases hm with ⟨ρ, π', hρ, hc, hs⟩ | him
  · have hπ' : Ids .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec π' :=
      ids_of_canon hρ hc
    have hfx := fixed_of_canon E hG (ids_region hS hT he hch hrep (ids_of_ens hρ)) hc
    have hL : HoldF (Legit (c.widening A L)) π'.frame :=
      ReachHold.monoF (C := CW (c.widening A L) A) (C' := Legit (c.widening A L))
        (fun _ _ => trivial) (fun _ _ _ _ h => h.2.1) (ids_cw_widening hS hT he hch hrep hπ').2
    rcases elemSrc_near hL hs with hp | hf
    · exact absurd (canonical_samePath hfx hp) hnc
    · exact Or.inl ⟨π', ⟨hπ', canon_of_fixedFrom hfx⟩, hf⟩
  · exact Or.inr him

/-! ## The families of an exact record -/

/-- **A record stays exact for its place when a family is added** that the place reaches by reads,
that may be `present`, and whose ready elements are elements of the place. -/
theorem rep_add_family {π σ : Place} {a : ARec} (ha : ARec.Rep w π a) (hp : MayBePresent w σ)
    (hr : Relation.ReflTransGen (MayReadOwn w) π σ) (hready : ∀ t, ReadyOf w σ t → ElemFrom w π t) :
    ARec.Rep w π { a with families := a.families ++ [σ] } where
  top := ha.top
  single := ha.single
  plain := ha.plain
  lists := ha.lists
  listsLike := ha.listsLike
  topLists := ha.topLists
  insts := ha.insts
  other := ha.other
  otherKind := ha.otherKind
  elems t := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases (ha.elems t).mp h with h1 | ⟨σ', h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨σ', List.mem_append_left _ h1, h2⟩
    · rcases h with h1 | ⟨σ', h1, h2⟩
      · exact (ha.elems t).mpr (Or.inl h1)
      · rcases List.mem_append.mp h1 with h3 | h3
        · exact (ha.elems t).mpr (Or.inr ⟨σ', h3, h2⟩)
        · rw [List.mem_singleton] at h3
          subst h3
          exact hready t h2
  families σ' h := by
    rcases List.mem_append.mp h with h1 | h1
    · exact ha.families σ' h1
    · rw [List.mem_singleton] at h1
      subst h1
      exact hp
  reads := ha.reads
  global := ha.global
  readsOwn := ha.readsOwn
  readyCovered := ha.readyCovered
  familiesRead σ' h := by
    rcases List.mem_append.mp h with h1 | h1
    · exact ha.familiesRead σ' h1
    · rw [List.mem_singleton] at h1
      subst h1
      exact hr

/-- With no list outcome, a place has no ready element: such a family adds no element. -/
theorem readyOf_none {σ : Place} (h : ∀ v, MayOut w σ (.val v) → v.asList? = none) (t : Thunk) :
    ¬ ReadyOf w σ t := by
  rintro ⟨v, ts, -, hv, hl, -, -⟩
  rw [h v hv] at hl
  cases hl

end Lemma.Link.RoomCount
