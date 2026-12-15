module

public import Proofs.QueryOutcomeChain
public import Proofs.QueryDemand
public import Specification.Link.Objects

/-! Part OE of goal 5, run 7: **what a chain is made of** (the cover of the world, for the count of
one chain).

A chain (`OutcomeChain.ChainF`) in the frame of a good place (`GoodP`) is a chain of good places
(`chainF_good`): the arguments of a good instance are pending at good places (`GoodA`), the binders of
a good frame at a position other than `0` hold good thunks (`GoodB.pos`), and the values of the
outcomes of a good place are good (`RankedWorld.out`).

Its instances are made by the world (`Made`): an instance with no argument (the root, a row), or the
instance that an application at a good place makes in its frame, at the path of that frame, its
positions after the application, with its arguments pending in that frame (`appInstW`, as `Step.apply`
makes it). The world keeps this check (`worldCheck_made`, so `Ren.hold_mayOut`: every outcome of a
good place in a frame that satisfies it satisfies it, by induction over `MayOut` and its rules), and
the frame of every entry of an answer of `total` satisfies it, in both worlds of the setup
(`entry_made`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

open FramesSitedProof Ren QueryDepthW QueryDepthW.Rank Demand

variable {w : World} {A : Annotations}

/-! ## The places of a chain are good -/

theorem goodP_frame {ρ : Place} (h : GoodP w A ρ) : GoodF w A ρ.frame := by
  cases h with
  | mk _ hf => exact hf

theorem goodF_inst {Φ : Frame} (h : GoodF w A Φ) : GoodI w A Φ.instance := by
  cases h with
  | mk hi _ => exact hi

theorem goodF_bind {Φ : Frame} {b : (Thunk × Nat) × Expr} (h : GoodF w A Φ) (hb : b ∈ Φ.bound)
    (hj : b.1.2 ≠ 0) : ∃ κ, GoodT w A κ b.1.1 := by
  cases h with
  | @mk i bs ow _ hbs =>
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hb
    obtain ⟨⟨t, j⟩, op⟩ := b
    have hB := hbs k t j op hk
    cases hB with
    | zero => exact absurd rfl hj
    | pos _ _ ht => exact ⟨_, ht⟩

theorem goodI_arg {d : Nat} {p : Key} {args : List (Nat × Thunk)} {a : Nat × Thunk}
    (h : GoodI w A (.mk d p args)) (ha : a ∈ args) : ∃ κ, GoodT w A κ a.2 := by
  cases h with
  | mk _ hargs =>
    have hA := hargs _ ha
    cases hA with
    | mk hgp _ => exact ⟨_, GoodT.pending hgp le_rfl⟩

mutual

theorem chainV_good {v : Value} {cs : List Place} (h : ChainV v cs) {κ : Place} :
    GoodV w A κ v → ∀ ρ ∈ cs, GoodP w A ρ :=
  match h with
  | .lo h => fun hg => by
    cases hg with
    | range ha _ => exact chainV_good h ha
  | .hi h => fun hg => by
    cases hg with
    | range _ hb => exact chainV_good h hb
  | .list ht h => fun hg => by
    cases hg with
    | list hl => exact chainT_good_of h (hl _ ht)
  | .inst h => fun hg => by
    cases hg with
    | inst hi => exact chainI_good h hi
  | .row hr h => fun hg => by
    cases hg with
    | keyed hi _ => exact chainI_good h (hi _ hr)
  | .key hr hx h => fun hg => by
    cases hg with
    | keyed _ hv => exact chainV_good h (hv _ hr _ hx)
termination_by structural h

theorem chainT_good_of {t : Thunk} {cs : List Place} (h : ChainT t cs) {κ : Place} :
    GoodT w A κ t → ∀ ρ ∈ cs, GoodP w A ρ :=
  match h with
  | .ready h => fun hg => by
    cases hg with
    | ready hv => exact chainV_good h hv
  | .pending h => fun hg => by
    cases hg with
    | pending hp _ =>
      intro ρ hρ
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact hp
      · exact chainF_good h (goodP_frame hp) ρ hρ
termination_by structural h

theorem chainI_good {i : Instance} {cs : List Place} (h : ChainI i cs) :
    GoodI w A i → ∀ ρ ∈ cs, GoodP w A ρ :=
  match h with
  | .arg ha h => fun hg =>
    let ⟨_, ht⟩ := goodI_arg hg ha
    chainT_good_of h ht
termination_by structural h

theorem chainF_good {Φ : Frame} {cs : List Place} (h : ChainF Φ cs) :
    GoodF w A Φ → ∀ ρ ∈ cs, GoodP w A ρ :=
  match h with
  | .nil => fun _ ρ hρ => by simp at hρ
  | .inst h => fun hg => chainI_good h (goodF_inst hg)
  | .bind hb hj h => fun hg =>
    let ⟨_, ht⟩ := goodF_bind hg hb hj
    chainT_good_of h ht
termination_by structural h

end

/-- **The places of a chain in the frame of a good place are good.** -/
theorem chain_good_place {π : Place} {cs : List Place} (hg : GoodP w A π) (h : ChainF π.frame cs) :
    ∀ ρ ∈ cs, GoodP w A ρ := by
  cases hg with
  | mk _ hf => exact chainF_good h hf

/-- **The places of a chain in an outcome of a good place are good.** -/
theorem chain_good_out (hR : RankedWorld w A) {π : Place} {o : Outcome} {v : Value}
    {cs : List Place} (hg : GoodP w A π) (ho : MayOut w π o) (hv : o = .val v) (h : ChainV v cs) :
    ∀ ρ ∈ cs, GoodP w A ρ :=
  chainV_good h (hR.out hg ho v hv)

/-! ## The instances of a chain are made by the world -/

/-- **The check of the instances that the world makes**: an instance with no argument, or the
instance that an application at a good place makes in its frame. -/
def Made (w : World) (A : Annotations) : Check where
  inst i := i.arguments = [] ∨
    ∃ (Φ : Frame) (f n : Nat) (args : List (Nat × Expr)), GoodP w A ⟨Φ, .apply f n args⟩ ∧
      i = appInstW Φ f n args
  bind _ _ := True

/-- **The world keeps `Made`.** -/
theorem worldCheck_made : WorldCheck w A (Made w A) where
  root := Or.inl rfl
  app hg _ _ := Or.inr ⟨_, _, _, _, hg, rfl⟩
  row _ _ _ _ _ _ _ _ _ := Or.inl rfl
  sup _ _ _ _ _ _ _ := Or.inl rfl
  list _ _ _ _ _ := trivial
  pend _ := trivial

/-- **Every outcome of a good place in a frame that satisfies `Made` satisfies it.** -/
theorem made_mayOut (hR : RankedWorld w A) {π : Place} {o : Outcome} (h : MayOut w π o)
    (hg : GoodP w A π) (hF : HoldF (Made w A) π.frame) : HoldO (Made w A) o :=
  hold_mayOut worldCheck_made hR h hg hF

/-- **Every element of a good place in a frame that satisfies `Made` satisfies it.** -/
theorem made_elem (hR : RankedWorld w A) {π : Place} {t : Thunk} (h : ElemFrom w π t)
    (hg : GoodP w A π) (hF : HoldF (Made w A) π.frame) : HoldT (Made w A) t :=
  hold_elem worldCheck_made hR h hg hF

/-- **A place that a good place in a frame that satisfies `Made` may read is in such a frame.** -/
theorem made_mayRead (hR : RankedWorld w A) {π ρ : Place} (h : MayRead' w π ρ)
    (hg : GoodP w A π) (hF : HoldF (Made w A) π.frame) : HoldF (Made w A) ρ.frame :=
  hold_mayRead worldCheck_made hR h hg hF

variable {c : Ctx} {L : Limits} {es : List Entry} {e : Entry}

/-- The frame of every entry of an answer satisfies `Made` of a world in which the places of the
answer are good. -/
theorem entry_made_of {w : World} (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (hgood : ∀ e ∈ es, GoodP w A e.place) (he : e ∈ es) : HoldF (Made w A) e.place.frame := by
  have hA := hT.1
  refine hold_all' (C := Made w A) hA (TotalLaw.placedIn hT) (HoldI.mk (Or.inl rfl) (by simp))
    (fun i x hi hM hF => ?_) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    _ _ (List.mem_iff_getElem?.mp he).choose_spec
  have hmem := List.mem_of_getElem? hi
  obtain ⟨⟨Φ, ex⟩, o, rds⟩ := x
  have hg := hgood _ hmem
  have hs := hA.2 i _ hi
  refine step_hold (C := Made w A) (Or.inl rfl) ?_ ?_ (fun _ _ _ _ _ _ _ => trivial) hM hF hs
  · intro f n args hx
    simp only at hx
    subst hx
    exact Or.inr ⟨Φ, f, n, args, hg, rfl⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact Or.inl rfl

/-- **The frame of every entry of an answer of `total` satisfies `Made` of the widening world.** -/
theorem entry_made_widening (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : HoldF (Made (c.widening A L) A) e.place.frame :=
  entry_made_of hT (answer_good_widening hS (chOf c A L) hT) he

/-- **The frame of every entry of an answer of `total` satisfies `Made` of the accepting world.** -/
theorem entry_made_accepting (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : HoldF (Made (c.accepting A L) A) e.place.frame :=
  entry_made_of hT (answer_good_accepting hS (chOfA c A L) hT) he

end OutcomeChain

end Lemma.Ir
