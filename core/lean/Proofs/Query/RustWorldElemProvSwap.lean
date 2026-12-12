module
public import Proofs.Query.RustWorldElemProvHold
public import Proofs.QueryOutcomeChainReachHoldSwap
public import Proofs.QueryOutcomeChainReachHold
public import Proofs.QueryDemandWalk
public import Proofs.QueryRenameInv

/-! Part EV of goal 5, run 1: **the check of `ElemProv`, along the loop, the walks and the entries**.

The check `CS`: no condition on an instance; a binder at the position `0` whose thunk is pending
`⟨Ψ, l⟩` with the operator `op` has `SP ⟨Ψ, op⟩` (canonicalizing `⟨Ψ, op⟩` ends at a computed place).

- `next_holdC`, `loop_holdC`: a swap of a root of the loop keeps `CS` (`FrameHold.hold_rF`: the
  thunk of a binder of a frame below the root is below the root, and `done_next_back` takes the end
  of its renamed place back to it).
- `aInst_holdC`, `unit_holdC`, `walk_holdC`: the instances that a walk reaches hold no binder at
  the position `0` (an application has the arguments of its rule in the frame of the rule, a row
  none: `aInst_closed`; an element of rows is ready: `walk_elem_ready`).
- `entry_holdC`: an entry frame holds binders at positions `j + 1` only (`placedIn_holdF`). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryWorld

namespace ElemProvP

open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.FrameHold

variable {w : World} {A : Annotations} {L : Limits}

/-- **The check of `ElemProv`**: a binder at the position `0` with a pending thunk `⟨Ψ, l⟩` and the
operator `op` has `SP ⟨Ψ, op⟩`. -/
def CS (w : World) (T : List Key) (Ask : Place → Prop) : Check where
  inst _ := True
  bind _ op t j := j = 0 → ∀ l Ψ, t = .pending l Ψ → SP w T Ask ⟨Ψ, op⟩

variable {T : List Key} {Ask : Place → Prop}

theorem cs_succ (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) : (CS w T Ask).bind Φ op t (j + 1) :=
  fun h => absurd h (Nat.succ_ne_zero j)

theorem cs_inst (i : Instance) : (CS w T Ask).inst i := trivial

/-- **The binder of an element at a frame of `CS`.** -/
theorem cs_elem {Φ : Frame} (hF : FrameHold.HoldF (CS w T Ask) Φ) {k : Nat} {l : Expr} {Ψ : Frame}
    {op : Expr} (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) : SP w T Ask ⟨Ψ, op⟩ :=
  hF.binds k _ hk rfl l Ψ rfl

/-! ## The swaps of the loop -/

/-- **A step of the loop keeps `CS`.** -/
theorem next_holdC (E : Demand.Env w A L) (hG : GoodMet w T) {s n : Nat} {π : Place}
    (hfx : FixedIn w T s (Place.path π)) (hf : FirstRoot (Place.path π) s n)
    (hs : Sited w ((Place.path π).take n)) (hin : InT w T ((Place.path π).take n))
    (hb : firstMet w T ((Place.path π).take n) ≠ (Place.path π).take n →
      oP (Below ((Place.path π).take n) ((Place.path π).take n)) π)
    (hF : FrameHold.HoldF (CS w T Ask) π.frame) :
    FrameHold.HoldF (CS w T Ask) (next (firstMet w T) ((Place.path π).take n) π).frame := by
  set R := (Place.path π).take n with hR
  unfold next
  split
  · exact hF
  · rename_i hne
    refine hold_rF (K := Below R R) (fun _ _ _ => trivial) (fun Ψ op t j hc _ ht => ?_) hF (hb hne)
    intro hj l Ψ' ht'
    cases t with
    | ready v => simp at ht'
    | pending e Ψ0 =>
      simp only [rT_pending, Thunk.pending.injEq] at ht'
      obtain ⟨rfl, rfl⟩ := ht'
      intro c hd
      have hoΨ : oF (Below R R) Ψ0 := (oT_pending _ _ _).1 ht
      have hoI := ((oF_iff _ Ψ0).1 hoΨ).1
      have hz : R <+: Place.path (⟨Ψ0, op⟩ : Place) := by
        show R <+: Ψ0.instance.path
        revert hoI
        generalize Ψ0.instance = I
        intro hoI
        obtain ⟨d, q, args⟩ := I
        rcases ((oI_mk _ _ _ _).1 hoI).1 with h | h <;> exact h
      refine hc hj e Ψ0 rfl c (done_next_back E hG hfx hf hs hin hz (fun _ => hoΨ) ?_)
      unfold next
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact hd

/-- **The loop keeps `CS`** from a place of a region with its roots up to `s` fixed. -/
theorem loop_holdC (E : Demand.Env w A L) (hG : GoodMet w T) (hch : ClassChoice w (firstMet w T))
    {s s' : Nat} {π π' : Place} (h : Loop w T s π s' π') :
    FramesSitedProof.HoldF (Region w) π.frame → FixedIn w T s (Place.path π) →
      FrameHold.HoldF (CS w T Ask) π.frame → FrameHold.HoldF (CS w T Ask) π'.frame := by
  induction h with
  | refl => exact fun _ _ h => h
  | @step s n s' π π' hf hs hin hb hl ih =>
    intro hR hfx hF
    have h1 := loop_inv E hG hch (Loop.step hf hs hin hb .refl) hR hfx
    exact ih h1.1 h1.2.1 (next_holdC E hG hfx hf hs hin hb hF)

/-- **The canonical place of a place of a region of `CS` is of `CS`.** -/
theorem done_holdC (E : Demand.Env w A L) (hG : GoodMet w T) (hch : ClassChoice w (firstMet w T))
    {ρ c : Place} (hd : Done w T ρ c) (hR : FramesSitedProof.HoldF (Region w) ρ.frame)
    (hF : FrameHold.HoldF (CS w T Ask) ρ.frame) : FrameHold.HoldF (CS w T Ask) c.frame :=
  loop_holdC E hG hch hd.choose_spec.1 hR (fixedIn_zero T _) hF

/-! ## The walks -/

/-- **The instances on the way to a key are of `CS`, and so are the places read to find them.** -/
theorem aInst_holdC (E : Demand.Env w A L) {p : Key} {i : Instance} {rs : List Place}
    (h : AInstanceAt w p i rs) :
    FrameHold.HoldI (CS w T Ask) i ∧ ∀ r ∈ rs, FrameHold.HoldF (CS w T Ask) r.frame :=
  match h with
  | .root => ⟨HoldI.mk trivial (by simp), by simp⟩
  | @AInstanceAt.app _ p i j n l e rs hi he hm hp => by
    have ih := aInst_holdC E hi
    obtain ⟨f, args, rfl⟩ := evidence_apply he
    have hj := mayOut_apply hm
    subst hj
    refine ⟨HoldI.mk trivial (fun a ha => ?_), fun r hr => ?_⟩
    · obtain ⟨a0, -, rfl⟩ := List.mem_map.mp ha
      exact HoldT.pending (ih.1.frameOf l)
    · rcases List.mem_append.mp hr with hr | hr
      · exact ih.2 r hr
      · simp only [List.mem_singleton] at hr
        subst hr
        exact ih.1.frameOf l
  | @AInstanceAt.row _ p i r l k D m t rs hi hD hmm hr ht hf hp => by
    have ih := aInst_holdC E hi
    have hargs := (aInst_closed E.hyp (AInstanceAt.row hi hD hmm hr ht hf hp)).2.2 p l k rfl
    refine ⟨?_, fun q hq => ?_⟩
    · obtain ⟨d, q, args⟩ := r
      simp only [Instance.arguments] at hargs
      subst hargs
      exact HoldI.mk trivial (by simp)
    · rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_append.mp hq with hq | hq
        · exact ih.2 q hq
        · simp only [List.mem_singleton] at hq
          subst hq
          exact ih.1.frame l
      · cases t with
        | ready v => simp [Thunk.reads] at hq
        | pending e Ψ => exact (walk_elem_ready E hi hD hmm hr ht).elim
termination_by structural h

/-- **The places that reading a unit reads are of `CS`.** -/
theorem unit_holdC (E : Demand.Env w A L) {f : Key × Nat × Nat × Int} {rs : List Place}
    (h : UnitReads w f rs) : ∀ r ∈ rs, FrameHold.HoldF (CS w T Ask) r.frame := by
  cases h with
  | size _ hi =>
    have ih := aInst_holdC (T := T) (Ask := Ask) E hi
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih.2 r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ih.1.sizeFrame
  | list _ _ hi _ _ _ =>
    have ih := aInst_holdC (T := T) (Ask := Ask) E hi
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih.2 r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ih.1.frame _

/-- **What a walk demands is of `CS`.** -/
theorem walk_holdC (E : Demand.Env w A L) {K : Key → Prop} {σ : Place} (h : WalkDem w K σ) :
    FrameHold.HoldF (CS w T Ask) σ.frame := by
  cases h with
  | app hi _ _ => exact (aInst_holdC E hi).1.frameOf _
  | list hi _ _ _ _ => exact (aInst_holdC E hi).1.frame _
  | elem hi _ hD hm hr ht => exact (walk_elem_ready E hi hD hm hr ht).elim

/-! ## The entries -/

/-- **The frame of an entry of the answer of `total` is of `CS`.** -/
theorem entry_holdC {c : Lemma.Ir.Ctx} {es : List Lemma.Ir.Entry} {e : Lemma.Ir.Entry}
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    FrameHold.HoldF (CS w T Ask) e.place.frame := by
  have hA := hT.1
  have hall := hT.placedIn
  refine (OutcomeChain.ReachHold.placedIn_holdF (C := CS w T Ask) (HoldI.mk trivial (by simp))
    (fun i x hi hM hF => ?_) (fun Φ op l b v ts t j _ _ _ _ _ _ => cs_succ Φ op t j)).all hA hall e he
  exact step_hold trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ j t _ => cs_succ _ _ t j) hM hF (hA.2 i _ hi)

end ElemProvP

end Lemma.Link.QueryWorld
