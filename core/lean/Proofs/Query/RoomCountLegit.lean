module
public import Proofs.Query.RoomCountPlaces
public import Proofs.QueryOutcomeFrameHold

/-! Layer 9 of the room (route B), G14: **the binders of the frames of the run are bound where the
world binds them** (`bindAt`). A list operator binds, at the position `0`, its list pending in the
frame outside it, and at the position `j + 1` the element `j` of a list value that its list place,
which does not change, may have. `Legit` states this as a `FrameHold.Check` (whose `bind` sees the
frame outside the binder), so no field of `FramesSited.Check` changes: the world keeps it
(`worldCheck_legit`, from the fields `list` and `pend` of `FrameHold.WorldCheck`), so the outcomes,
the elements and the reads of a good place in a legit frame are in legit frames (`hold_mayOut`,
`hold_elem`, `hold_mayRead`), and a condition of `find` (`ElemSrc.cond`) extends a legit frame to a
legit one (`legit_cond`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW.Rank

variable {w : World} {A : Annotations}

/-- The binder of the operator `op` (with list `l`) bound to `t` at the position `j` in the frame
`Φ` outside it is where the world binds it: at `0` the list pending in `Φ`, whose place `⟨Φ, l⟩`
may have a `present` source, at `j' + 1` the element `j'` of a list value of the place `⟨Φ, l⟩`,
which does not change. -/
def LegitBind (w : World) (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) : Prop :=
  ∃ l b, op.bodyOp? = some (l, b) ∧
    ((j = 0 ∧ t = .pending l Φ ∧ MayBePresent w ⟨Φ, l⟩) ∨
      ∃ j', j = j' + 1 ∧ ¬ w.Changes ⟨Φ, l⟩ ∧
        ∃ v ts, MayOut w ⟨Φ, l⟩ (.val v) ∧ v.asList? = some ts ∧ ts[j']? = some t)

/-- The check: no condition on instances, `LegitBind` on binders. -/
def Legit (w : World) : Check where
  inst _ := True
  bind := LegitBind w

/-- **The world keeps `Legit`.** -/
theorem worldCheck_legit : WorldCheck w A (Legit w) where
  root := trivial
  app := fun _ _ _ => trivial
  row := fun _ _ _ _ _ _ _ _ _ => trivial
  sup := fun _ _ _ _ _ _ _ => trivial
  list := by
    intro π v ts j t _ _ hch hm hv ht op b hb
    obtain ⟨Φ, l⟩ := π
    exact ⟨l, b, hb, Or.inr ⟨j, rfl, hch, v, ts, hm, hv, ht⟩⟩
  pend := by
    intro Φ op l b hb hm _
    exact ⟨l, b, hb, Or.inl ⟨rfl, rfl, hm⟩⟩

/-- **A condition of `find` keeps a legit frame legit**: the frame of `ElemSrc.cond`. -/
theorem legit_cond {Φ : Frame} {l c : Expr} {v : Value} {ts : List Thunk} {k : Nat} {t : Thunk}
    (hF : HoldF (Legit w) Φ) (ht : HoldT (Legit w) t) (hch : ¬ w.Changes ⟨Φ, l⟩)
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (hk : ts[k]? = some t) :
    HoldF (Legit w) (Φ.extend (.find l c) t (k + 1)) :=
  HoldF.extend hF ht ⟨l, c, rfl, Or.inr ⟨k, rfl, hch, v, ts, hl, hv, hk⟩⟩

/-- **The thunk of a condition of `find` in a legit frame at a good list place is legit**
(`hold_mayOut`), so `legit_cond` needs only the frame. -/
theorem legit_cond' (hR : RankedWorld w A) {Φ : Frame} {l c : Expr} {v : Value} {ts : List Thunk}
    {k : Nat} {t : Thunk} (hg : GoodP w A ⟨Φ, l⟩) (hF : HoldF (Legit w) Φ)
    (hch : ¬ w.Changes ⟨Φ, l⟩) (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
    (hk : ts[k]? = some t) : HoldF (Legit w) (Φ.extend (.find l c) t (k + 1)) :=
  legit_cond hF (HoldV.asList_inv (hold_mayOut worldCheck_legit hR hl hg hF) hv _
    (List.mem_of_getElem? hk)) hch hl hv hk

end Lemma.Link.RoomCount
