module
public import Proofs.Query.RoomCountLegitEns
public import Proofs.QueryOwner

/-! Layer 9 of the room (route B), G14, gap 2 of lc-run-8: **the frames of the places `must`
ensures**, in the accepting world. The entry of `must` is an entry of the answer of `total`; its
frame binds, at the positions `j + 1`, elements of concrete list values whose list places may change
in the accepting world (no request), so it is not legit there (`Legit`). The invariant is
`LegitM w w'`: every binder is legit in the world `w` of the run, or is a binder of the answer
(`EntryBind`): at a position `j + 1`, legit in the widening world `w'` of the request (the element
`j` of a list value of the answer, `answer_legitBind_widening`), in a frame whose instance path has
no position `0` (`entry_path`).

- The entry (`entry_legitM_accepting`): `entry_hold_answer` with `EntryBind`.
- The run keeps it (`keeps_legitM`): the world makes only legit binders (`worldCheck_legitM`), a
  condition of `find` a legit one; the swap of a root `R` for `R'` renames only frames below `R` or
  `R'`, whose instance path holds the position `0` that ends a root, so a binder of the answer is
  never renamed (`legitM_swap`), and a legit one stays legit (`legitBind_swap`).
- So every place of the table of `must` is good and in a frame that satisfies `LegitM`
  (`ids_legitM_accepting`), by the closure of `RoomCountLegitEns` (`ids_hold`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.FrameHold Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.QueryDepthW
  Lemma.Ir.QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key}

/-- A binder of the answer: at a position `j + 1`, legit in the world `w'` (of the request), in a
frame whose instance path has no position `0`. -/
def EntryBind (w' : World) (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) : Prop :=
  j ≠ 0 ∧ Segment.position 0 ∉ Φ.instance.path ∧ LegitBind w' Φ op t j

/-- The check of `must`: every binder is legit in the world `w` of the run or a binder of the answer
(`EntryBind` in the world `w'` of the request). -/
def LegitM (w w' : World) : Check where
  inst _ := True
  bind Φ op t j := LegitBind w Φ op t j ∨ EntryBind w' Φ op t j

/-- **The world keeps `LegitM`**: it makes only legit binders. -/
theorem worldCheck_legitM {w' : World} : WorldCheck w A (LegitM w w') where
  root := trivial
  app := fun _ _ _ => trivial
  row := fun _ _ _ _ _ _ _ _ _ => trivial
  sup := fun _ _ _ _ _ _ _ => trivial
  list := by
    intro π v ts j t _ _ hch hm hv ht op b hb
    obtain ⟨Φ, l⟩ := π
    exact Or.inl ⟨l, b, hb, Or.inr ⟨j, rfl, hch, v, ts, hm, hv, ht⟩⟩
  pend := by
    intro Φ op l b hb hm _
    exact Or.inl ⟨l, b, hb, Or.inl ⟨rfl, rfl, hm⟩⟩

/-- A root holds the position `0` (its last part). -/
theorem isRoot_zero {R : Key} {dd : Nat} (h : IsRoot w R dd) : Segment.position 0 ∈ R := by
  obtain ⟨Φ, l, D, m, rfl, -⟩ := h
  simp

/-- A key below one of the roots `R`, `R'` of one class holds the position `0`. -/
theorem below_zero {R R' : Key} {dd : Nat} (hO : OneClass w R R' dd) {k : Key}
    (h : Below R R' k) : Segment.position 0 ∈ k := by
  rcases h with h | h
  · exact h.subset (isRoot_zero hO.root1)
  · exact h.subset (isRoot_zero hO.root2)

/-- **The swap of a root for a root of its class keeps `LegitM`** in a frame that holds only keys
below the root: a binder of the answer is in a frame with no position `0`, so it is not below the
root. -/
theorem legitM_swap (E : Env w A L) {w' : World} {R R' : Key} {dd : Nat} (hO : OneClass w R R' dd)
    {Φ : Frame} (hF : HoldF (LegitM w w') Φ) (ho : oF (Below R R) Φ) :
    HoldF (LegitM w w') (rF (swapK R R') Φ) := by
  refine Lemma.Ir.FrameHold.hold_rF (K := Below R R') (fun _ _ _ => trivial)
    (fun Ψ _ _ _ hc hΨ _ => ?_) hF (oF_mono (fun _ hk => hk.elim Or.inl Or.inl) ho)
  rcases hc with hc | ⟨-, hz, -⟩
  · exact Or.inl (legitBind_swap E hO hc hΨ)
  · exact (hz (below_zero hO (oI_path _ (oF_instance _ hΨ)))).elim

/-- **The run keeps `LegitM`.** -/
theorem keeps_legitM (E : Env w A L) {w' : World} : Keeps w A (LegitM w w') where
  world := worldCheck_legitM
  swap hO _ hF ho := legitM_swap E hO hF ho
  cond {_ l c v ts k _} hg hF hch hl hv hk :=
    HoldF.extend hF (hold_elem worldCheck_legitM E.ranked
      (ElemFrom.list hl hv (List.mem_of_getElem? hk)) hg hF)
      (Or.inl ⟨l, c, rfl, Or.inr ⟨k, rfl, hch, v, ts, hl, hv, hk⟩⟩)

/-- **The frame of every entry of the answer of `total` satisfies `LegitM`** of the accepting world
and the widening world: its binders are binders of the answer. -/
theorem entry_legitM_accepting {c : Ctx} {es : List Entry} {e : Entry} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    HoldF (LegitM (c.accepting A L) (c.widening A L)) e.place.frame :=
  entry_hold_answer hT he (fun _ => trivial)
    (fun Φ _ _ _ _ _ _ _ a hb ham hap hao hv ht => by
      have hz : Segment.position 0 ∉ Φ.instance.path := by
        have := entry_path hS hT.1 hT.placedIn ham
        rw [hap] at this
        exact this
      exact Or.inr ⟨by omega, hz, answer_legitBind_widening hS hT hb ham hap hao hv ht⟩)

/-- **Every place of the table of `must` is good and in a frame that satisfies `LegitM`**, from an
entry of the answer of `total`, when the reads and families of the records of the run (`rec`) of a
good place in such a frame are. -/
theorem ids_legitM_accepting {c : Ctx} {es : List Entry} {e : Entry} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (E : Env (c.accepting A L) A L) (hch : ClassChoice (c.accepting A L) ch)
    {rec : Place → ARec → Prop}
    (hrec : ∀ σ a, GoodP (c.accepting A L) A σ →
      HoldF (LegitM (c.accepting A L) (c.widening A L)) σ.frame → rec σ a →
      ∀ π ∈ a.reads ++ a.families, GoodP (c.accepting A L) A π ∧
        HoldF (LegitM (c.accepting A L) (c.widening A L)) π.frame)
    {π : Place} (h : Ids .must (c.accepting A L) ch e.place rec π) :
    GoodP (c.accepting A L) A π ∧ HoldF (LegitM (c.accepting A L) (c.widening A L)) π.frame :=
  ids_hold E (keeps_legitM E) hch hrec (answer_good_accepting hS _ hT e he)
    (entry_legitM_accepting hS hT he) h

end Lemma.Link.RoomCount
