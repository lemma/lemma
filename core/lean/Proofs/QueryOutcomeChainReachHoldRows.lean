module

public import Proofs.QueryOutcomeChainReachHoldCex

/-! Part OE of goal 5, run 17: **`provCheck` widened by the rows of a request is still not kept by the
reached places of the accepting world** (Lean-checked counterexample).

The Rust steps the entry places as given in the accepting world (`must` in `mod.rs` calls
`machine::must`, whose `canonical_of` runs `World::ensure` on the place of the memo of `total`;
`World::canonicalize` swaps only roots, a label followed by the position `0`, on the path of the
instance of the frame, and leaves the binders of the frame as they are; a request has no key with the
position `0`, so the entry place is its own canonical place and `advance` computes its step). So
`Reached` stays, and the coordinator's branch for this case widens `provCheck` to admit the rows of a
request at a binder (`provCheckRows`). The world keeps it (`worldCheck_provRows`), and a row of a
request (an instance with no argument) has no chain at all (`chainT_row_none`), so `NoFork` would
not need more of it.

It is not enough: an entry of `total` binds also elements that the request's rows make, not only the
rows. A `filter` over `map(rs, r => e)` binds at the position `j + 1` the thunk
`.pending e (Ψ.extend (.map rs e) row (n + 1))` of the `map`, a pending thunk (no row) whose frame
binds a row of the request. In the accepting world no element of a list holds such a thunk
(`ReachHoldCex.worldCheck_noReqRow`, `FrameHold.hold_elem`), so the binder fails `provCheckRows`
(`not_provRows_pending`), and `ReachedHold` with `provCheckRows` fails at such an entry
(`reachedHoldRows_accepting_false`, `reachedHoldRows_accepting_false_filter`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

namespace ReachHoldRows

open FrameHold OutcomeReach QueryDepthW.Rank ReachHoldCex

variable {w : World} {A : Annotations}

/-- A row of a request: an instance with no argument at a path that ends in a label and a position
other than `0`. -/
def ReqRow (t : Thunk) : Prop :=
  ∃ dd q l n, t = .ready (.inst (.mk dd (q ++ [.label l, .position (n + 1)]) []))

/-- **`provCheck` widened by the rows of a request** (the coordinator's branch for a Rust that steps
the entry places as given): a binder at a position other than `0` is an element of an outcome of
the list place of its operator in the frame outside it, a good place, or a row of a request. -/
def provCheckRows (w : World) (A : Annotations) : Check :=
  ⟨fun _ => True, fun Φ op t j => j ≠ 0 →
    ∃ l b, op.bodyOp? = some (l, b) ∧ GoodP w A ⟨Φ, l⟩ ∧ (ElemFrom w ⟨Φ, l⟩ t ∨ ReqRow t)⟩

/-- The world keeps `provCheckRows`. -/
theorem worldCheck_provRows : WorldCheck w A (provCheckRows w A) where
  root := trivial
  app := fun _ _ _ => trivial
  row := fun _ _ _ _ _ _ _ _ _ => trivial
  sup := fun _ _ _ _ _ _ _ => trivial
  list := fun hg _ _ hm hv ht _ b hb _ =>
    ⟨_, b, hb, hg, .inl (ElemFrom.list hm hv (List.mem_of_getElem? ht))⟩
  pend := fun _ _ _ hj => absurd rfl hj

/-- **A row of a request has no chain**: an instance with no argument holds no place. -/
theorem chainT_row_none {t : Thunk} (ht : ReqRow t) {cs : List Place} : ¬ ChainT t cs := by
  obtain ⟨dd, q, l, n, rfl⟩ := ht
  intro h
  cases h with
  | ready h =>
    cases h with
    | inst h =>
      cases h with
      | arg ha _ => exact absurd ha List.not_mem_nil

/-- **A binder at a position other than `0` that is a pending thunk whose frame binds a row of a
request fails `provCheckRows`** in a world whose request supplies nothing, in a frame that satisfies
`noReqRow`. -/
theorem not_provRows_pending (hreq : ∀ k, w.ctx.req k = none) (hR : RankedWorld w A) {Φ : Frame}
    (hΦ : HoldF noReqRow Φ) {op op' e : Expr} {Ψ : Frame} {dd : Nat} {q : Key} {l n m k : Nat} :
    ¬ HoldF (provCheckRows w A)
      (Φ.extend op (.pending e
        (Ψ.extend op' (.ready (.inst (.mk dd (q ++ [.label l, .position (n + 1)]) []))) m))
        (k + 1)) := by
  intro h
  obtain ⟨i, bs, o⟩ := Φ
  have hb := h.binds 0 _ rfl (by simp)
  obtain ⟨l', b, -, hg, he | hr⟩ := hb
  · have hT := hold_elem (worldCheck_noReqRow hreq) hR he hg
      (by simpa [outside, Frame.extend, Frame.instance, Frame.bound, Frame.owner] using hΦ)
    have hF := pending_frame hT
    obtain ⟨iΨ, bΨ, oΨ⟩ := Ψ
    have hT' := hF.bound ((.ready (.inst (.mk dd (q ++ [.label l, .position (n + 1)]) [])), m), op')
      (by simp [Frame.extend, Frame.bound])
    cases hT' with
    | ready hv =>
      cases hv with
      | inst hI =>
        cases hI with
        | mk hc _ => exact hc ⟨q, l, n, rfl⟩
  · obtain ⟨_, _, _, _, hr⟩ := hr
    cases hr

/-- `ReachedHold` with `provCheckRows`. -/
def ReachedHoldRows (w : World) (A : Annotations) : Prop :=
  ∀ π, OutcomeReach.Reached w A π → HoldF (provCheckRows w A) π.frame

/-- **`ReachedHoldRows` is false in the accepting world of a setup** whose answer of `total` has an
entry at a frame that binds, at a position other than `0`, a pending thunk whose frame binds a row
of the request, outside a frame that satisfies `noReqRow`. -/
theorem reachedHoldRows_accepting_false {c : Ctx} {L : Limits} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) {Φ : Frame}
    (hΦ : HoldF noReqRow Φ) {op op' x : Expr} {Ψ : Frame} {dd : Nat} {q : Key} {l n m k : Nat}
    (hf : e.place.frame =
      Φ.extend op (.pending x
        (Ψ.extend op' (.ready (.inst (.mk dd (q ++ [.label l, .position (n + 1)]) []))) m))
        (k + 1)) :
    ¬ ReachedHoldRows (c.accepting A L) A := by
  intro hRH
  have h := hRH _ (reached_entry hS (Or.inr rfl) hT he)
  rw [hf] at h
  exact not_provRows_pending (fun _ => rfl) (ranked_accepting hS (chOfA c A L)) hΦ h

/-- **`ReachedHoldRows` is false in the accepting world of a setup** whose answer of `total` has an
entry at a `filter` of a member of the root instance whose list has, before it, a list value that
holds a pending thunk whose frame binds a row of the request (the element of `map(rs, r => x)` at a
row of the request). -/
theorem reachedHoldRows_accepting_false_filter {c : Ctx} {L : Limits} {es : List Entry} {i : Nat}
    {e : Entry} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (hi : es[i]? = some e) {d l0 : Nat} {lx cond : Expr}
    (hp : e.place = ⟨(Instance.mk d [] []).frame l0, .filter lx cond⟩) {ts : List Thunk}
    (hl : Memo.ofEntries (es.take i) ⟨(Instance.mk d [] []).frame l0, lx⟩ = some (.val (.list ts)))
    {op' x : Expr} {Ψ : Frame} {dd : Nat} {q : Key} {l n m j : Nat}
    (ht : ts[j]? = some (.pending x
      (Ψ.extend op' (.ready (.inst (.mk dd (q ++ [.label l, .position (n + 1)]) []))) m))) :
    ¬ ReachedHoldRows (c.accepting A L) A := by
  obtain ⟨e', he', hp'⟩ := filter_elem_entry hT.1 hi hp hl ht
  exact reachedHoldRows_accepting_false hS hT he' (root_frame_noReqRow d l0) (by rw [hp'])

end ReachHoldRows

end OutcomeChain

end Lemma.Ir
