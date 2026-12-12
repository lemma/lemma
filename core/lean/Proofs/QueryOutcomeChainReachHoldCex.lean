module

public import Proofs.QueryOutcomeChainHold
public import Proofs.QuerySimStepStrict3
public import Proofs.Determinism

/-! Part OE of goal 5, run 15a: **`ReachedHold` is false in the accepting world** when the request of
the setup gives rows of a list that a list operator reads element by element.

`Reached w A` starts, in the accepting world `c.accepting A L` too, at the places of the answer of
`total` for the request `c` of the setup, which gives its rows: a list of `n` rows of the key `p` is
the rows `p ++ [.position (j + 1)]` (`ReadsSup.rowsInst`, `ReadsSup.rowsRow`), and a list operator
binds them at the positions `j + 1` (`elementPlaces`, `Step.map`). The accepting world supplies
nothing (`Ctx.acceptingCh`: `req := fun _ => none`), so no outcome or element of the accepting world
holds an instance whose path ends in a label and a position other than `0` (`worldCheck_noReqRow`, by
`FrameHold.hold_elem`): its rows are at the position `0` (`Supplied.rows`). `provCheck` asks the
binder at the position `j + 1` to be an element of the list place in the accepting world
(`ElemFrom`), which it is not (`not_prov_row`). So an entry of the answer at such a frame is a reached
place of the accepting world whose frame fails `provCheck` (`reachedHold_accepting_false`). Such an
entry is there whenever an entry of the answer is a `filter` over a list with a value that holds such
a row (`filter_elem_entry`: its element places are entries). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

namespace ReachHoldCex

open FrameHold OutcomeReach QueryDepthW.Rank

variable {w : World} {A : Annotations}

/-- **The check of the rows of no request**: no instance at a path that ends in a label and a
position other than `0`. -/
def noReqRow : Check :=
  ⟨fun i => ¬ ∃ q l j, i.path = q ++ [.label l, .position (j + 1)], fun _ _ _ _ => True⟩

theorem two_last {X q : Key} {a b c d : Segment} (h : X ++ [a, b] = q ++ [c, d]) :
    a = c ∧ b = d := by
  have := (List.append_inj' h rfl).2
  simpa using this

/-- The path of an instance that an application makes ends in no label and position. -/
theorem app_path_not_row (p : Key) (n : Nat) (ps : List Nat) :
    ¬ ∃ q l j, p ++ [.application n] ++ ps.map Segment.position =
      q ++ [.label l, .position (j + 1)] := by
  rintro ⟨q, l, j, h⟩
  rcases List.eq_nil_or_concat ps with rfl | ⟨L, y, rfl⟩
  · rcases List.eq_nil_or_concat p with rfl | ⟨P, x, rfl⟩
    · have := congrArg List.length h
      simp at this
    · have h' : P ++ [x, .application n] = q ++ [.label l, .position (j + 1)] := by
        simpa using h
      exact absurd (two_last h').2 (by simp)
  · rcases List.eq_nil_or_concat L with rfl | ⟨L', z, rfl⟩
    · have h' : p ++ [.application n, .position y] = q ++ [.label l, .position (j + 1)] := by
        simpa using h
      exact absurd (two_last h').1 (by simp)
    · have h' : (p ++ [.application n] ++ L'.map Segment.position) ++ [.position z, .position y] =
          q ++ [.label l, .position (j + 1)] := by
        simpa using h
      exact absurd (two_last h').1 (by simp)

/-- **A world whose request supplies nothing keeps `noReqRow`.** -/
theorem worldCheck_noReqRow (hreq : ∀ k, w.ctx.req k = none) : WorldCheck w A noReqRow where
  root := by
    rintro ⟨q, l, j, h⟩
    have := congrArg List.length h
    simp [Instance.path] at this
  app := fun _ _ _ => by
    simp only [noReqRow, Instance.path]
    exact app_path_not_row _ _ _
  row := fun _ _ _ _ _ _ hr _ _ => by
    rw [hreq] at hr
    cases hr
  sup := fun _ _ _ _ _ _ _ => by
    rintro ⟨q, l, j, h⟩
    have := congrArg List.getLast? h
    simp [Instance.path] at this
  list := fun _ _ _ _ _ _ _ _ _ => trivial
  pend := fun _ _ _ => trivial

/-- **A binder at a position other than `0` that is a row of a request fails `provCheck`** in a
world whose request supplies nothing, in a frame that satisfies `noReqRow`. -/
theorem not_prov_row (hreq : ∀ k, w.ctx.req k = none) (hR : RankedWorld w A) {Φ : Frame}
    (hΦ : HoldF noReqRow Φ) {op : Expr} {dd : Nat} {q : Key} {l j k : Nat} :
    ¬ HoldF (provCheck w A)
      (Φ.extend op (.ready (.inst (.mk dd (q ++ [.label l, .position (j + 1)]) []))) (k + 1)) := by
  intro h
  obtain ⟨i, bs, o⟩ := Φ
  have hb := h.binds 0 _ rfl (by simp)
  obtain ⟨l', b, -, hg, he⟩ := hb
  have hT := hold_elem (worldCheck_noReqRow hreq) hR he hg (by simpa [outside, Frame.extend, Frame.instance, Frame.bound, Frame.owner] using hΦ)
  cases hT with
  | ready hv =>
    cases hv with
    | inst hI =>
      cases hI with
      | mk hc _ => exact hc ⟨q, l, j, rfl⟩

/-- **`ReachedHold` is false in the accepting world of a setup** whose answer of `total` has an
entry at a frame that binds, at a position other than `0`, a row of the request, outside a frame
that satisfies `noReqRow`. -/
theorem reachedHold_accepting_false {c : Ctx} {L : Limits} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) {Φ : Frame}
    (hΦ : HoldF noReqRow Φ) {op : Expr} {dd : Nat} {q : Key} {l j k : Nat}
    (hf : e.place.frame =
      Φ.extend op (.ready (.inst (.mk dd (q ++ [.label l, .position (j + 1)]) []))) (k + 1)) :
    ¬ ReachedHold (c.accepting A L) A := by
  intro hRH
  have h := hRH _ (reached_entry hS (Or.inr rfl) hT he)
  rw [hf] at h
  exact not_prov_row (fun _ => rfl) (ranked_accepting hS (chOfA c A L)) hΦ h

/-- The frame of a member of the root instance satisfies `noReqRow`. -/
theorem root_frame_noReqRow (d l : Nat) : HoldF noReqRow ((Instance.mk d [] []).frame l) := by
  refine HoldI.frame (HoldI.mk ?_ (by simp)) l
  rintro ⟨q, l', j, h⟩
  have := congrArg List.length h
  simp [Instance.path] at this

/-- **The element places of a `filter` entry are entries**: an entry of an answer at a `filter` whose
list has a list value before it is preceded by an entry at each element place. -/
theorem filter_elem_entry {c : Ctx} {es : List Entry} (hA : IsAnswer c es) {i : Nat} {e : Entry}
    (hi : es[i]? = some e) {Φ : Frame} {l cond : Expr} (hp : e.place = ⟨Φ, .filter l cond⟩)
    {ts : List Thunk} (hl : Memo.ofEntries (es.take i) ⟨Φ, l⟩ = some (.val (.list ts))) {j : Nat}
    {t : Thunk} (ht : ts[j]? = some t) :
    ∃ e' ∈ es, e'.place = ⟨Φ.extend (.filter l cond) t (j + 1), cond⟩ := by
  have hs := hA.2 i e hi
  rw [hp] at hs
  generalize e.reads = rs at hs
  generalize e.outcome = o at hs
  cases hs with
  | filter hl' hv hG _ =>
    rw [hl] at hl'
    cases hl'
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    have hmem : (⟨Φ.extend (.filter l cond) t (j + 1), cond⟩ : Place) ∈
        elementPlaces (.filter l cond) Φ ts cond := by
      unfold elementPlaces
      rw [List.mem_iff_getElem?]
      exact ⟨j, by simp [List.getElem?_mapIdx, ht]⟩
    obtain ⟨o, ho⟩ := QuerySimStepStrict.gets_some hG _ hmem
    obtain ⟨k, a, -, hka, hap, -⟩ := Memo.ofEntries_take ho
    exact ⟨a, List.mem_of_getElem? hka, hap⟩
  | filterNone hl' hn =>
    rw [hl] at hl'
    cases hl'
    exact absurd rfl (hn _)

/-- **`ReachedHold` is false in the accepting world of a setup** whose answer of `total` has an entry
at a `filter` of a member of the root instance whose list has, before it, a list value that holds a
row of the request. -/
theorem reachedHold_accepting_false_filter {c : Ctx} {L : Limits} {es : List Entry} {i : Nat}
    {e : Entry} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (hi : es[i]? = some e) {d l0 : Nat} {lx cond : Expr}
    (hp : e.place = ⟨(Instance.mk d [] []).frame l0, .filter lx cond⟩) {ts : List Thunk}
    (hl : Memo.ofEntries (es.take i) ⟨(Instance.mk d [] []).frame l0, lx⟩ = some (.val (.list ts)))
    {dd : Nat} {q : Key} {l j n : Nat}
    (ht : ts[j]? = some (.ready (.inst (.mk dd (q ++ [.label l, .position (n + 1)]) [])))) :
    ¬ ReachedHold (c.accepting A L) A := by
  obtain ⟨e', he', hp'⟩ := filter_elem_entry hT.1 hi hp hl ht
  exact reachedHold_accepting_false hS hT he' (root_frame_noReqRow d l0) (by rw [hp'])

end ReachHoldCex

end OutcomeChain

end Lemma.Ir
