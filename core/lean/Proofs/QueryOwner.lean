module
public import Proofs.BoundCoverMain
public import Proofs.BoundInstances
public import Specification.Ir.QueryWorld

/-! The frame of a `given` of an answer is the frame of its member: its owner is the member the
`given` is the expression of. Every entry of an answer in which every entry is of `PlacedIn` or read
later is a place of a node of a root (`answer_cover`), and the frames of the nodes of a root keep the
owner of the root. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryOwner

open BoundProof

theorem extend_owner (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    (Φ.extend op t j).owner = Φ.owner := by
  cases Φ; rfl

theorem bodyFrames_owner (M : Memo) (op l : Expr) (S : Finset Frame) (ow : Option Nat)
    (h : ∀ Φ ∈ S, Φ.owner = ow) : ∀ Φ ∈ bodyFrames M op l S, Φ.owner = ow := by
  intro Φ hΦ
  unfold bodyFrames at hΦ
  obtain ⟨Φ0, h0, hΦ⟩ := Finset.mem_biUnion.mp hΦ
  have hi := h Φ0 h0
  split at hΦ
  · split at hΦ
    · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp (List.mem_toFinset.mp hΦ)
      rw [extend_owner]
      exact hi
    · simp at hΦ
  · simp at hΦ

theorem kids_owner (M : Memo) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann) (e : Expr)
    (ow : Option Nat) (h : ∀ Φ ∈ S, Φ.owner = ow) :
    ∀ c ∈ Expr.kids M S F b a e, ∀ Φ ∈ c.2.2.2.2, Φ.owner = ow := by
  intro c hc Φ hΦ
  unfold Expr.kids at hc
  split at hc
  · split at hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact h Φ hΦ
      · rw [List.mem_singleton] at hc
        subst hc
        exact bodyFrames_owner M _ _ S ow h Φ hΦ
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
      exact h Φ hΦ
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
    exact h Φ hΦ

theorem occS_owner (M : Memo) (ow : Option Nat) : ∀ (k : Nat) (S : Finset Frame) (F : Nat)
    (b : Bool) (a : Ann) (e : Expr), (∀ Φ ∈ S, Φ.owner = ow) →
    ∀ ν ∈ Expr.occS M k S F b a e, ∀ Φ ∈ ν.2.2.2.2, Φ.owner = ow
  | 0, S, F, b, a, e, h, ν, hν => by simp [Expr.occS] at hν
  | k + 1, S, F, b, a, e, h, ν, hν => by
    unfold Expr.occS at hν
    rcases List.mem_cons.mp hν with rfl | hν
    · exact h
    · obtain ⟨c, hc, hν⟩ := List.mem_flatMap.mp hν
      exact occS_owner M ow k c.2.2.2.2 c.2.2.1 c.2.2.2.1 c.2.1 c.1
        (kids_owner M S F b a e ow h c hc) ν hν

theorem rootNodes_owner (M : Memo) (I : Finset Instance) (F0 : Nat)
    (ro : Option Nat × Expr × Ann) :
    ∀ ν ∈ rootNodes M I F0 ro, ∀ Φ ∈ ν.2.2.2.2, Φ.owner = ro.1 := by
  apply occS_owner
  intro Φ hΦ
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hΦ
  rfl

theorem extend_positions (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    (Φ.extend op t j).positions = j :: Φ.positions := by
  cases Φ; rfl

theorem bodyFrames_pos (M : Memo) (op l : Expr) (S : Finset Frame)
    (h : ∀ Φ ∈ S, 0 ∉ Φ.positions) : ∀ Φ ∈ bodyFrames M op l S, 0 ∉ Φ.positions := by
  intro Φ hΦ
  unfold bodyFrames at hΦ
  obtain ⟨Φ0, h0, hΦ⟩ := Finset.mem_biUnion.mp hΦ
  have hi := h Φ0 h0
  split at hΦ
  · split at hΦ
    · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp (List.mem_toFinset.mp hΦ)
      rw [extend_positions]
      simp only [List.mem_cons, Nat.right_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        false_or]
      exact hi
    · simp at hΦ
  · simp at hΦ

theorem kids_pos (M : Memo) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann) (e : Expr)
    (h : ∀ Φ ∈ S, 0 ∉ Φ.positions) :
    ∀ c ∈ Expr.kids M S F b a e, ∀ Φ ∈ c.2.2.2.2, 0 ∉ Φ.positions := by
  intro c hc Φ hΦ
  unfold Expr.kids at hc
  split at hc
  · split at hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact h Φ hΦ
      · rw [List.mem_singleton] at hc
        subst hc
        exact bodyFrames_pos M _ _ S h Φ hΦ
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
      exact h Φ hΦ
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
    exact h Φ hΦ

theorem occS_pos (M : Memo) : ∀ (k : Nat) (S : Finset Frame) (F : Nat)
    (b : Bool) (a : Ann) (e : Expr), (∀ Φ ∈ S, 0 ∉ Φ.positions) →
    ∀ ν ∈ Expr.occS M k S F b a e, ∀ Φ ∈ ν.2.2.2.2, 0 ∉ Φ.positions
  | 0, S, F, b, a, e, h, ν, hν => by simp [Expr.occS] at hν
  | k + 1, S, F, b, a, e, h, ν, hν => by
    unfold Expr.occS at hν
    rcases List.mem_cons.mp hν with rfl | hν
    · exact h
    · obtain ⟨c, hc, hν⟩ := List.mem_flatMap.mp hν
      exact occS_pos M k c.2.2.2.2 c.2.2.1 c.2.2.2.1 c.2.1 c.1
        (kids_pos M S F b a e h c hc) ν hν

theorem rootNodes_pos (M : Memo) (I : Finset Instance) (F0 : Nat)
    (ro : Option Nat × Expr × Ann) :
    ∀ ν ∈ rootNodes M I F0 ro, ∀ Φ ∈ ν.2.2.2.2, 0 ∉ Φ.positions := by
  apply occS_pos
  intro Φ hΦ
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hΦ
  simp [Frame.positions, Frame.bound]

end QueryOwner

/-- The frame of a `given` of an answer in which every entry is of `PlacedIn` or read later is owned by
the member that the `given` names. -/
theorem given_owner_of_answer {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) {e : Entry}
    (he : e ∈ es) {Φ : Frame} {l : Nat} {fb : Option Expr} (hp : e.place = ⟨Φ, .given l fb⟩) :
    Φ.owner = some l := by
  rcases BoundProof.answer_cover hS hA hall e he with hr | hs
  · obtain ⟨d, D, ro, ν, hD, hro, hν, Φ', hΦ', hπ⟩ := BoundProof.mem_rootPlaces.mp hr
    rw [hp] at hπ
    simp only [Place.mk.injEq] at hπ
    obtain ⟨rfl, hν1⟩ := hπ
    have hown := QueryOwner.rootNodes_owner _ _ _ ro ν hν Φ hΦ'
    obtain ⟨o, ho, ho1⟩ := BoundProof.rootNodes_occ _ _ _ ro ν hν
    have hog : o.1 = .given l fb := ho1.trans hν1.symm
    have hdef := hS.definitionOk hD
    unfold Definition.rootsOf at hro
    rcases List.mem_append.mp hro with hro | hro
    · obtain ⟨m, hmD, rfl⟩ := List.mem_map.mp hro
      have hmo := hdef.2.1 m hmD
      have h5 := hmo.2.2.2.2.1 o ho (by rw [hog]; trivial)
      have hl : l = m.label := hmo.2.2.2.2.2.1 l fb (hog.symm.trans h5).symm
      rw [hown, hl]
    · obtain ⟨t, ht, hr'⟩ := List.mem_flatMap.mp hro
      obtain ⟨r', hr'', rfl⟩ := List.mem_map.mp hr'
      have hso := hdef.2.2 t ht r' hr''
      exact absurd (List.any_eq_true.mpr ⟨o, ho, decide_eq_true
        (show Expr.IsGiven o.1 by rw [hog]; trivial)⟩) hso.2.2.1
  · obtain ⟨d, D, j, t, r, -, -, -, -, hπ⟩ := BoundProof.mem_sizeOfPlaces.mp hs
    rw [hp] at hπ
    simp only [Place.mk.injEq] at hπ
    exact absurd hπ.2 (by simp)

/-- No frame of a place of an answer in which every entry is of `PlacedIn` or read later binds an
element at the position `0`: every position of an answer is at least 1. -/
theorem entry_positions {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) {e : Entry}
    (he : e ∈ es) : 0 ∉ e.place.frame.positions := by
  rcases BoundProof.answer_cover hS hA hall e he with hr | hs
  · obtain ⟨d, D, ro, ν, hD, hro, hν, Φ', hΦ', hπ⟩ := BoundProof.mem_rootPlaces.mp hr
    rw [hπ]
    exact QueryOwner.rootNodes_pos _ _ _ ro ν hν Φ' hΦ'
  · obtain ⟨d, D, j, t, r, -, -, -, -, hπ⟩ := BoundProof.mem_sizeOfPlaces.mp hs
    rw [hπ]
    simp [Instance.sizeFrame, Frame.positions, Frame.bound]

/-- No place of such an answer is the unknown element of a list. -/
theorem entry_not_element {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) {e : Entry}
    (he : e ∈ es) : ¬ e.place.IsElement := by
  rintro ⟨k, -, hk⟩
  exact entry_positions hS hA hall he (List.mem_of_getElem? hk)

/-- The path of an instance that such an answer makes has no position `0`. -/
theorem made_path {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ (n : Nat) (i : Instance), i.path.length = n → BoundProof.Made c es i →
      Segment.position 0 ∉ i.path := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn hi
    cases hi with
    | root => simp [Ctx.rootInstance, Instance.path]
    | @apply e Φ f n' args he hp =>
      have hm := BoundProof.answer_made hS hA hall e he
      have hpos := entry_positions hS hA hall he
      rw [hp] at hm hpos
      have hlt : Φ.instance.path.length < n := by
        rw [← hn]
        simp [BoundProof.applyInst, Instance.path]
      have h0 := ih _ hlt Φ.instance rfl hm
      simp only [BoundProof.applyInst, Instance.path, List.mem_append, List.mem_singleton,
        reduceCtorEq, or_false, List.mem_map, Segment.position.injEq, not_or, not_exists,
        not_and]
      exact ⟨h0, fun x hx hx0 => hpos (hx0 ▸ hx)⟩
    | @row e Φ l fb dd n' j0 D m hi' he hp hb hD hm hty hr hj =>
      have hlt : Φ.instance.path.length < n := by
        rw [← hn]
        simp [Instance.path]
      have h0 := ih _ hlt Φ.instance rfl hi'
      intro hmem
      rw [show (Instance.mk dd (Φ.instance.path ++ [.label l, .position (j0 + 1)]) []).path =
        Φ.instance.path ++ [.label l, .position (j0 + 1)] from rfl] at hmem
      rcases List.mem_append.mp hmem with h | h
      · exact h0 h
      · simp at h

/-- The path of the instance of every place of such an answer has no position `0`. -/
theorem entry_path {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) {e : Entry}
    (he : e ∈ es) : Segment.position 0 ∉ e.place.frame.instance.path :=
  made_path hS hA hall _ _ rfl (BoundProof.answer_made hS hA hall e he)

end Lemma.Ir
