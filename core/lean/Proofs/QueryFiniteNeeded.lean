module
public import Proofs.QueryFinitePattern
public import Proofs.QueryFiniteNeededWorld
public import Proofs.PlacedLaw

/-! Part Fin, the pattern of `needed` (prefix `finN`). The first row at the position `0` on the path
of an instance (`finPOpenRows`) is of a list that the request gives no rows of: at the root, under
a row at a position of `1` or more and under an application the first such row stays where it was,
and a row at the position `0` is made only for a `given` whose value may still change
(`Supplied.rows`), which in the world of the requests that widen `c` is one that `c` does not
supply when its path has no position `0`. So every instance of an answer of `c`
(`finN_answer`), and every instance that a place the answer reads or may still read may have
(`QueryFiniteNeededWorld`), satisfies it, and `needed` is a finite union of patterns. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryFiniteNeeded

open QueryFinitePattern
open FramesSitedProof

/-! ## The first row at the position `0` -/

theorem finN_open_append {c : Ctx} {p s : Key} (hp : finPOpenRows c p)
    (hs : ∀ q l0 rest, p ++ s = q ++ [.label l0, .position 0] ++ rest →
      p.length ≤ q.length + 1 → Segment.position 0 ∉ q →
      ∀ n, c.req (q ++ [.label l0]) ≠ some (.rows n)) :
    finPOpenRows c (p ++ s) := by
  intro q l0 rest he hq n
  by_cases hlen : q.length + 2 ≤ p.length
  · have h1 : p.take (q.length + 2) = q ++ [.label l0, .position 0] := by
      have := congrArg (List.take (q.length + 2)) he
      rw [List.take_append_of_le_length hlen] at this
      rw [this, List.append_assoc, List.take_length_add_append]
      simp
    have hp' : p = q ++ [.label l0, .position 0] ++ p.drop (q.length + 2) := by
      calc p = p.take (q.length + 2) ++ p.drop (q.length + 2) := (List.take_append_drop _ _).symm
        _ = _ := by rw [h1]
    exact hp q l0 _ hp' hq n
  · exact hs q l0 rest he (by omega) hq n

theorem finN_at_zero {p s q rest : Key} {l0 : Nat}
    (he : p ++ s = q ++ [.label l0, .position 0] ++ rest) (hle : p.length ≤ q.length + 1) :
    s[q.length + 1 - p.length]? = some (.position 0) := by
  have hi : (q ++ [.label l0, .position 0] ++ rest)[q.length + 1]? = some (.position 0) := by
    simp
  rw [← he, List.getElem?_append_right (by omega)] at hi
  exact hi

theorem finN_at_label {p s q rest : Key} {l0 : Nat}
    (he : p ++ s = q ++ [.label l0, .position 0] ++ rest) (hle : p.length ≤ q.length) :
    s[q.length - p.length]? = some (.label l0) := by
  have hi : (q ++ [.label l0, .position 0] ++ rest)[q.length]? = some (.label l0) := by
    simp
  rw [← he, List.getElem?_append_right (by omega)] at hi
  exact hi

theorem finN_open_nil (c : Ctx) : finPOpenRows c [] := by
  intro q l0 rest h
  have := congrArg List.length h
  simp at this

theorem finN_open_row {c : Ctx} {p : Key} (l j : Nat) (hp : finPOpenRows c p) :
    finPOpenRows c (p ++ [.label l, .position (j + 1)]) := by
  refine finN_open_append hp ?_
  intro q l0 rest he hle _ n
  have hi := finN_at_zero he hle
  obtain hk | hk | hk : q.length + 1 - p.length = 0 ∨ q.length + 1 - p.length = 1 ∨
      2 ≤ q.length + 1 - p.length := by omega
  · rw [hk] at hi; simp at hi
  · rw [hk] at hi; simp at hi
  · rw [List.getElem?_eq_none (by simp; omega)] at hi
    cases hi

theorem finN_open_app {c : Ctx} {p : Key} (n : Nat) (ps : List Nat) (hp : finPOpenRows c p) :
    finPOpenRows c (p ++ [.application n] ++ ps.map .position) := by
  rw [List.append_assoc]
  refine finN_open_append hp ?_
  intro q l0 rest he hle _ m
  have hi := finN_at_zero he hle
  obtain hk | hk : q.length + 1 - p.length = 0 ∨ 1 ≤ q.length + 1 - p.length := by omega
  · rw [hk] at hi; simp at hi
  · have hl := finN_at_label he (by omega)
    obtain hk' | ⟨k, hk'⟩ : q.length - p.length = 0 ∨ ∃ k, q.length - p.length = k + 1 := by
      rcases h : q.length - p.length with _ | k
      · exact Or.inl rfl
      · exact Or.inr ⟨k, rfl⟩
    · rw [hk'] at hl; simp at hl
    · rw [hk'] at hl
      simp only [List.singleton_append, List.getElem?_cons_succ, List.getElem?_map,
        Option.map_eq_some_iff] at hl
      obtain ⟨x, -, hx⟩ := hl
      cases hx

theorem finN_open_supplied {c : Ctx} {p : Key} (l : Nat) (hp : finPOpenRows c p)
    (hs : Segment.position 0 ∉ p → ∀ n, c.req (p ++ [.label l]) ≠ some (.rows n)) :
    finPOpenRows c (p ++ [.label l, .position 0]) := by
  refine finN_open_append hp ?_
  intro q l0 rest he hle hq n
  have hi := finN_at_zero he hle
  obtain hk | hk | hk : q.length + 1 - p.length = 0 ∨ q.length + 1 - p.length = 1 ∨
      2 ≤ q.length + 1 - p.length := by omega
  · rw [hk] at hi; simp at hi
  · have hqp : q.length = p.length := by omega
    have hl := finN_at_label he (by omega)
    rw [show q.length - p.length = 0 by omega] at hl
    simp only [List.getElem?_cons_zero, Option.some.injEq, Segment.label.injEq] at hl
    subst hl
    have hq' : q = p := by
      have := congrArg (List.take q.length) he
      rw [show q.length = p.length from hqp] at this
      simp only [List.take_left', List.append_assoc] at this
      rw [show p.length = q.length from hqp.symm] at this
      simpa using this.symm
    subst hq'
    exact hs hq n
  · rw [List.getElem?_eq_none (by simp; omega)] at hi
    cases hi

/-! ## The world of the requests that widen `c` -/

theorem finN_keyOf_no_zero {Φ : Frame} {l : Nat} (h : Segment.position 0 ∉ Φ.instance.path) :
    Segment.position 0 ∉ Φ.keyOf l := by
  unfold Frame.keyOf
  simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
  exact h

/-- The world of the requests that widen `c` keeps the first row at the position `0` open. -/
theorem finN_hyp_widening (c : Ctx) (A : Annotations) (L : Limits) :
    FinNHyp (finPOpenRows c) (c.widening A L) where
  root := finN_open_nil c
  row := fun _ l j hp => finN_open_row l j hp
  app := fun _ n ps hp => finN_open_app n ps hp
  supplied := by
    intro Φ l T dd hs _ hp
    have he : Φ.keyOf l ++ [.position 0] = Φ.instance.path ++ [.label l, .position 0] := by
      simp [Frame.keyOf]
    rw [he]
    refine finN_open_supplied l hp ?_
    intro h0 n hn
    rcases hs with ⟨k, hm, hO⟩ | ⟨rv, f, hr, -, hnames, -⟩
    · have hk : k = Φ.keyOf l := Key.eq_of_matches (finN_keyOf_no_zero h0) hm
      subst hk
      have hnone : c.req (Φ.keyOf l) = none := hO.1
      rw [show Φ.keyOf l = Φ.instance.path ++ [.label l] from rfl, hn] at hnone
      cases hnone
    · have hr' : c.req (Φ.instance.path ++ [.label l]) = some rv := hr
      rw [hn] at hr'
      cases hr'
      cases hnames

/-! ## The answer -/

theorem finN_sound_take {c : Ctx} {es : List Entry} (hA : IsAnswer c es) :
    ∀ i, SoundFinN (finPOpenRows c) (Memo.ofEntries (es.take i)) := by
  intro i
  induction i with
  | zero =>
    intro π o h
    simp [Memo.ofEntries] at h
  | succ i ih =>
    by_cases hi : i < es.length
    · have he : es[i]? = some es[i] := by simp [hi]
      have hstep := hA.2 i es[i] he
      rw [List.take_add_one, he]
      intro π o hπ hF
      simp only [Option.toList_some] at hπ
      rcases Memo.ofEntries_snoc hπ with h1 | ⟨h1, h2⟩
      · exact ih π o h1 hF
      · subst h1
        subst h2
        exact (step_finN (finN_open_nil c) (fun _ l j hp => finN_open_row l j hp)
          (fun _ n ps hp => finN_open_app n ps hp) ih hF hstep).1
    · have h1 : es.length ≤ i := by omega
      rw [List.take_of_length_le h1] at ih
      rw [List.take_of_length_le (by omega)]
      exact ih

theorem finN_placedIn_ind {c : Ctx} {es : List Entry} (hA : IsAnswer c es) :
    PlacedInd c es (fun π => FinNF (finPOpenRows c) π.frame) (FinNV (finPOpenRows c)) := by
  have hfull : SoundFinN (finPOpenRows c) (Memo.ofEntries es) := by
    have := finN_sound_take hA es.length
    rwa [List.take_length] at this
  refine
    { root := ?_
      part := fun Φ e p _ hP _ => hP
      element := ?_
      read := fun i e hi hP r hr =>
        (step_finN (finN_open_nil c) (fun _ l j hp => finN_open_row l j hp)
          (fun _ n ps hp => finN_open_app n ps hp) (finN_sound_take hA i) hP (hA.2 i e hi)).2 r hr
      list := fun π ts t e Φ hP hv ht he => by
        have := (hfull _ _ hv hP).list_inv _ ht
        subst he
        exact finN_thunk_frame this
      value := fun π v hP hv => hfull _ _ hv hP
      ready := fun ts t v hQ ht hr => by
        have := hQ.list_inv _ ht
        subst hr
        cases this with
        | ready hv => exact hv
      row := fun rows j ks hQ hr => AtV.inst (hQ.keyed_inv.1 _ hr)
      inst := fun j D m hQ _ _ => hQ.inst_inv.frame _
      size := fun j D t r hQ _ _ _ => hQ.inst_inv.sizeFrame }
  · intro π hr
    obtain ⟨D, m, hD, hm, rfl⟩ := hr
    exact (AtI.mk (finN_open_nil c) (by simp) :
      FinNI (finPOpenRows c) c.rootInstance).frame _
  · intro Φ e l b v ts t j _ hP _ hl hv ht
    have hV : FinNV (finPOpenRows c) v := hfull ⟨Φ, l⟩ _ hl hP
    exact hP.extend (hV.asList_inv hv t (List.mem_of_getElem? ht)) _

/-- Every instance in the frame of every place of an answer keeps the first row at the position `0`
open. -/
theorem finN_answer {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hT : TotalLaw c (c.prog.bound A L.rows) es) :
    ∀ e ∈ es, FinNF (finPOpenRows c) e.place.frame :=
  (finN_placedIn_ind hT.1).all hT.1 hT.placedIn

/-- Every place that the answer for a place of an answer reads or may still read, in the world of
the requests that widen `c`, is in a frame whose instances keep the first row at the position `0`
open. -/
theorem finN_reaches {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hT : TotalLaw c (c.prog.bound A L.rows) es) {e : Entry} (he : e ∈ es) {ρ : Place}
    (h : Reaches (c.widening A L) e.place ρ) : FinNF (finPOpenRows c) ρ.frame := by
  induction h with
  | here => exact finN_answer hT e he
  | read _ hr ih => exact finN_mayRead (finN_hyp_widening c A L) hr ih

/-! ## The pattern of `needed` -/

/-- **The pattern of `needed`**: when the answer for a place of an answer reaches finitely many
places, the keys of `needed` are those that finitely many keys of the world match. -/
theorem needed_pattern_of_reach {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) {e : Entry} (he : e ∈ es)
    (hR : {ρ | Reaches (c.widening A L) e.place ρ}.Finite) :
    ∃ P : Finset Key, ∀ k, Needed c A L e.place k ↔ ∃ p ∈ P, Key.Matches p k :=
  fin_needed_pattern_of_open hS hR fun _ _ hp =>
    (finN_reaches hT he (finP_pending_reaches hp)).instance'.holds

end QueryFiniteNeeded

end Lemma.Ir
