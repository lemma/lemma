module
public import Proofs.Query.RoomCountRho

/-! Layer 9 of the room (route B), the field `sup` of `PlaceCounts`: **one place per key** of the
walk of a unit (lc-run-6, gaps 2 and 4).

- One instance per sited key (`aInst_unique`): an application at an instance is the instance its
  rule makes (`mayOut_apply`), and a row is the instance of the site of its key with no arguments
  (`RowArgs`, a check the world keeps).
- So the place a walk reads at a key is one (`KeyPlace`, `keyPlace_unique`): the application `n` at
  the instance at `κ` for the key `κ ++ [application n]`, the list of the member `l` there for the
  key `κ ++ [label l]`; and the size of a unit at the instance at a key is one (`SizeAt`).
- Every place on the reads of a unit `f` of a sited key is one of these at a key that matches a
  prefix of `f.1` (`SupPlace`): the walks (`walk_supPlace`) and what reading the unit reads
  (`unitReads_supPlace`; the elements of a list of rows are ready, `walk_elem_ready`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.FramesSitedProof

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Keys -/

theorem not_row_of_app {a p : Key} {n l k : Nat} {ps : List Nat}
    (h : a ++ [.application n] ++ ps.map Segment.position = p ++ [.label l, .position k]) :
    False := by
  have h2 := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.append_assoc] at h2
  rw [← List.map_reverse] at h2
  generalize ps.reverse = qs at h2
  rcases qs with _ | ⟨x, _ | ⟨y, qs⟩⟩ <;> simp at h2

theorem matches_app {a a' b b' : Key} (ha : Key.Matches a a') (hb : Key.Matches b b') :
    Key.Matches (a ++ b) (a' ++ b') := by
  unfold Key.Matches at *
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact List.Forall₂.cons h ih

theorem matches_self_seg {s : Segment} (h : ∀ j, s ≠ .position j) : Segment.Matches s s := by
  match s, h with
  | .label _, _ => rfl
  | .application _, _ => rfl
  | .position j, h => exact absurd rfl (h j)

theorem matches_prefix {κ q x : Key} (h : Key.Matches κ q) (hx : x <+: κ) :
    ∃ q', q' <+: q ∧ Key.Matches x q' := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨a', b', rfl, ha, -⟩ := matches_append h
  exact ⟨a', ⟨b', rfl⟩, ha⟩

theorem posCount_matches {κ q : Key} (h : Key.Matches κ q) : posCount κ = posCount q := by
  unfold Key.Matches at h
  induction h with
  | nil => rfl
  | @cons a s κ' q' hs _ ih =>
    match a, hs with
    | .label _, hs => rw [show s = _ from hs.symm]; simp only [posCount]; exact ih
    | .application _, hs => rw [show s = _ from hs.symm]; simp only [posCount]; exact ih
    | .position (j + 1), hs => rw [show s = _ from hs.symm]; simp only [posCount]; omega
    | .position 0, hs =>
      obtain ⟨j, rfl, -⟩ := hs
      simp only [posCount]
      omega

theorem zeroTail_snoc {κ : Key} {s : Segment} (h : ZeroTail κ) (hs : ∀ j, s ≠ .position j) :
    ZeroTail (κ ++ [s]) := by
  intro a b hab ha j hj
  rcases List.eq_nil_or_concat b with rfl | ⟨b', t, rfl⟩
  · cases hj
  · rw [List.concat_eq_append] at hab hj
    have e : κ ++ [s] = (a ++ b') ++ [t] := by rw [hab]; simp
    obtain ⟨h1, h2⟩ := List.append_inj' e rfl
    simp only [List.cons.injEq, and_true] at h2
    subst h2
    rcases List.mem_append.mp hj with hj | hj
    · exact h a b' h1 ha j hj
    · simp only [List.mem_singleton] at hj
      exact absurd hj.symm (hs j)

theorem rowPos_prefix {a b : Key} (h : RowPos (a ++ b)) : RowPos a := by
  intro x j y hxy
  exact h x j (y ++ b) (by rw [hxy]; simp)

theorem rows_snoc_label (k : Key) (l : Nat) : Key.rows (k ++ [.label l]) = Key.rows k := by
  simp [Key.rows, Key.rowsRev, Segment.kind]

/-- **A key made of applications and rows has as many rows as positions.** -/
theorem rows_eq_posCount : ∀ (n : Nat) {κ : Key}, κ.length ≤ n → RowPos κ →
    Key.rows κ = posCount κ := by
  intro n
  induction n with
  | zero =>
    intro κ hl _
    have hk : κ = [] := List.length_eq_zero_iff.mp (by omega)
    subst hk
    rfl
  | succ n ih =>
    intro κ hl h
    rcases List.eq_nil_or_concat κ with rfl | ⟨κ', s, rfl⟩
    · rfl
    · rw [List.concat_eq_append] at h ⊢
      simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hl
      match s with
      | .application m =>
        rw [QueryDepthW.Rank.finC_rows_app, posCount_append, ih (by omega) (rowPos_prefix h)]
        simp [posCount]
      | .label m =>
        rw [rows_snoc_label, posCount_append, ih (by omega) (rowPos_prefix h)]
        simp [posCount]
      | .position j =>
        obtain ⟨x', l, rfl⟩ := h κ' j [] rfl
        have e : x' ++ [Segment.label l] ++ [Segment.position j] =
            x' ++ [.label l, .position j] := by simp
        rw [e] at h ⊢
        simp only [List.length_append, List.length_singleton] at hl
        rw [QueryDepthW.Rank.finC_rows_row, posCount_append,
          ih (by omega) (rowPos_prefix h)]
        simp [posCount]

/-- A site is made of applications and rows. -/
theorem site_rowPos {P : Program} {ev : Evidence} {q : Key} {g : Nat} (h : Site P ev q g) :
    RowPos q := by
  induction h with
  | root =>
    intro x j y hxy
    exact absurd hxy.symm (by simp)
  | app _ _ ih => exact rowPos_app ih
  | row _ _ _ _ _ _ ih => exact rowPos_row ih

/-- The key of an instance a walk reaches ends at an instance. -/
theorem aInst_boundary {κ : Key} {i : Instance} {rs : List Place} (h : AInstanceAt w κ i rs) :
    Boundary κ := by
  cases h with
  | root => exact Or.inl rfl
  | @app p _ _ n => exact Or.inr (Or.inl ⟨n, by simp⟩)
  | @row p _ _ _ k => exact Or.inr (Or.inr ⟨k, by simp⟩)

/-! ## One instance per key -/

/-- An instance at a row has no arguments. -/
def RowArgs : Check where
  inst i := ∀ p l k, i.path = p ++ [.label l, .position k] → i.arguments = []
  bind _ _ := True

/-- **The world keeps `RowArgs`**: the root and an application are at no row, a row the request
gives and the row at the position `0` have no arguments. -/
theorem worldCheck_rowArgs : WorldCheck w A RowArgs where
  root := by
    intro p l k h
    have := congrArg List.length h
    simp [Instance.path] at this
  app := by
    intro Φ f n args _ _ _ p l k h
    exact (not_row_of_app h).elim
  row := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p l k _
    rfl
  sup := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ p l k _
    rfl
  list := by
    intro _ _ _ _ _ _ _ _ _
    trivial
  pend := by
    intro _ _ _
    trivial

theorem aInst_cases {κ : Key} {i : Instance} {rs : List Place} (h : AInstanceAt w κ i rs) :
    (κ = [] ∧ i = .mk w.ctx.prog.root [] []) ∨
    (∃ p i0 rs0 n l e, κ = p ++ [.application n] ∧ AInstanceAt w p i0 rs0 ∧
      w.ctx.evidence.application i0.definition n = some (l, e) ∧
      MayOut w ⟨i0.frameOf l, e⟩ (.val (.inst i))) ∨
    (∃ p l k, κ = p ++ [.label l, .position k] ∧ i.path = κ) := by
  cases h with
  | root => exact Or.inl ⟨rfl, rfl⟩
  | app hi he hm _ => exact Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl, hi, he, hm⟩)
  | row _ _ _ _ _ _ hp => exact Or.inr (Or.inr ⟨_, _, _, rfl, hp⟩)

/-- **At a sited key a walk reaches one instance.** -/
theorem aInst_unique (E : Env w A L) : ∀ (n : Nat) {κ : Key} {i i' : Instance}
    {rs rs' : List Place}, κ.length ≤ n → AInstanceAt w κ i rs → AInstanceAt w κ i' rs' →
    Sited w κ → i = i' := by
  intro n
  induction n with
  | zero =>
    intro κ i i' rs rs' hl h h' _
    have hk : κ = [] := List.length_eq_zero_iff.mp (by omega)
    rcases aInst_cases h with ⟨_, rfl⟩ | ⟨p, _, _, _, _, _, hp, _⟩ | ⟨p, _, _, hp, _⟩
    · rcases aInst_cases h' with ⟨_, rfl⟩ | ⟨p, _, _, _, _, _, hp, _⟩ | ⟨p, _, _, hp, _⟩
      · rfl
      · rw [hk] at hp; have := congrArg List.length hp; simp at this
      · rw [hk] at hp; have := congrArg List.length hp; simp at this
    · rw [hk] at hp; have := congrArg List.length hp; simp at this
    · rw [hk] at hp; have := congrArg List.length hp; simp at this
  | succ n ih =>
    intro κ i i' rs rs' hl h h' hs
    rcases aInst_cases h with ⟨hk, rfl⟩ | ⟨p, i0, rs0, m, l, e, hp, hi0, he, hm⟩ |
      ⟨p, l, k, hp, hip⟩
    · rcases aInst_cases h' with ⟨_, rfl⟩ | ⟨p, _, _, _, _, _, hp, _⟩ | ⟨p, _, _, hp, _⟩
      · rfl
      · rw [hk] at hp; have := congrArg List.length hp; simp at this
      · rw [hk] at hp; have := congrArg List.length hp; simp at this
    · rcases aInst_cases h' with ⟨hk, _⟩ | ⟨p', i0', rs0', m', l', e', hp', hi0', he', hm'⟩ |
        ⟨p', l', k', hp', _⟩
      · rw [hk] at hp; have := congrArg List.length hp; simp at this
      · obtain ⟨rfl, hmm⟩ := List.append_inj' (hp.symm.trans hp') rfl
        simp only [List.cons.injEq, Segment.application.injEq, and_true] at hmm
        subst hmm
        subst hp
        have hsp : Sited w p := sited_app hs
        have hle : p.length ≤ n := by simp at hl; omega
        have hi := ih hle hi0 hi0' hsp
        subst hi
        rw [he] at he'
        simp only [Option.some.injEq, Prod.mk.injEq] at he'
        obtain ⟨rfl, rfl⟩ := he'
        obtain ⟨f, args, rfl⟩ := evidence_apply he
        rw [mayOut_apply hm, mayOut_apply hm']
      · exact (not_row_of_app (ps := []) (by simpa using hp.symm.trans hp')).elim
    · rcases aInst_cases h' with ⟨hk, _⟩ | ⟨p', _, _, _, _, _, hp', _⟩ | ⟨p', l', k', hp', hip'⟩
      · rw [hk] at hp; have := congrArg List.length hp; simp at this
      · exact (not_row_of_app (ps := []) (by simpa using hp'.symm.trans hp)).elim
      · obtain ⟨q, dd, hmq, hsq⟩ := hs
        have hd := (chain_good E h ⟨q, dd, hmq, hsq⟩).2.2.1 dd q hmq hsq
        have hd' := (chain_good E h' ⟨q, dd, hmq, hsq⟩).2.2.1 dd q hmq hsq
        have ha := (aInst_hold E (worldCheck_rowArgs (A := A)) h ⟨q, dd, hmq, hsq⟩).1.holds p l k
          (hip.trans hp)
        have ha' := (aInst_hold E (worldCheck_rowArgs (A := A)) h' ⟨q, dd, hmq, hsq⟩).1.holds p l k
          (hip'.trans hp)
        rcases i with ⟨d1, p1, a1⟩
        rcases i' with ⟨d2, p2, a2⟩
        simp only [Instance.path, Instance.definition, Instance.arguments] at hip hip' hd hd' ha ha'
        rw [hip, hip', hd, hd', ha, ha']

/-! ## One place per key -/

/-- The place a walk reads at the key `k`: the application `n` at the instance at `κ` for
`k = κ ++ [application n]`, the list of the member `l` there for `k = κ ++ [label l]`. -/
def KeyPlace (w : World) (k : Key) (σ : Place) : Prop :=
  (∃ κ i rs n l e, k = κ ++ [.application n] ∧ AInstanceAt w κ i rs ∧ Sited w κ ∧
    w.ctx.evidence.application i.definition n = some (l, e) ∧ σ = ⟨i.frameOf l, e⟩) ∨
  (∃ κ i rs l D m, k = κ ++ [.label l] ∧ AInstanceAt w κ i rs ∧ Sited w κ ∧
    w.ctx.prog.definitions[i.definition]? = some D ∧ D.member l = some m ∧
    σ = ⟨i.frame l, m.expr⟩)

theorem keyPlace_unique (E : Env w A L) {k : Key} {σ σ' : Place} (h : KeyPlace w k σ)
    (h' : KeyPlace w k σ') : σ = σ' := by
  rcases h with ⟨κ, i, rs, n, l, e, rfl, hi, hs, he, rfl⟩ | ⟨κ, i, rs, l, D, m, rfl, hi, hs, hD, hm, rfl⟩
  · rcases h' with ⟨κ', i', rs', n', l', e', hk, hi', -, he', rfl⟩ |
      ⟨κ', i', rs', l', D', m', hk, -, -, -, -, rfl⟩
    · obtain ⟨rfl, hn⟩ := List.append_inj' hk rfl
      simp only [List.cons.injEq, Segment.application.injEq, and_true] at hn
      subst hn
      have := aInst_unique E _ le_rfl hi hi' hs
      subst this
      rw [he] at he'
      simp only [Option.some.injEq, Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      rfl
    · have := congrArg List.getLast? hk
      simp at this
  · rcases h' with ⟨κ', i', rs', n', l', e', hk, -, -, -, rfl⟩ |
      ⟨κ', i', rs', l', D', m', hk, hi', -, hD', hm', rfl⟩
    · have := congrArg List.getLast? hk
      simp at this
    · obtain ⟨rfl, hn⟩ := List.append_inj' hk rfl
      simp only [List.cons.injEq, Segment.label.injEq, and_true] at hn
      subst hn
      have := aInst_unique E _ le_rfl hi hi' hs
      subst this
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      rfl

/-- The size of the unit of `f` at the instance at the key `κ`. -/
def SizeAt (w : World) (f : Key × Nat × Nat × Int) (κ : Key) (σ : Place) : Prop :=
  ∃ i rs, AInstanceAt w κ i rs ∧ Sited w κ ∧ σ = ⟨i.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩

theorem sizeAt_unique (E : Env w A L) {f : Key × Nat × Nat × Int} {κ : Key} {σ σ' : Place}
    (h : SizeAt w f κ σ) (h' : SizeAt w f κ σ') : σ = σ' := by
  obtain ⟨i, rs, hi, hs, rfl⟩ := h
  obtain ⟨i', rs', hi', -, rfl⟩ := h'
  rw [aInst_unique E _ le_rfl hi hi' hs]

/-- **The places on the reads of the unit `f`**: the place a walk reads at a key that matches a
prefix of `f.1`, or the size of the unit at an instance whose key matches `f.1`. -/
def SupPlace (w : World) (f : Key × Nat × Nat × Int) (σ : Place) : Prop :=
  (∃ k q, q <+: f.1 ∧ Key.Matches k q ∧ KeyPlace w k σ) ∨ ∃ κ, Key.Matches κ f.1 ∧ SizeAt w f κ σ

/-- The places read to find an instance are places a walk to its key reads. -/
theorem chain_walk (E : Env w A L) : ∀ (n : Nat) {κ : Key} {i : Instance} {rs : List Place},
    κ.length ≤ n → AInstanceAt w κ i rs → ∀ {ρ : Place}, ρ ∈ rs →
      WalkDem w (fun x => x <+: κ) ρ := by
  intro n
  induction n with
  | zero =>
    intro κ i rs hl hi ρ hρ
    cases hi with
    | root => cases hρ
    | app => simp at hl
    | row => simp at hl
  | succ n ih =>
    intro κ i rs hl hi ρ hρ
    cases hi with
    | root => cases hρ
    | @app p i j n' l e rs hi he hm hp =>
      rcases List.mem_append.mp hρ with h | h
      · exact walk_mono (fun x hx => hx.trans (List.prefix_append _ _))
          (ih (by simp at hl; omega) hi h)
      · simp only [List.mem_singleton] at h
        subst h
        exact .app hi (List.prefix_refl _) he
    | @row p i r l k D m t rs hi hD hmm hr ht hf hp =>
      rcases List.mem_append.mp hρ with h | h
      · rcases List.mem_append.mp h with h | h
        · exact walk_mono (fun x hx => hx.trans (List.prefix_append _ _))
            (ih (by simp at hl; omega) hi h)
        · simp only [List.mem_singleton] at h
          subst h
          exact .list hi (List.prefix_refl _) hD hmm hr
      · cases t with
        | ready v => cases h
        | pending e Ψ => exact (walk_elem_ready E hi hD hmm hr ht).elim

/-- **A place a walk of the unit `f` reads is a place at a key** (`f.1` sited). -/
theorem walk_supPlace {f : Key × Nat × Nat × Int} {dd : Nat}
    (hsite : w.ctx.evidence.site f.1 = some dd) {K : Key → Prop} (hK : ∀ x, K x → ToUnit f.1 x)
    (E : Env w A L) {σ : Place} (h : WalkDem w K σ) : SupPlace w f σ := by
  have hW := toUnit_keys (w := w) hsite
  cases h with
  | @app κ i rs n l e hi hk he =>
    have hs := sited_app (hW _ (hK _ hk) (boundary_app κ n))
    obtain ⟨q, hq, hm⟩ := hK _ hk
    exact Or.inl ⟨_, q, hq, hm, Or.inl ⟨κ, i, rs, n, l, e, rfl, hi, hs, he, rfl⟩⟩
  | @list κ i rs l j D m hi hk hD hm hr =>
    have hs := sited_row (hW _ (hK _ hk) (boundary_row κ l j))
    obtain ⟨q, hq, hmq⟩ := hK _ hk
    obtain ⟨a', b', rfl, ha, hb⟩ := matches_append hmq
    obtain ⟨b1, b2, rfl, hb1, -⟩ := matches_append (a := [.label l]) (b := [.position j]) hb
    obtain ⟨t, rfl, ht⟩ := matches_one hb1
    have htl : Segment.label l = t := ht
    subst htl
    refine Or.inl ⟨κ ++ [.label l], a' ++ [.label l], ?_, matches_app ha ?_,
      Or.inr ⟨κ, i, rs, l, D, m, rfl, hi, hs, hD, hm, rfl⟩⟩
    · exact List.IsPrefix.trans (⟨b2, by simp⟩ : a' ++ [Segment.label l] <+: a' ++ ([.label l] ++ b2)) hq
    · exact List.Forall₂.cons rfl List.Forall₂.nil
  | elem hi _ hD hm hr ht => exact (walk_elem_ready E hi hD hm hr ht).elim

/-- **What reading a unit of a sited key reads is a place at a key.** -/
theorem unitReads_supPlace (E : Env w A L) {f : Key × Nat × Nat × Int} {dd : Nat}
    (hsite : w.ctx.evidence.site f.1 = some dd) {rs : List Place} (hu : UnitReads w f rs)
    {σ : Place} (hσ : σ ∈ rs) : SupPlace w f σ := by
  cases hu with
  | @size _ κ i rs hκ hi =>
    rcases List.mem_append.mp hσ with h | h
    · exact walk_supPlace hsite (fun x hx => by
        obtain ⟨q', hq', hm⟩ := matches_prefix hκ hx
        exact ⟨q', hq', hm⟩) E (chain_walk E _ le_rfl hi h)
    · simp only [List.mem_singleton] at h
      subst h
      exact Or.inr ⟨κ, hκ, i, rs, hi, ⟨f.1, dd, hκ, hsite⟩, rfl⟩
  | @list _ κ q rest i rs l j D m hq hκ hi hD hm hr =>
    have hqf : q <+: f.1 := ⟨[.label l, .position j] ++ rest, by rw [hq]; simp⟩
    rcases List.mem_append.mp hσ with h | h
    · exact walk_supPlace hsite (fun x hx => by
        obtain ⟨q', hq', hm⟩ := matches_prefix hκ hx
        exact ⟨q', hq'.trans hqf, hm⟩) E (chain_walk E _ le_rfl hi h)
    · simp only [List.mem_singleton] at h
      subst h
      have hs : Sited w κ := toUnit_keys (w := w) hsite κ ⟨q, hqf, hκ⟩ (aInst_boundary hi)
      refine Or.inl ⟨κ ++ [.label l], q ++ [.label l], ⟨[.position j] ++ rest, by rw [hq]; simp⟩,
        matches_app hκ (List.Forall₂.cons (show Segment.Matches (.label l) (.label l) from rfl)
          List.Forall₂.nil),
        Or.inr ⟨κ, i, rs, l, D, m, rfl, hi, hs, hD, hm, rfl⟩⟩

end Lemma.Link.RoomCount
