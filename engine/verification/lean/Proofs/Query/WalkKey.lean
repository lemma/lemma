module

public import Specification.Ir.QueryWorld
public import Proofs.QuerySimP8Rows
public import Proofs.QueryRank
public import Proofs.Steps.GivenPathReadSite
public import Proofs.SiteInv
public import Proofs.Query.WorldRep
public import Proofs.Query.GraphGivensLoop

/-! **The instances that `AInstanceAt` reaches at a key**: at most one, by one way (`ainst_unique`),
at a key with no position `0` (`ainst_no_zero`) that is a site of its definition, and one at every
path whose rows the request makes. So the walk of `world.rs` follows a key from the
front with at most one instance, and what reading a unit at a key reads (`UnitReads`) is what its
walk reads (`unitReads_iff`). -/

@[expose] public section

open Classical

namespace Lemma.Link.Walk

open Lemma.Link Lemma.Ir Lemma.Ir.QuerySimGiven Lemma.Link.QueryWorld Lemma.Link.QueryGraph
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank

variable {w : World}

/-! ## The keys -/

/-- The element at a list of rows that reading a unit along a path reads, when it may be an
instance: a ready row of the definition of the member, with no arguments. -/
theorem row_ready (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake) {q : Key} {i r : Instance}
    {rs : List Place} (hi : AInstanceAt w q i rs)
    (hsite : w.ctx.evidence.site q = some i.definition) {l k : Nat} {D : Definition}
    {m : MemberDecl} {t : Thunk} (hD : w.ctx.prog.definitions[i.definition]? = some D)
    (hm : D.member l = some m) (hr : w.RowsRead i l m) (ht : ElemFrom w ⟨i.frame l, m.expr⟩ t)
    (hf : ForceOut w t (.val (.inst r))) (hp : r.path = q ++ [.label l, .position k]) :
    1 ≤ k ∧ ∃ dd, (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) ∧
      r = .mk dd (q ++ [.label l, .position k]) [] ∧ t = .ready (.inst r) := by
  have hpath := hi.path_eq
  obtain ⟨fb, hfb, hrq⟩ := p8_member_given hP hI (fun _ => by rw [hpath]; exact hsite) hD hm hr
  rw [hfb] at ht
  obtain ⟨dd, hT, hdd, hor⟩ := p8_given_elem (Φ := i.frame l) hD hm hr.1 hrq ht hf
  obtain ⟨x, rfl, hx⟩ := RKP.given_elem (Φ := i.frame l) hD hm hr.1 hrq hT ht
  cases hf
  obtain ⟨ha, -⟩ := hx r rfl
  refine ⟨?_, dd, hT, ?_, rfl⟩
  · rcases hor with ⟨k', n, -, he⟩ | he
    · rw [hp] at he
      have := congrArg List.getLast? he
      simp at this
      omega
    · rw [hp] at he
      have := congrArg List.length he
      simp [rowPath] at this
  · rcases r with ⟨d, p, args⟩
    simp only [Instance.arguments, Instance.definition, Instance.path] at ha hdd hp
    subst ha hdd hp
    rfl

/-- **A key of an instance has no position `0`.** -/
theorem ainst_no_zero (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake) {q : Key} {i : Instance}
    {rs : List Place} (h : AInstanceAt w q i rs) : Segment.position 0 ∉ q :=
  match h with
  | .root => by simp
  | .app hi _ _ _ => by simpa using ainst_no_zero hP hI hi
  | .row hi hD hmm hr ht hf hp => by
    have h0 := ainst_no_zero hP hI hi
    have := (row_ready hP hI hi (p8_site hP hI hi h0) hD hmm hr ht hf hp).1
    simp only [List.mem_append, h0, List.mem_cons, List.not_mem_nil, or_false, false_or,
      reduceCtorEq, Segment.position.injEq]
    omega
termination_by structural h

/-- **An instance is at a site of its definition.** -/
theorem ainst_site (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake) {q : Key} {i : Instance}
    {rs : List Place} (h : AInstanceAt w q i rs) :
    w.ctx.evidence.site q = some i.definition :=
  p8_site hP hI h (ainst_no_zero hP hI h)

theorem ainst_matches (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake) {q : Key} {i : Instance}
    {rs : List Place} (h : AInstanceAt w q i rs) : Key.Matches q q :=
  Lemma.Ir.QueryFinitePattern.finP_matches_self (ainst_no_zero hP hI h)

/-! ## One instance, by one way -/

/-- **There is at most one instance at a key, by one way.** -/
theorem ainst_unique (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake) {q : Key} {i : Instance}
    {rs : List Place} (h : AInstanceAt w q i rs) :
    ∀ i' rs', AInstanceAt w q i' rs' → i' = i ∧ rs' = rs :=
  match h with
  | .root => by
    intro i' rs' h'
    generalize hq : ([] : Key) = q at h'
    cases h' with
    | root => exact ⟨rfl, rfl⟩
    | app => simp at hq
    | row => simp at hq
  | .app (p := p) (n := n) hi he hm hp => by
    intro i' rs' h'
    generalize hq : p ++ [Segment.application n] = q at h'
    cases h' with
    | root => simp at hq
    | app hi' he' hm' hp' =>
      obtain ⟨rfl, h2⟩ := List.append_inj' hq rfl
      simp only [List.cons.injEq, Segment.application.injEq, and_true] at h2
      subst h2
      obtain ⟨rfl, rfl⟩ := ainst_unique hP hI hi _ _ hi'
      rw [he] at he'
      cases he'
      obtain ⟨f, args, rfl⟩ := application_apply he
      exact ⟨(Lemma.Ir.QueryDepthW.QueryTwo.apply_invC hm').trans (Lemma.Ir.QueryDepthW.QueryTwo.apply_invC hm).symm, rfl⟩
    | row =>
      have := congrArg List.getLast? hq
      simp at this
  | .row (p := p) (l := l) (k := k) hi hD hmm hr ht hf hp => by
    intro i' rs' h'
    generalize hq : p ++ [Segment.label l, .position k] = q at h'
    cases h' with
    | root => simp at hq
    | app =>
      have := congrArg List.getLast? hq
      simp at this
    | row hi' hD' hmm' hr' ht' hf' hp' =>
      obtain ⟨rfl, h2⟩ := List.append_inj' hq rfl
      simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨rfl, rfl⟩ := ainst_unique hP hI hi _ _ hi'
      rw [hD] at hD'
      cases hD'
      rw [hmm] at hmm'
      cases hmm'
      have hs := ainst_site hP hI hi
      obtain ⟨-, d1, hT1, hr1, rfl⟩ := row_ready hP hI hi hs hD hmm hr ht hf hp
      obtain ⟨-, d2, hT2, hr2, rfl⟩ := row_ready hP hI hi hs hD hmm hr' ht' hf' hp'
      have : d2 = d1 := by
        rcases hT1 with h1 | h1 <;> rcases hT2 with h2 | h2 <;> rw [h1] at h2 <;> simp at h2 <;>
          omega
      subst this
      exact ⟨hr2.trans hr1.symm, rfl⟩
termination_by structural h

/-! ## One step of a walk -/

/-- The instance at an application of the instance at a key. -/
theorem ainst_app {P : Key} {n : Nat} {J : Instance} {rs : List Place} :
    AInstanceAt w (P ++ [.application n]) J rs ↔
      ∃ I rs0 l e, AInstanceAt w P I rs0 ∧
        w.ctx.evidence.application I.definition n = some (l, e) ∧
        MayOut w ⟨I.frameOf l, e⟩ (.val (.inst J)) ∧ J.path = P ++ [.application n] ∧
        rs = rs0 ++ [⟨I.frameOf l, e⟩] := by
  constructor
  · intro h
    generalize hK : P ++ [Segment.application n] = K at h
    cases h with
    | root => simp at hK
    | app hi he hm hp =>
      obtain ⟨rfl, h2⟩ := List.append_inj' hK rfl
      simp only [List.cons.injEq, Segment.application.injEq, and_true] at h2
      subst h2
      exact ⟨_, _, _, _, hi, he, hm, hp, rfl⟩
    | row =>
      have := congrArg List.getLast? hK
      simp at this
  · rintro ⟨I, rs0, l, e, hi, he, hm, hp, rfl⟩
    exact .app hi he hm hp

/-- The instance at a row of the instance at a key: a ready element of the list of the member. -/
theorem ainst_row (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake) {P : Key} {l k : Nat}
    {J : Instance} {rs : List Place} :
    AInstanceAt w (P ++ [.label l, .position k]) J rs ↔
      ∃ I rs0 D m, AInstanceAt w P I rs0 ∧
        w.ctx.prog.definitions[I.definition]? = some D ∧ D.member l = some m ∧ w.RowsRead I l m ∧
        ElemFrom w ⟨I.frame l, m.expr⟩ (.ready (.inst J)) ∧
        J.path = P ++ [.label l, .position k] ∧ rs = rs0 ++ [⟨I.frame l, m.expr⟩] := by
  constructor
  · intro h
    generalize hK : P ++ [Segment.label l, .position k] = K at h
    cases h with
    | root => simp at hK
    | app =>
      have := congrArg List.getLast? hK
      simp at this
    | row hi hD hmm hr ht hf hp =>
      obtain ⟨rfl, h2⟩ := List.append_inj' hK rfl
      simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨-, d, -, -, rfl⟩ := row_ready hP hI hi (ainst_site hP hI hi) hD hmm hr ht hf hp
      exact ⟨_, _, _, _, hi, hD, hmm, hr, ht, hp, by simp [Thunk.reads]⟩
  · rintro ⟨I, rs0, D, m, hi, hD, hmm, hr, ht, hp, rfl⟩
    have := AInstanceAt.row hi hD hmm hr ht ForceOut.ready hp
    simpa [Thunk.reads] using this

/-- No instance is at a key that ends with a label. -/
theorem ainst_label {P : Key} {l : Nat} {J : Instance} {rs : List Place} :
    ¬ AInstanceAt w (P ++ [.label l]) J rs := by
  intro h
  generalize hK : P ++ [Segment.label l] = K at h
  cases h with
  | root => simp at hK
  | app | row =>
    have := congrArg List.getLast? hK
    simp at this

/-- No instance is at a key that ends with a position after no label. -/
theorem ainst_position {P : Key} {j : Nat} (hP : ∀ q l, P ≠ q ++ [.label l]) {J : Instance}
    {rs : List Place} : ¬ AInstanceAt w (P ++ [.position j]) J rs := by
  intro h
  generalize hK : P ++ [Segment.position j] = K at h
  cases h with
  | root => simp at hK
  | app =>
    have := congrArg List.getLast? hK
    simp at this
  | @row p i r l k D m t rs hi hD hmm hr ht hf hp =>
    rw [show p ++ [Segment.label l, Segment.position k] =
      (p ++ [Segment.label l]) ++ [Segment.position k] by simp] at hK
    exact hP _ _ (List.append_inj' hK rfl).1

/-! ## The lists on the way -/

theorem listsOnWay_nil {ρ : Place} : ¬ ListsOnWay w [] ρ := by
  rintro ⟨q, l, j, rest, -, -, -, -, h, -⟩
  simp at h

/-- A part that ends no row adds no list to the way. -/
theorem listsOnWay_snoc {P : Key} {s : Segment} (hs : ∀ q l j, P ++ [s] ≠ q ++ [.label l, .position j])
    {ρ : Place} : ListsOnWay w (P ++ [s]) ρ ↔ ListsOnWay w P ρ := by
  constructor
  · rintro ⟨q, l, j, rest, i, rs, D, m, h, hx⟩
    rcases List.eq_nil_or_concat rest with rfl | ⟨rest0, x, rfl⟩
    · exact (hs q l j (by simpa using h)).elim
    · rw [List.concat_eq_append, ← List.append_assoc] at h
      exact ⟨q, l, j, rest0, i, rs, D, m, (List.append_inj' h rfl).1, hx⟩
  · rintro ⟨q, l, j, rest, i, rs, D, m, rfl, hx⟩
    exact ⟨q, l, j, rest ++ [s], i, rs, D, m, by simp, hx⟩

/-- A row adds the list of its member to the way, with the places on the way to its instance. -/
theorem listsOnWay_row {P : Key} {l j : Nat} {ρ : Place} :
    ListsOnWay w (P ++ [.label l, .position j]) ρ ↔ ListsOnWay w P ρ ∨
      ∃ i rs D m, AInstanceAt w P i rs ∧ w.ctx.prog.definitions[i.definition]? = some D ∧
        D.member l = some m ∧ w.RowsRead i l m ∧ ρ ∈ rs ++ [⟨i.frame l, m.expr⟩] := by
  constructor
  · rintro ⟨q, l', j', rest, i, rs, D, m, h, hx⟩
    rcases List.eq_nil_or_concat rest with rfl | ⟨rest0, x, rfl⟩
    · rw [List.append_nil] at h
      obtain ⟨rfl, h2⟩ := List.append_inj' h rfl
      simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact Or.inr ⟨i, rs, D, m, hx⟩
    · left
      rw [List.concat_eq_append, ← List.append_assoc, show P ++ [Segment.label l, .position j] =
        (P ++ [.label l]) ++ [.position j] by simp] at h
      have h1 := (List.append_inj' h rfl).1
      rcases List.eq_nil_or_concat rest0 with rfl | ⟨rest1, y, rfl⟩
      · have := congrArg List.getLast? h1
        simp at this
      · rw [List.concat_eq_append, ← List.append_assoc] at h1
        exact ⟨q, l', j', rest1, i, rs, D, m, (List.append_inj' h1 rfl).1, hx⟩
  · rintro (⟨q, l', j', rest, i, rs, D, m, rfl, hx⟩ | ⟨i, rs, D, m, hx⟩)
    · exact ⟨q, l', j', rest ++ [.label l, .position j], i, rs, D, m, by simp, hx⟩
    · exact ⟨P, l, j, [], i, rs, D, m, by simp, hx⟩

/-! ## What reading a unit reads -/

/-- **What reading a unit at a key reads** (`UnitReads`): the places on the way to the instance at
the key and the size there, and the lists of rows on the way. -/
theorem unitReads_iff (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake)
    {f : Key × Nat × Nat × Int} {ρ : Place} :
    (∃ rs, UnitReads w f rs ∧ ρ ∈ rs) ↔
      (∃ i rs, AInstanceAt w f.1 i rs ∧ (ρ ∈ rs ∨ ρ = ⟨i.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩)) ∨
        ListsOnWay w f.1 ρ := by
  constructor
  · rintro ⟨rs, h, hρ⟩
    cases h with
    | size hκ hi =>
      have := (matches_iff_eq (ainst_no_zero hP hI hi)).mp hκ
      rw [← this] at hi
      exact Or.inl ⟨_, _, hi, by simpa using hρ⟩
    | list hq hκ hi hD hm hr =>
      have := (matches_iff_eq (ainst_no_zero hP hI hi)).mp hκ
      rw [← this] at hi
      exact Or.inr ⟨_, _, _, _, _, _, _, _, hq, hi, hD, hm, hr, hρ⟩
  · rintro (⟨i, rs, hi, hρ⟩ | ⟨q, l, j, rest, i, rs, D, m, hq, hi, hD, hm, hr, hρ⟩)
    · exact ⟨_, .size (ainst_matches hP hI hi) hi, by simpa using hρ⟩
    · exact ⟨_, .list hq (ainst_matches hP hI hi) hi hD hm hr, hρ⟩

end Lemma.Link.Walk
