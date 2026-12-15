module

public import Proofs.QueryAbsStepLists
public import Proofs.QueryAbsStep

/-! Part C7a of goal 5 (room_parts.md R1): `and` and `or` are a scan over their distinct operand
places (`distinct` and `lists::junction` of `astep.rs`), as `any` and `all` are over their
conditions.

- `getJunction_eraseDups`, `getJunction_of_eraseDups`: a junction over places with repeats is the
  junction over their first occurrences: the same reads and the same outcome (`SrcEq`: the same
  outcomes, and their sources first read in the same order).
- `andOr_step_iff`: the runs of `and` and `or` are those of `JOut` over the distinct places.
- `andOr_reads`: a place is read exactly at the positions below `junctionReads`.
- `andOr_outcomes`: the five clauses of `junction_outcomes` for `and` and `or`. -/

@[expose] public section

namespace Lemma.Ir

namespace AbsStep

open Classical
open QueryDepthW Family Decide

variable {w : World} {b : Bool}

section AndOr

/-! ### The sources of outcomes, first read -/

/-- The step of `Sources.dedup`. -/
noncomputable def dstep (acc : List Source) (s : Source) : List Source :=
  if s ∈ acc then acc else acc ++ [s]

theorem dedup_eq (ss : List Source) : Sources.dedup ss = ss.foldl dstep [] := rfl

theorem dstep_fold_id : ∀ {l acc : List Source}, (∀ s ∈ l, s ∈ acc) → l.foldl dstep acc = acc
  | [], _, _ => rfl
  | s :: l, acc, h => by
    rw [List.foldl_cons]
    have : dstep acc s = acc := by simp [dstep, h s List.mem_cons_self]
    rw [this]
    exact dstep_fold_id fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem mem_dstep_fold {l acc : List Source} {x : Source} (h : x ∈ acc) : x ∈ l.foldl dstep acc :=
  (Sources.mem_foldl_dedup l acc x).mpr (Or.inl h)

theorem mem_dstep_fold_self {l acc : List Source} {x : Source} (h : x ∈ l) :
    x ∈ l.foldl dstep acc :=
  (Sources.mem_foldl_dedup l acc x).mpr (Or.inr h)

/-- `l'` is `l` with some elements equal to `o` dropped. -/
inductive DropSome (o : Outcome) : List Outcome → List Outcome → Prop where
  | nil : DropSome o [] []
  | keep {l' l : List Outcome} (x : Outcome) (h : DropSome o l' l) : DropSome o (x :: l') (x :: l)
  | drop {l' l : List Outcome} (h : DropSome o l' l) : DropSome o l' (o :: l)

theorem dropSome_mem {o : Outcome} {l' l : List Outcome} (h : DropSome o l' l) (x : Outcome) :
    (x ∈ l' → x ∈ l) ∧ (x ∈ l → x = o ∨ x ∈ l') := by
  induction h with
  | nil => simp
  | keep y _ ih =>
    simp only [List.mem_cons]
    exact ⟨fun h => h.imp id ih.1, fun h => h.elim (fun h => Or.inr (Or.inl h))
      fun h => (ih.2 h).imp id Or.inr⟩
  | drop _ ih =>
    simp only [List.mem_cons]
    exact ⟨fun h => Or.inr (ih.1 h), fun h => h.elim Or.inl ih.2⟩

theorem dropSome_fold {o : Outcome} {l' l : List Outcome} (h : DropSome o l' l) :
    ∀ acc : List Source, (∀ s ∈ o.sources, s ∈ acc) →
      (l'.flatMap Outcome.sources).foldl dstep acc = (l.flatMap Outcome.sources).foldl dstep acc := by
  induction h with
  | nil => intro _ _; rfl
  | keep x _ ih =>
    intro acc hacc
    simp only [List.flatMap_cons, List.foldl_append]
    exact ih _ fun s hs => mem_dstep_fold (hacc s hs)
  | drop _ ih =>
    intro acc hacc
    simp only [List.flatMap_cons, List.foldl_append]
    rw [dstep_fold_id hacc]
    exact ih acc hacc

/-- Two lists of outcomes with the same outcomes whose sources are first read in the same order,
whatever was read before: a junction cannot tell them apart. -/
def SrcEq (os os' : List Outcome) : Prop :=
  (∀ x, x ∈ os ↔ x ∈ os') ∧
    ∀ acc, (os.flatMap Outcome.sources).foldl dstep acc = (os'.flatMap Outcome.sources).foldl dstep acc

theorem srcEq_refl (os : List Outcome) : SrcEq os os := ⟨fun _ => Iff.rfl, fun _ => rfl⟩

theorem SrcEq.trans {a b c : List Outcome} (h₁ : SrcEq a b) (h₂ : SrcEq b c) : SrcEq a c :=
  ⟨fun x => (h₁.1 x).trans (h₂.1 x), fun acc => (h₁.2 acc).trans (h₂.2 acc)⟩

theorem SrcEq.cons {a b : List Outcome} (x : Outcome) (h : SrcEq a b) : SrcEq (x :: a) (x :: b) := by
  refine ⟨fun y => by simp only [List.mem_cons, h.1 y], fun acc => ?_⟩
  simp only [List.flatMap_cons, List.foldl_append]
  exact h.2 _

theorem srcEq_drop {o : Outcome} {l' l : List Outcome} (h : DropSome o l' l) :
    SrcEq (o :: l) (o :: l') := by
  refine ⟨fun x => ?_, fun acc => ?_⟩
  · simp only [List.mem_cons]
    have := dropSome_mem h x
    constructor
    · rintro (h1 | h1)
      · exact Or.inl h1
      · exact this.2 h1
    · rintro (h1 | h1)
      · exact Or.inl h1
      · exact Or.inr (this.1 h1)
  · simp only [List.flatMap_cons, List.foldl_append]
    exact (dropSome_fold h _ fun s hs => mem_dstep_fold_self hs).symm

theorem junction_srcEq {os os' : List Outcome} (h : SrcEq os os') : junction b os = junction b os' := by
  have hany : os.any (Outcome.IsBool b) = os'.any (Outcome.IsBool b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact ⟨fun ⟨x, hx, hp⟩ => ⟨x, (h.1 x).mp hx, hp⟩, fun ⟨x, hx, hp⟩ => ⟨x, (h.1 x).mpr hx, hp⟩⟩
  have hall : os.all Outcome.IsVal = os'.all Outcome.IsVal := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun hp x hx => hp x ((h.1 x).mpr hx), fun hp x hx => hp x ((h.1 x).mp hx)⟩
  unfold junction Outcome.combined
  rw [hany, hall, dedup_eq, dedup_eq, h.2 []]

/-! ### Junctions over repeated places -/

theorem gj_filter {M : Memo} {π : Place} {o : Outcome} (hπ : M π = some o)
    (hb : o.IsBool b = false) {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) :
    ∃ rs2 os2, GetJunction M b (ps.filter fun r => !r == π) rs2 os2 ∧
      (∀ r, r ∈ rs2 ↔ r ∈ rs ∧ r ≠ π) ∧ DropSome o os2 os := by
  induction h with
  | nil => exact ⟨[], [], .nil, by simp, .nil⟩
  | @hit ρ ps x hx hd =>
    have hne : ρ ≠ π := by
      rintro rfl
      rw [hπ] at hx
      cases hx
      rw [hb] at hd
      cases hd
    refine ⟨[ρ], [x], ?_, fun r => ?_, .keep x .nil⟩
    · rw [List.filter_cons, ite_eq_left (by simpa using hne)]
      exact .hit hx hd
    · simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, hne⟩
      · exact fun h => h.1
  | @next ρ ps rs x os hx hd _ ih =>
    obtain ⟨rs2, os2, hj, hm, hD⟩ := ih
    by_cases hne : ρ = π
    · subst hne
      rw [hπ] at hx
      cases hx
      refine ⟨rs2, os2, ?_, fun r => ?_, .drop hD⟩
      · simpa [List.filter_cons] using hj
      · rw [hm r, List.mem_cons]
        constructor
        · exact fun h => ⟨Or.inr h.1, h.2⟩
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd h1 h2
          · exact ⟨h1, h2⟩
    · refine ⟨ρ :: rs2, x :: os2, ?_, fun r => ?_, .keep x hD⟩
      · rw [List.filter_cons, ite_eq_left (by simpa using hne)]
        exact .next hx hd hj
      · rw [List.mem_cons, List.mem_cons, hm r]
        constructor
        · rintro (rfl | h1)
          · exact ⟨Or.inl rfl, hne⟩
          · exact ⟨Or.inr h1.1, h1.2⟩
        · rintro ⟨h1 | h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h1, h2⟩

theorem gj_unfilter {M : Memo} {π : Place} {o : Outcome} (hπ : M π = some o)
    (hb : o.IsBool b = false) : ∀ {ps rs2 : List Place} {os2 : List Outcome},
    GetJunction M b (ps.filter fun r => !r == π) rs2 os2 →
    ∃ rs os, GetJunction M b ps rs os ∧ (∀ r ∈ rs, r ∈ rs2 ∨ r = π) ∧ (∀ r ∈ rs2, r ∈ rs) ∧
      DropSome o os2 os
  | [], _, _, h => by
    cases h
    exact ⟨[], [], .nil, by simp, by simp, .nil⟩
  | x :: ps, rs2, os2, h => by
    by_cases hne : x = π
    · subst hne
      have h' : GetJunction M b (ps.filter fun r => !r == x) rs2 os2 := by
        simpa [List.filter_cons] using h
      obtain ⟨rs, os, hj, h1, h2, hD⟩ := gj_unfilter hπ hb h'
      refine ⟨x :: rs, o :: os, .next hπ hb hj, fun r hr => ?_, fun r hr => List.mem_cons_of_mem _ (h2 r hr),
        .drop hD⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inr rfl
      · exact h1 r hr
    · have h' : GetJunction M b (x :: ps.filter fun r => !r == π) rs2 os2 := by
        simpa [List.filter_cons, hne] using h
      cases h' with
      | hit hx hd =>
        exact ⟨[x], [_], .hit hx hd, fun r hr => Or.inl hr, fun r hr => hr, .keep _ .nil⟩
      | next hx hd hr =>
        obtain ⟨rs, os, hj, h1, h2, hD⟩ := gj_unfilter hπ hb hr
        refine ⟨x :: rs, _ :: os, .next hx hd hj, fun r hr' => ?_, fun r hr' => ?_, .keep _ hD⟩
        · rcases List.mem_cons.mp hr' with rfl | hr'
          · exact Or.inl List.mem_cons_self
          · exact (h1 r hr').imp (List.mem_cons_of_mem _) id
        · rcases List.mem_cons.mp hr' with rfl | hr'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h2 r hr')

/-- A junction over places with repeats is the junction over their first occurrences. -/
theorem getJunction_eraseDups {M : Memo} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) :
    ∃ rs' os', GetJunction M b ps.eraseDups rs' os' ∧ (∀ r, r ∈ rs ↔ r ∈ rs') ∧ SrcEq os os' := by
  suffices key : ∀ n (ps rs : List Place) (os : List Outcome), ps.length ≤ n →
      GetJunction M b ps rs os →
      ∃ rs' os', GetJunction M b ps.eraseDups rs' os' ∧ (∀ r, r ∈ rs ↔ r ∈ rs') ∧ SrcEq os os' from
    key _ ps rs os le_rfl h
  intro n
  induction n with
  | zero =>
    intro ps rs os hl h
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases h
    exact ⟨[], [], .nil, fun _ => Iff.rfl, srcEq_refl _⟩
  | succ n ih =>
    intro ps rs os hl h
    cases h with
    | nil => exact ⟨[], [], .nil, fun _ => Iff.rfl, srcEq_refl _⟩
    | @hit π ps o hx hd =>
      rw [List.eraseDups_cons]
      exact ⟨[π], [o], .hit hx hd, fun _ => Iff.rfl, srcEq_refl _⟩
    | @next π ps rs1 o os1 hx hd hr =>
      rw [List.eraseDups_cons]
      obtain ⟨rs2, os2, hj2, hm2, hD⟩ := gj_filter hx hd hr
      obtain ⟨rs3, os3, hj3, hm3, hS⟩ := ih _ _ _
        (by have := List.length_filter_le (fun r => !r == π) ps; simp at hl; omega) hj2
      refine ⟨π :: rs3, o :: os3, .next hx hd hj3, fun r => ?_, (srcEq_drop hD).trans (hS.cons o)⟩
      rw [List.mem_cons, List.mem_cons, ← hm3, hm2]
      by_cases hr' : r = π
      · simp [hr']
      · simp [hr']

/-- The converse: a junction over the first occurrences is one over the places with repeats. -/
theorem getJunction_of_eraseDups {M : Memo} {ps rs' : List Place} {os' : List Outcome}
    (h : GetJunction M b ps.eraseDups rs' os') :
    ∃ rs os, GetJunction M b ps rs os ∧ (∀ r, r ∈ rs ↔ r ∈ rs') ∧ SrcEq os os' := by
  suffices key : ∀ n (ps rs' : List Place) (os' : List Outcome), ps.length ≤ n →
      GetJunction M b ps.eraseDups rs' os' →
      ∃ rs os, GetJunction M b ps rs os ∧ (∀ r, r ∈ rs ↔ r ∈ rs') ∧ SrcEq os os' from
    key _ ps rs' os' le_rfl h
  intro n
  induction n with
  | zero =>
    intro ps rs' os' hl h
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases h
    exact ⟨[], [], .nil, fun _ => Iff.rfl, srcEq_refl _⟩
  | succ n ih =>
    intro ps rs' os' hl h
    cases ps with
    | nil =>
      cases h
      exact ⟨[], [], .nil, fun _ => Iff.rfl, srcEq_refl _⟩
    | cons π ps =>
      rw [List.eraseDups_cons] at h
      cases h with
      | hit hx hd => exact ⟨[π], [_], .hit hx hd, fun _ => Iff.rfl, srcEq_refl _⟩
      | @next _ _ rs3 o os3 hx hd hr =>
        obtain ⟨rs2, os2, hj2, hm2, hS⟩ := ih _ _ _
          (by have := List.length_filter_le (fun r => !r == π) ps; simp at hl; omega) hr
        obtain ⟨rs1, os1, hj1, h1, h2, hD⟩ := gj_unfilter hx hd hj2
        refine ⟨π :: rs1, o :: os1, .next hx hd hj1, fun r => ?_,
          (srcEq_drop hD).trans (hS.cons o)⟩
        rw [List.mem_cons, List.mem_cons, ← hm2]
        constructor
        · rintro (h' | h')
          · exact Or.inl h'
          · exact (h1 r h').elim Or.inr Or.inl
        · rintro (h' | h')
          · exact Or.inl h'
          · exact Or.inr (h2 r h')

theorem nodup_eraseDups : ∀ (ps : List Place), ps.eraseDups.Nodup := by
  intro ps
  suffices key : ∀ n (ps : List Place), ps.length ≤ n → ps.eraseDups.Nodup from key _ ps le_rfl
  intro n
  induction n with
  | zero =>
    intro ps hl
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [List.eraseDups]
  | succ n ih =>
    intro ps hl
    cases ps with
    | nil => simp [List.eraseDups]
    | cons π ps =>
      rw [List.eraseDups_cons]
      refine List.nodup_cons.mpr ⟨fun h => ?_, ih _ ?_⟩
      · rw [List.mem_eraseDups, List.mem_filter] at h
        simp at h
      · have := List.length_filter_le (fun r => !r == π) ps
        simp at hl
        omega

theorem valid_of_mem {M : Memo} {rs rs' : List Place} (h : ∀ r, r ∈ rs ↔ r ∈ rs')
    (hv : Valid w M rs) : Valid w M rs' :=
  fun r hr o hM => hv r ((h r).mpr hr) o hM

/-! ### `and` and `or` -/

/-- The distinct places of the operands of `and` and `or`, in the order of first occurrence (Rust
`distinct(&places_of(..))`). -/
noncomputable def andOrPlaces (Φ : Frame) (es : List Expr) : List Place :=
  (es.map fun e => (⟨Φ, e⟩ : Place)).eraseDups

/-- The runs of `and` (absorbing `false`) and `or` (absorbing `true`) are the runs of the junction
over the distinct places of their operands. -/
theorem andOr_step_iff {Φ : Frame} {x : Expr} {es : List Expr}
    (hx : (x = .and es ∧ b = false) ∨ (x = .or es ∧ b = true)) (o : Outcome) :
    (∃ M rs, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) ↔ JOut w b (andOrPlaces Φ es) o := by
  constructor
  · rintro ⟨M, rs, hA, hV⟩
    have run : ∃ os, GetJunction M b (es.map fun e => (⟨Φ, e⟩ : Place)) rs os ∧
        junction b os = some o := by
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hA with
        | step hs _ _ _ =>
          cases hs with
          | and hj ho => exact ⟨_, hj, ho⟩
        | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
      · cases hA with
        | step hs _ _ _ =>
          cases hs with
          | or hj ho => exact ⟨_, hj, ho⟩
        | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
    obtain ⟨os, hj, ho⟩ := run
    obtain ⟨rs', os', hj', hm, hS⟩ := getJunction_eraseDups hj
    exact ⟨M, rs', os', hj', valid_of_mem hm hV, by rw [← junction_srcEq hS]; exact ho⟩
  · rintro ⟨M, rs', os', hj', hV, ho⟩
    obtain ⟨rs, os, hj, hm, hS⟩ := getJunction_of_eraseDups hj'
    have ho' : junction b os = some o := by rw [junction_srcEq hS]; exact ho
    refine ⟨M, rs, ?_, valid_of_mem (fun r => (hm r).symm) hV⟩
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact AStep.step (Step.and hj ho') (not_element_of (by intro k h; cases h)) (no_bodyOp rfl)
        (junction_depth ho' _)
    · exact AStep.step (Step.or hj ho') (not_element_of (by intro k h; cases h)) (no_bodyOp rfl)
        (junction_depth ho' _)

/-- The reads of `and` and `or`: a place is read exactly at the positions below `junctionReads`
of the distinct places. -/
theorem andOr_reads {Φ : Frame} {x : Expr} {es : List Expr}
    (hx : (x = .and es ∧ b = false) ∨ (x = .or es ∧ b = true)) {ars : List ARec}
    (hr : List.Forall₂ (ARec.Rep w) (andOrPlaces Φ es) ars) (ρ : Place) :
    (∃ M rs o, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      ∃ k, k < junctionReads b (ars.map (·.rep)) ∧ (andOrPlaces Φ es)[k]? = some ρ := by
  unfold andOrPlaces at hr ⊢
  have hR := junctionReads_iff (w := w) b (nodup_eraseDups _) hr
  constructor
  · rintro ⟨M, rs, o, hA, hV, hρ⟩
    have run : ∃ os, GetJunction M b (es.map fun e => (⟨Φ, e⟩ : Place)) rs os := by
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hA with
        | step hs _ _ _ =>
          cases hs with
          | and hj _ => exact ⟨_, hj⟩
        | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
      · cases hA with
        | step hs _ _ _ =>
          cases hs with
          | or hj _ => exact ⟨_, hj⟩
        | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
    obtain ⟨os, hj⟩ := run
    obtain ⟨rs2, os2, hj2, hm2, -⟩ := getJunction_eraseDups hj
    have hρ2 : ρ ∈ rs2 := (hm2 ρ).mp hρ
    have hin : ρ ∈ andOrPlaces Φ es := gj_sub hj2 ρ hρ2
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hin
    exact ⟨k, (hR k).mpr ⟨M, rs2, os2, ρ, hj2, valid_of_mem hm2 hV, hk, hρ2⟩, hk⟩
  · rintro ⟨k, hk, hkρ⟩
    obtain ⟨M, rs', os', ρ', hj', hV', hk', hm'⟩ := (hR k).mp hk
    rw [hkρ] at hk'
    cases hk'
    obtain ⟨o, ho, -⟩ := junction_some b os'
    obtain ⟨rs1, os1, hj1, hm1, hS⟩ := getJunction_of_eraseDups hj'
    have ho1 : junction b os1 = some o := by rw [junction_srcEq hS]; exact ho
    refine ⟨M, rs1, o, ?_, valid_of_mem (fun r => (hm1 r).symm) hV', (hm1 ρ).mpr hm'⟩
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact AStep.step (Step.and hj1 ho1) (not_element_of (by intro k h; cases h)) (no_bodyOp rfl)
        (junction_depth ho1 _)
    · exact AStep.step (Step.or hj1 ho1) (not_element_of (by intro k h; cases h)) (no_bodyOp rfl)
        (junction_depth ho1 _)

/-- **`and` and `or` over their distinct operand places** (`lists::junction` with no list), with
exact records of the places: the five clauses of `junction_outcomes`. -/
theorem andOr_outcomes {Φ : Frame} {x : Expr} {es : List Expr}
    (hx : (x = .and es ∧ b = false) ∨ (x = .or es ∧ b = true)) {ars : List ARec}
    (hr : List.Forall₂ (ARec.Rep w) (andOrPlaces Φ es) ars) :
    ((∃ M rs, AStep w M ⟨Φ, x⟩ rs (.val (.bool b)) ∧ Valid w M rs) ↔
      ∃ k a, k < junctionReads b (ars.map (·.rep)) ∧ ars[k]? = some a ∧ a.rep.mayBool b = true) ∧
    ((∃ o, (∃ M rs, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) ∧ o.HasPresent) ↔
      (∀ a ∈ ars, a.rep.mayNot b = true) ∧ ∃ a ∈ ars, ∃ p, a.rep = .top p) ∧
    ((∃ o, (∃ M rs, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) ∧ o.NoValue) ↔
      (∀ a ∈ ars, a.rep.mayNot b = true) ∧ ∃ a ∈ ars, a.rep.mayViolation = true) ∧
    ((∀ a ∈ ars, ∀ p, a.rep ≠ .top p) →
      ((∃ M rs, AStep w M ⟨Φ, x⟩ rs (.val (.bool (!b))) ∧ Valid w M rs) ↔
        ∀ a ∈ ars, otherValue b a.rep = true)) ∧
    ∀ v', (∃ M rs, AStep w M ⟨Φ, x⟩ rs (.val v') ∧ Valid w M rs) → ∃ b', v' = .bool b' := by
  have hS := andOr_step_iff (w := w) (Φ := Φ) hx
  have hnd := nodup_eraseDups (es.map fun e => (⟨Φ, e⟩ : Place))
  have hnot : ∀ ps : List Place, List.Forall₂ (ARec.Rep w) ps ars →
      ((∀ ρ ∈ ps, ∃ x, MayOut w ρ x ∧ x.IsBool b = false) ↔ ∀ a ∈ ars, a.rep.mayNot b = true) :=
    fun _ h => f2_forall (P := fun ρ => ∃ x, MayOut w ρ x ∧ x.IsBool b = false)
      (Q := fun a => a.rep.mayNot b = true) (fun _ _ hρ => (rep_mayNot hρ b).symm) h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hS]
    exact hit_iff b hnd hr
  · simp only [hS]
    rw [violation_iff (b := b) Outcome.HasPresent (fun os o ho => ⟨fun ⟨s, hs, hp⟩ => by
        obtain ⟨y, hy, hsy⟩ := (combined_src ho).mp hs
        exact ⟨y, hy, s, hsy, hp⟩, fun ⟨y, hy, s, hsy, hp⟩ => ⟨s, (combined_src ho).mpr ⟨y, hy, hsy⟩, hp⟩⟩)
      (fun _ h => present_noValue h), hnot _ hr]
    rw [f2_exists (P := fun ρ => ∃ x, MayOut w ρ x ∧ x.HasPresent)
      (Q := fun a => ∃ p, a.rep = .top p) (fun ρ a hρ => (hρ.top).symm) hr]
  · simp only [hS]
    rw [violation_iff (b := b) Outcome.NoValue (fun os o ho =>
        ⟨fun _ => (combined_noValue ho).2, fun _ => (combined_noValue ho).1⟩) (fun _ h => h),
      hnot _ hr, f2_exists (P := fun ρ => ∃ x, MayOut w ρ x ∧ x.NoValue)
        (Q := fun a => a.rep.mayViolation = true) (fun ρ a hρ => (rep_mayViolation hρ).symm) hr]
  · intro hnt
    rw [hS, other_iff]
    exact f2_forall (fun ρ a hρ => (rep_otherValue hρ.1 hρ.2 b).symm)
      (f2_with hr (fun a ha p => hnt a ha p))
  · intro v' h
    obtain ⟨M, rs, os, -, -, ho⟩ := (hS _).mp h
    exact junction_val ho

end AndOr

end AbsStep

end Lemma.Ir
