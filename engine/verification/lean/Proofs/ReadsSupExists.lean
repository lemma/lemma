module
public import Specification.Ir.Theorems
public import Proofs.EvidenceOfPlan
public import Proofs.PassedList
public import Proofs.TypeSound.P_ReadsSup
public import Proofs.Common

/-! Theorem 2, the answer exists: a supplied value is read.

Every request value at a key of a member has a reading (`ReadsSup`) when the memo `M` holds what the
walks to the instances that an amount names read, and the sizes of the units it names. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Strict operators are total on what they are given -/

theorem dedup_ne_nil {ss : List Source} (h : ss ≠ []) : Sources.dedup ss ≠ [] := by
  intro hd
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil ss h
  have := (Sources.mem_dedup (ss := ss) (x := x)).mpr hx
  rw [hd] at this
  simp at this

/-- Some operand has no value: there is a violation of them. -/
theorem combined_isSome {os : List Outcome} (h : ¬ os.all Outcome.IsVal = true) :
    ∃ o, Outcome.combined os = some o := by
  have hne : os.flatMap Outcome.sources ≠ [] := by
    simp only [List.all_eq_true, not_forall] at h
    obtain ⟨o, ho, hv⟩ := h
    cases o with
    | val v => simp [Outcome.IsVal] at hv
    | violation S hS =>
      intro hnil
      have := List.flatMap_eq_nil_iff.mp hnil _ ho
      simp [Outcome.sources] at this
      exact hS this
  unfold Outcome.combined violationOf
  have h1 := dedup_ne_nil hne
  split
  · next h2 => exact absurd h2 h1
  · exact ⟨_, rfl⟩

theorem all_isVal {os : List Outcome} (h : os.all Outcome.IsVal = true) :
    ∃ vs, os.mapM Outcome.value? = some vs := by
  induction os with
  | nil => exact ⟨[], rfl⟩
  | cons o os ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases o with
    | violation S hS => simp [Outcome.IsVal] at h
    | val v =>
      obtain ⟨vs, hvs⟩ := ih h.2
      exact ⟨v :: vs, by simp [List.mapM_cons, Outcome.value?, hvs]⟩

theorem strict_exists {os : List Outcome} {f : List Value → Option Outcome}
    (hf : ∀ vs, os.mapM Outcome.value? = some vs → ∃ o, f vs = some o) :
    ∃ o, strict os f = some o := by
  unfold strict
  split
  · next h =>
    obtain ⟨vs, hvs⟩ := all_isVal h
    obtain ⟨o, ho⟩ := hf vs hvs
    exact ⟨o, by simp [hvs, ho]⟩
  · next h => exact combined_isSome h

/-! ## Gets, and the sizes -/

theorem gets_exists {M : Memo} {ps : List Place} (h : ∀ p ∈ ps, ∃ o, M p = some o) :
    ∃ os, Gets M ps os := by
  induction ps with
  | nil => exact ⟨[], Gets.nil⟩
  | cons p ps ih =>
    obtain ⟨o, ho⟩ := h p (by simp)
    obtain ⟨os, hos⟩ := ih fun q hq => h q (by simp [hq])
    exact ⟨o :: os, Gets.cons ho hos⟩

theorem sizePlaces_length {names : List (Nat × Nat)} {os : List Outcome}
    (hl : os.length = names.length) (hall : ∀ o ∈ os, ∃ j, o = .val (.inst j)) :
    (sizePlaces names os).length = names.length := by
  induction names generalizing os with
  | nil => simp [sizePlaces]
  | cons nm names ih =>
    cases os with
    | nil => simp at hl
    | cons o os =>
      obtain ⟨j, rfl⟩ := hall o (by simp)
      have := ih (os := os) (by simpa using hl) (fun o ho => hall o (by simp [ho]))
      simp only [sizePlaces, List.zip_cons_cons, List.filterMap_cons] at this ⊢
      simp [this]

/-! ## The paths of an amount -/

section Paths

variable {c : Ctx} {A : Annotations} {M : Memo}

theorem pathsReadW_length {w : Outcome} {qs : List Key} {os : List Outcome} {rr : List Place}
    (h : PathsReadW c M w qs os rr) : os.length = qs.length := by
  induction h with
  | nil => rfl
  | read _ _ _ ih => simp [ih]
  | wrong _ _ ih => simp [ih]

theorem pathsReadW_vals {w : Outcome} {qs : List Key} {os : List Outcome} {rr : List Place}
    (h : PathsReadW c M w qs os rr) (hw : ∃ S h', w = .violation S h') :
    ∀ o ∈ os, (∃ j, o = .val (.inst j)) ∨ ∃ S h', o = .violation S h' := by
  induction h with
  | nil => intro o ho; simp at ho
  | read _ hp _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · cases hp with
      | inst hi hm => exact Or.inl ⟨_, rfl⟩
      | missing => exact Or.inr ⟨_, _, rfl⟩
    · exact ih o ho
  | wrong _ _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact Or.inr hw
    · exact ih o ho

end Paths

/-! ## An amount -/

theorem mapM_numOf_of_all {vs : List Value} (h : ∀ v ∈ vs, ∃ q, numOf v = some q ∧ 0 < q) :
    ∃ qs, vs.mapM numOf = some qs ∧ qs.length = vs.length ∧ ∀ q ∈ qs, 0 < q := by
  induction vs with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons v vs ih =>
    obtain ⟨q, hq, hpos⟩ := h v (by simp)
    obtain ⟨qs, hqs, hl, hp⟩ := ih fun x hx => h x (by simp [hx])
    refine ⟨q :: qs, ?_, by simp [hl], ?_⟩
    · simp [List.mapM_cons, hq, hqs]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hpos
      · exact hp x hx

theorem suppliedOut_isSome {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ}
    {exps : List Int} {dim : Dimension} {vs : List Value}
    (h : ∀ v ∈ vs, ∃ q, numOf v = some q ∧ 0 < q) (hl : vs.length = names.length) :
    ∃ o, suppliedOut c Φ names n exps dim vs = some o := by
  obtain ⟨qs, hqs, hl', hp⟩ := mapM_numOf_of_all h
  unfold suppliedOut
  rw [hqs]
  simp only [Option.bind_some]
  split
  · cases suppliedProduct n (qs.zip exps) with
    | ok p => exact ⟨_, rfl⟩
    | error e => exact ⟨_, rfl⟩
  · next hn => exact absurd ⟨by omega, hp⟩ hn

theorem mapM_value_all {os : List Outcome} {vs : List Value}
    (h : os.mapM Outcome.value? = some vs) : ∀ o ∈ os, ∃ v, o = .val v := by
  induction os generalizing vs with
  | nil => intro o ho; simp at ho
  | cons o os ih =>
    intro x hx
    cases o with
    | violation S hS => simp [Outcome.value?] at h
    | val v =>
      cases hm : os.mapM Outcome.value? with
      | none => simp [List.mapM_cons, Outcome.value?, hm] at h
      | some vs' =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨v, rfl⟩
        · exact ih hm x hx

/-! ## Every request value is read -/

theorem readsItems_exists {c : Ctx} {M : Memo} (Φ : Frame) (i : Instance) (l : Nat) (Tm : Ty)
    (e : Elem) (items : List ReqVal)
    (h : ∀ x ∈ items, ∃ rr o, ReadsSup c M Φ i l Tm (.elem e) x rr o) :
    ∃ rs os, ReadsItems c M Φ i l Tm e items rs os := by
  induction items with
  | nil => exact ⟨[], [], ReadsItems.nil⟩
  | cons x rest ih =>
    obtain ⟨rr, o, ho⟩ := h x (by simp)
    obtain ⟨rs, os, hos⟩ := ih fun y hy => h y (by simp [hy])
    exact ⟨_, _, ReadsItems.cons ho hos⟩

end Lemma.Ir
