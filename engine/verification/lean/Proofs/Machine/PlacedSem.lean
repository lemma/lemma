module
public import Proofs.Machine.Claimed
public import Proofs.Machine.Order
public import Proofs.PlacedLaw
public import Proofs.Machine.Found

/-! What `placed_from` gives from a place (`PlacedStep`): the places its
rule may read (`MayRead`), the places its value gives as a swept value (`FoundBy`) and the sizes of
the units of the instances inside its value (`SizedBy`); the places of the request as the closure of
the root places under it; and what the runs from a place keep. -/

@[expose] public section

namespace Lemma.Ir

/-- The places of the size of each unit of the tables of each instance inside a value. -/
def SizedBy (c : Ctx) (v : Value) (π : Place) : Prop :=
  ∃ (j : Instance) (D : Definition) (t : Table) (r : UnitRow), Inside v (.inst j) ∧
    c.prog.definitions[j.definition]? = some D ∧ t ∈ D.tables ∧ r ∈ t.rows ∧
    π = ⟨j.sizeFrame, .sizeOf t.measure r.name⟩

/-- The places that `placed_from` gives from a place, by the outcomes of an answer. -/
def PlacedStep (c : Ctx) (es : List Entry) (π π' : Place) : Prop :=
  MayRead c (Memo.ofEntries es) π π' ∨
    ∃ w, Memo.ofEntries es π = some (.val w) ∧ (FoundBy c w π' ∨ SizedBy c w π')

/-- A place has an entry exactly when the memo of the entries has an outcome for it. -/
theorem hasEntry_iff {es : List Entry} {π : Place} :
    HasEntry es π ↔ ∃ o, Memo.ofEntries es π = some o := by
  constructor
  · rintro ⟨e, he, hp⟩
    by_contra hno
    push Not at hno
    have h0 : Memo.ofEntries es π = none := Option.eq_none_iff_forall_ne_some.mpr hno
    unfold Memo.ofEntries at h0
    simp only [Option.map_eq_none_iff, List.find?_eq_none] at h0
    have := h0 e he
    simp [hp] at this
  · rintro ⟨o, ho⟩
    unfold Memo.ofEntries at ho
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.mp ho
    exact ⟨a, List.mem_of_find?_eq_some ha, by simpa using List.find?_some ha⟩

variable {c : Ctx}

mutual

/-- A place of `PlacedIn` stays one in an answer whose memo holds the outcomes of the memo. -/
theorem PlacedIn.mono {es es' : List Entry}
    (hM : ∀ π o, Memo.ofEntries es π = some o → Memo.ofEntries es' π = some o) {π : Place}
    (h : PlacedIn c es π) : PlacedIn c es' π :=
  match π, h with
  | _, .root hr => .root hr
  | _, .read hπ he hr =>
    have ⟨o, ho⟩ := hasEntry_iff.mp he
    .read (PlacedIn.mono hM hπ) (hasEntry_iff.mpr ⟨o, hM _ _ ho⟩) (hr.mono hM)
  | _, .list hπ hv ht he => .list (PlacedIn.mono hM hπ) (hM _ _ hv) ht he
  | _, .inst hv hj hD hm => .inst (PlacedInValue.mono hM hv) hj hD hm
  | _, .size hv hj hD ht hr => .size (PlacedInValue.mono hM hv) hj hD ht hr

theorem PlacedInValue.mono {es es' : List Entry}
    (hM : ∀ π o, Memo.ofEntries es π = some o → Memo.ofEntries es' π = some o) {v : Value}
    (h : PlacedInValue c es v) : PlacedInValue c es' v :=
  match v, h with
  | _, .place hπ hv => .place (PlacedIn.mono hM hπ) (hM _ _ hv)
  | _, .ready hl ht hr => .ready (PlacedInValue.mono hM hl) ht hr
  | _, .row hk hr => .row (PlacedInValue.mono hM hk) hr

end

/-- The values inside the value of a place of `PlacedIn` are values of `PlacedInValue`. -/
theorem placedInValue_of_inside {es : List Entry} {π : Place} {v w : Value}
    (hπ : PlacedIn c es π) (hv : Memo.ofEntries es π = some (.val v)) (h : Inside v w) :
    PlacedInValue c es w := by
  induction h with
  | refl => exact .place hπ hv
  | ready h ht hr ih => exact .ready ih ht hr
  | row h hr ih => exact .row ih hr

/-- What `placed_from` gives from a place of `PlacedIn` that has an entry is of `PlacedIn`. -/
theorem placedIn_of_step {es : List Entry} {π π' : Place} (hπ : PlacedIn c es π)
    (he : HasEntry es π) (h : PlacedStep c es π π') : PlacedIn c es π' := by
  rcases h with h | ⟨w, hw, hf | hs⟩
  · exact .read hπ he h
  · rcases hf with ⟨ts, t, e, Φ, rfl, ht, hte, rfl⟩ | ⟨j, D, m, hi, hD, hm, rfl⟩
    · exact .list hπ hw ht hte
    · exact .inst (placedInValue_of_inside hπ hw hi) rfl hD hm
  · obtain ⟨j, D, t, r, hi, hD, ht, hr, rfl⟩ := hs
    exact .size (placedInValue_of_inside hπ hw hi) rfl hD ht hr

/-- What `placed_from` gives from a place by the outcomes of a longer answer, it gives by the
outcomes of the answer, when the place has an entry and so does the list of a list operator. -/
theorem PlacedStep.antimono {es new : List Entry} (hA : IsAnswer c es) {π π' : Place}
    (he : HasEntry es π)
    (hop : ∀ l b, π.expr.bodyOp? = some (l, b) → HasEntry es ⟨π.frame, l⟩)
    (h : PlacedStep c (es ++ new) π π') : PlacedStep c es π π' := by
  have hM : ∀ ρ o, Memo.ofEntries es ρ = some o → Memo.ofEntries (es ++ new) ρ = some o :=
    fun _ _ h => ofEntries_append_some h
  rcases h with h | ⟨w, hw, hfs⟩
  · left
    cases h with
    | part hp => exact .part hp
    | @element Φ e l b v ts t j hb hl hv ht =>
      obtain ⟨o, ho⟩ := hasEntry_iff.mp (hop l b hb)
      have h1 := hM _ _ ho
      rw [hl] at h1
      rw [← Option.some.inj h1] at ho
      exact .element hb ho hv ht
    | read hs hr =>
      obtain ⟨e0, he0, hp0⟩ := he
      obtain ⟨i0, hi0⟩ := List.mem_iff_getElem?.mp he0
      have hs0 := step_full hA hi0
      rw [hp0] at hs0
      have hs0' := Step.mono_memo hM hs0
      have hag : (Memo.ofEntries (es ++ new)).Agree (Memo.ofEntries (es ++ new)) := by
        intro ρ o1 o2 h1 h2
        rw [h1] at h2
        exact Option.some.inj h2
      have hrs := (Step.det hag hs hs0').1
      exact .read hs0 (hrs ▸ hr)
  · right
    obtain ⟨o, ho⟩ := hasEntry_iff.mp he
    have h1 := hM _ _ ho
    rw [hw] at h1
    rw [← Option.some.inj h1] at ho
    exact ⟨w, ho, hfs⟩

/-- The places of `PlacedIn` are the least set that holds the root places and is closed under
`PlacedStep` from its places that have an entry. -/
theorem placed_least {es : List Entry} (hA : IsAnswer c es) {S : Place → Prop}
    (hroot : ∀ π, c.RootPlace π → S π)
    (hcl : ∀ π π', S π → HasEntry es π → PlacedStep c es π π' → S π')
    (hlist : ∀ π ts t e Φ, S π → Memo.ofEntries es π = some (.val (.list ts)) → t ∈ ts →
      t = .pending e Φ → HasEntry es π) {π : Place}
    (h : PlacedIn c es π) : S π := by
  have I : PlacedInd c es S (fun v => ∃ π w, S π ∧ HasEntry es π ∧
      Memo.ofEntries es π = some (.val w) ∧ Inside w v) :=
    { root := hroot
      part := fun Φ e p he hP hp => hcl _ _ hP he (Or.inl (.part hp))
      element := fun Φ e l b v ts t j he hP hb hl hv ht =>
        hcl _ _ hP he (Or.inl (.element hb hl hv ht))
      read := fun i e hi hP r hr =>
        hcl _ _ hP ⟨e, List.mem_of_getElem? hi, rfl⟩ (Or.inl (.read (step_full hA hi) hr))
      list := fun π ts t e Φ hP hv ht he =>
        hcl _ _ hP (hlist π ts t e Φ hP hv ht he)
          (Or.inr ⟨_, hv, Or.inl (Or.inl ⟨ts, t, e, Φ, rfl, ht, he, rfl⟩)⟩)
      value := fun π v hP hv => ⟨π, v, hP, hasEntry_iff.mpr ⟨_, hv⟩, hv, .refl⟩
      ready := fun ts t v ⟨π, w, hP, he, hw, hi⟩ ht hr => ⟨π, w, hP, he, hw, .ready hi ht hr⟩
      row := fun rows j ks ⟨π, w, hP, he, hw, hi⟩ hr => ⟨π, w, hP, he, hw, .row hi hr⟩
      inst := fun j D m ⟨π, w, hP, he, hw, hi⟩ hD hm =>
        hcl _ _ hP he (Or.inr ⟨w, hw, Or.inl (Or.inr ⟨j, D, m, hi, hD, hm, rfl⟩)⟩)
      size := fun j D t r ⟨π, w, hP, he, hw, hi⟩ hD ht hr =>
        hcl _ _ hP he (Or.inr ⟨w, hw, Or.inr ⟨j, D, t, r, hi, hD, ht, hr, rfl⟩⟩) }
  exact I.holds hA h

end Lemma.Ir

namespace Lemma.Machine

open Lemma.Ir

/-- Every entry is for a place of `PlacedIn` (of the entries), or read by a later entry. -/
def ClaimedPlaced (c : Ctx) (es : List Entry) : Prop :=
  ∀ (i : Nat) (e : Entry), es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i

theorem claimedPlaced_extend {c : Ctx} {E es0 es : List Entry} {π0 : Place}
    (hS : PlacedIn c es0 π0) (h : ClaimedPlaced c es0)
    (hdone : RunDone c E es0 es π0) : ClaimedPlaced c es := by
  obtain ⟨new, hnew⟩ := hdone.2.1
  intro i e he
  by_cases hi : i < es0.length
  · have he0 : es0[i]? = some e := by
      rw [hnew, List.getElem?_append_left hi] at he; exact he
    rcases h i e he0 with h1 | h1
    · left; rw [hnew]; exact h1.append
    · right
      rw [hnew]
      exact h1.append new
  · rcases hdone.2.2.2.2 i e he (by omega) with h1 | h1
    · left; rw [h1, hnew]; exact hS.append
    · exact Or.inr h1

end Lemma.Machine
