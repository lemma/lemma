module
public import Proofs.Veto
public import Proofs.PassedTidy
public import Proofs.QuerySimBasic
public import Proofs.StabilityTotal

/-! Inspecting a memoised outcome under extension and in an abstract world.
A representative may have more missing sources than the outcome it represents. -/

@[expose] public section

namespace Lemma.Ir

/-- Boolean negation deduplicates violations like every strict operation.
For an answer the list is already duplicate-free, so the entire outcome is preserved. -/
theorem Outcome.inspectVeto_not (c : Ctx) (Φ : Frame) {o : Outcome} (tidy : o.Tidy) :
    strict [o.inspectVeto] (primOut c Φ .not) =
      some (match o.vetoStatus with | some b => .val (.bool (!b)) | none => o) := by
  cases h : o.vetoStatus with
  | some b =>
    rw [inspectVeto_bool.mpr h]
    rfl
  | none =>
    rw [inspectVeto_unresolved (o.hasPresent_iff_not_allFinal.mp (vetoStatus_none.mp h))]
    cases o with
    | val v => cases h
    | violation ss ne =>
      have hd : Sources.dedup ss = ss := Sources.dedup_of_nodup tidy
      simp [strict, IsVal, combined, sources, hd, violationOf, ne]

/-- The contexts and frames used for the two negations may differ.
Only the Boolean decision or the unchanged pending violation determines the result. -/
theorem Ob.inspectVeto_not {o o' r r' : Outcome} {c c' : Ctx} {Φ Φ' : Frame}
    (h : Ob o o') (tidy : o.Tidy) (tidy' : o'.Tidy)
    (first : strict [o.inspectVeto] (primOut c Φ .not) = some r)
    (later : strict [o'.inspectVeto] (primOut c' Φ' .not) = some r') : Ob r r' := by
  rw [Outcome.inspectVeto_not c Φ tidy, Option.some.injEq] at first
  rw [Outcome.inspectVeto_not c' Φ' tidy', Option.some.injEq] at later
  subst r r'
  apply Ob.of_eq
  intro final
  have eq : o' = o := by
    apply h.2
    cases decision : o.vetoStatus with
    | none => simpa [decision] using final
    | some b => exact o.vetoStatus_decided.mp ⟨b, decision⟩
  rw [eq]

/-- With the comparison in the memo, the guard reads only the selected
branch. On a missing source it reads neither branch and returns the
original violation, even if an unselected answer is already cached. -/
theorem Step.choose_inspection {c : Ctx} {M : Memo} {Φ : Frame}
    {test primary secondary : Expr} {ty : Ty} {o result : Outcome} {reads : List Place}
    (guarded : M ⟨Φ, test⟩ = some o.inspectVeto) :
    Step c M ⟨Φ, .choose primary [(test, secondary)] ty⟩ reads result ↔
      match o.vetoStatus with
      | none => reads = [⟨Φ, test⟩] ∧ result = o
      | some b =>
        let chosen := if b then secondary else primary
        reads = [⟨Φ, test⟩, ⟨Φ, chosen⟩] ∧ M ⟨Φ, chosen⟩ = some result := by
  constructor
  · intro step
    cases step with
    | choose h =>
      rw [List.reverse_singleton] at h
      cases h with
      | isTrue yes body =>
        rw [Outcome.inspectVeto_bool.mp (Option.some.inj (guarded.symm.trans yes))]
        exact ⟨rfl, body⟩
      | isFalse no rest =>
        rw [Outcome.inspectVeto_bool.mp (Option.some.inj (guarded.symm.trans no))]
        cases rest with
        | default read => exact ⟨rfl, read⟩
      | other read no =>
        have same := Option.some.inj (guarded.symm.trans read)
        cases decision : o.vetoStatus with
        | some b => exact (no (.bool b) (same.symm.trans (Outcome.inspectVeto_bool.mpr decision))).elim
        | none => exact ⟨rfl, by simpa [Outcome.inspectVeto, decision] using same.symm⟩
  · intro h
    apply Step.choose
    rw [List.reverse_singleton]
    cases decision : o.vetoStatus with
    | some b =>
      rw [decision] at h
      rw [Outcome.inspectVeto_bool.mpr decision] at guarded
      cases b
      · obtain ⟨rfl, body⟩ := h
        exact .isFalse guarded (.default body)
      · obtain ⟨rfl, body⟩ := h
        exact .isTrue guarded body
    | none =>
      rw [decision] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [Outcome.inspectVeto, decision] at guarded
      exact .other guarded (fun v eq => by rw [eq] at decision; cases decision)

/-- The same decision holds for shared places in the two sweeps. -/
theorem inspectVeto_sweep {c c' : Ctx} {A : Annotations} {es es' : List Entry}
    (setup : Setup c A) (setup' : Setup c' A) (law : SweepLaw c es)
    (law' : SweepLaw c' es') (ext : Extends c c') {e e' : Entry}
    (he : e ∈ es) (he' : e' ∈ es') (place : e.place = e'.place) :
    Ob e.outcome.inspectVeto e'.outcome.inspectVeto :=
  (stabilityOb_of_sited' c c' A es es' (framesSited setup law) setup setup'
    law.1 law.placedIn law'.1 ext e he e' he' place).inspectVeto

/-- This also holds for places outside the sweep. -/
theorem inspectVeto_total {c c' : Ctx} {A : Annotations} {es es' : List Entry}
    (setup : Setup c A) (setup' : Setup c' A) (law : TotalLaw c es)
    (law' : TotalLaw c' es') (ext : Extends c c') {e e' : Entry}
    (he : e ∈ es) (he' : e' ∈ es') (place : e.place = e'.place) :
    Ob e.outcome.inspectVeto e'.outcome.inspectVeto :=
  (Ob.of_eq (stabilityTotalExact c c' A es es' setup setup' law law' ext e he e' he' place)).inspectVeto

end Lemma.Ir
