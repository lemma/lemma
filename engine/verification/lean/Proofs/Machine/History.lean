module
public import Proofs.Machine.Inserts
public import Proofs.Heap.Bind

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

/-- Each state, including the last, has a storage witness for its actual body result. -/
inductive History {S T : Type} (body : S → Result (ControlFlow S T))
    (work : S → ControlFlow S T → Prop) : S → T → Prop where
  | stop {s t} : body s = ok (.done t) → work s (.done t) → History body work s t
  | more {s u t} : body s = ok (.cont u) → work s (.cont u) →
      History body work u t → History body work s t

theorem historyWF {S T B : Type} (measure : S → B) [wf : WellFoundedRelation B] (inv : S → Prop)
    (post : T → Prop) (body : S → Result (ControlFlow S T)) (work : S → ControlFlow S T → Prop)
    (start : S)
    (step : ∀ s, inv s → body s ⦃ r => work s r ∧ match r with
        | .done t => post t
        | .cont u => inv u ∧ wf.rel (measure u) (measure s) ⦄)
    (init : inv start) :
    loop body start ⦃ t => History body work start t ∧ post t ⦄ := by
  apply loop.spec measure (fun s => inv s ∧
    ∀ t, History body work s t → History body work start t)
  · rintro s ⟨hs,pre⟩
    obtain ⟨r,eq,cost,h⟩ := spec_imp_exists (step s hs)
    rw [eq,spec_ok]
    cases r with
    | done t => exact ⟨pre t (.stop eq cost),h⟩
    | cont u => exact ⟨⟨h.1,fun t tail => pre t (.more eq cost tail)⟩,h.2⟩
  exact ⟨init,fun _ h => h⟩

theorem history {S T : Type} (measure : S → Nat) (inv : S → Prop)
    (post : T → Prop) (body : S → Result (ControlFlow S T)) (work : S → ControlFlow S T → Prop)
    (start : S)
    (step : ∀ s, inv s → body s ⦃ r => work s r ∧ match r with
        | .done t => post t
        | .cont u => inv u ∧ measure u < measure s ⦄)
    (init : inv start) :
    loop body start ⦃ t => History body work start t ∧ post t ⦄ :=
  historyWF measure inv post body work start step init

end Lemma.Machine

namespace Lemma.Link.QueryWorld

theorem with_call {α : Type} {m : Result α} {P : α → Prop} (spec : m ⦃ P ⦄) :
    m ⦃ r => m = ok r ∧ P r ⦄ := by
  obtain ⟨r,eq,post⟩ := spec_imp_exists spec
  rw [eq]
  exact (spec_ok _).mpr ⟨rfl,post⟩

theorem invariantHistoryWF {S T B : Type} (measure : S → B) [wf : WellFoundedRelation B] (inv : S → Prop)
    (post : T → Prop) (body : S → Result (ControlFlow S T)) (start : S)
    (step : ∀ s, inv s → body s ⦃ r => match r with
        | .done t => post t
        | .cont u => inv u ∧ wf.rel (measure u) (measure s) ⦄)
    (init : inv start) :
    loop body start ⦃ t => Lemma.Machine.History body (fun z _ => inv z) start t ∧ post t ⦄ :=
  Lemma.Machine.historyWF measure inv post body _ start
    (fun s h => spec_mono (step s h) (fun _ valid => ⟨h,valid⟩)) init

theorem invariantHistory {S T : Type} (measure : S → Nat) (inv : S → Prop)
    (post : T → Prop) (body : S → Result (ControlFlow S T)) (start : S)
    (step : ∀ s, inv s → body s ⦃ r => match r with
        | .done t => post t
        | .cont u => inv u ∧ measure u < measure s ⦄)
    (init : inv start) :
    loop body start ⦃ t => Lemma.Machine.History body (fun z _ => inv z) start t ∧ post t ⦄ :=
  invariantHistoryWF measure inv post body start step init

end Lemma.Link.QueryWorld
