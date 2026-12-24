module
public import Proofs.Query.WideRefineChecked
public import Proofs.Bounds.GuardCounts

/-! A cache miss checks the target before the selected guards. Bound the
whole schedule before short circuits. This counts both queues used by
each decision, including repeated operands and parallel votes. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open Aeneas.Std Lemma.Link Lemma.eval query.machine PatternWitness PatternWitness.Work

variable {c : Ctx} {es : List Entry} {d : Region c} {π : Place} {ids : Indices}
  {guards : List Place} {before after : Closed}

/-- Each offered field is charged once even if the table already knows
its decision. Cache hits and early exits can only omit scheduled work. -/
def fieldSchedule (gs : List GivenAt) (π : Place) (guards : List Place) :=
  gs.flatMap fun g => (DecisionSchedule.passes π guards).map fun pass => (fieldOf g,pass)

theorem fieldSchedule_length (gs : List GivenAt) (π : Place) (guards : List Place) :
    (fieldSchedule gs π guards).length = gs.length * (2 * (guards.length + 1)) := by
  simp [fieldSchedule,List.length_flatMap,DecisionSchedule.pass_count,List.map_const']

noncomputable def fieldLimit (c : Ctx) (π : Place) :=
  (c.widening c.ann).places c.ann π.frame.start

noncomputable def fieldPassLimit (c : Ctx) (π : Place) :=
  fieldLimit c π * (entryLimit c + 2)

theorem Selected.field_passes (picked : Selected d es ids)
    (law : TotalLaw c es) (mapped : Row (es.map Entry.place) ids.val guards)
    (gs : List GivenAt) (π : Place) :
    (fieldSchedule gs π guards).length ≤ gs.length * (es.length + 2) := by
  obtain ⟨_,_,rfl,scan,auth,tracks⟩ := picked
  have bound := ((Authentic.schedule law scan auth tracks mapped).2.2.2 π).2
  rw [DecisionSchedule.pass_count] at bound
  rw [fieldSchedule_length]
  exact Nat.mul_le_mul_left _ bound

theorem Selected.field_budget (picked : Selected d es ids)
    (setup : Setup c c.ann) (law : TotalLaw c es)
    (mapped : Row (es.map Entry.place) ids.val guards)
    {gs : List GivenAt} (count : gs.length ≤ fieldLimit c π) :
    (fieldSchedule gs π guards).length ≤ fieldPassLimit c π :=
  (picked.field_passes law mapped gs π).trans (Nat.mul_le_mul count
    (Nat.add_le_add_right (Lemma.Machine.entries_bound setup law) 2))

theorem FieldCache.width {keep : Nat × Bool → Prop} {t : table.KeyTable} {n : Nat}
    (cache : FieldCache keep t n) (processed : n ≤ before.givens.val.length)
    (count : before.givens.val.length ≤ fieldLimit c π) :
    t.entries.val.length ≤ fieldLimit c π :=
  cache.size.trans (processed.trans count)

theorem RefinedClosed.output_budget (r : RefinedClosed c π es before after)
    (count : before.givens.val.length ≤ fieldLimit c π) :
    after.givens.val.length ≤ fieldLimit c π ∧ after.closure = before.closure :=
  ⟨r.length.trans count,r.closure⟩

end Lemma.Ir.Execution.Conditions
