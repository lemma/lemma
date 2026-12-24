module
public import Proofs.Query.ConditionDirectKeys
public import Proofs.Query.ConditionDirectMust
public import Proofs.Query.ConditionDirectGuards
public import Proofs.Query.ConditionRequired
public import Proofs.Veto.ScalarScheduleLogResult

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness PatternWitness.Work ScalarSchedule QueryTable
  plan.occurrences.Direct.Insts

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {d : Region c} {es : List Entry} {root : outcome.Place} {π : Place}
  {answers : Answers} {target : Usize} {ids : Indices}

/-- Equality with the full one-condition semantics, independently of the
order in which the repeated conditions were first recorded. -/
theorem Selected.exact (picked : Selected d es ids) (within : d.active π)
    (setup : Setup c c.ann) (law : TotalLaw c es) (present : HasEntry es π) :
    ∃ guards, Row (es.map Entry.place) ids.val guards ∧ guards.Nodup ∧
      2 * guards.length ≤ es.length ∧
      RefinedMust c c.ann π {g | g ∈ guards} = RequiredKey c c.ann π := by
  obtain ⟨v,log,rfl,scan,auth,tracks⟩ := picked
  obtain ⟨guards,mapped⟩ := scan.row tracks
  obtain ⟨nd,_,cover,bound⟩ := Authentic.schedule law scan auth tracks mapped
  exact ⟨guards,mapped,nd,(bound π).1,funext fun _ => propext
    (terminal_complete setup law within present cover)⟩

/-- Each column is charged for its actual active edges. -/
def ColumnRuns (d : Region c) (ctx : eval.context.Ctx) (h : heap.Heap)
    (memo : outcome.Memo) (es : List Entry) :=
  ∀ {k : Key} {base : Place → Bool} {seeds : Slice Bool},
    (∀ q, HasEntry es q → (base q = true ↔ d.seed q k)) →
    FlagsFor (es.map Entry.place) seeds.val base → Runs d ctx h memo es seeds k

theorem direct_scheduled (within : d.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns d h es answers) (current : Indexed d es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (capacity : ∀ n xs, Authentic d es n xs → xs.length + 2 ≤ Usize.max)
    (steps : ColumnRuns d ctx h memo es) :
    ∃ ids keys, answers.guards directIds Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) ctx h memo () = ok (.Ok ids,h,()) ∧
      answers.collect Lemma_irEvalCellsFrameBuffer (Lemma_irPlanPremisesTableBuffer _)
        (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) directIds
        ctx h memo target ids.deref () = ok (.Ok keys,h,()) ∧
      KeyAnswer (RequiredKey c c.ann π) h keys ∧
      Ordered answers h target (RequiredKey c c.ann π) keys := by
  obtain ⟨guards,run,picked⟩ := direct_guards input rep current capacity
  obtain ⟨ps,mapped,_,_,eq⟩ := picked.exact within input.setup input.total input.entry
  have row : Row (es.map Entry.place) guards.deref.val ps := by rwa [deref_val]
  obtain ⟨keys,call,answer⟩ := direct_collect_keys within input rep atTarget
    (guards := ps) (ids := guards.deref) (fun meaning initial =>
      mandatory_direct within input meaning initial atTarget row (steps meaning initial))
  rw [eq] at answer
  exact ⟨guards,keys,run,call,answer⟩

end Lemma.Ir.Execution.Conditions
