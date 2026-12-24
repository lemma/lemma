module
public import Proofs.Query.WideSetupChecked
public import Proofs.Query.FieldCache
public import Proofs.Veto.ScalarScheduleLogResult

/-! Filtering preserves the closure and the order and multiplicity of
all retained givens. Each fast return carries its own justification. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Classical Lemma.eval query.machine ScalarSchedule

inductive RefinedClosed (c : Ctx) (π : Place) (es : List Entry) (before : Closed) : Closed → Prop
  | inactive (no : ¬ MayBePresent (c.widening c.ann) π) : RefinedClosed c π es before before
  | empty (none : before.givens.val = []) : RefinedClosed c π es before before
  | plain (d : Region c) (inside : d.active π) (clear : ∀ {y}, d.active y → singleChoice y.expr = false) :
    RefinedClosed c π es before before
  | filtered (d : Region c) (ids : Indices) (guards : List Place) (out : alloc.vec.Vec GivenAt)
      (inside : d.active π) (picked : Selected d es ids)
      (mapped : Row (es.map Entry.place) ids.val guards)
      (eq : out.val = before.givens.val.filter fun g =>
        decide (LabelPass c c.ann π {q | q ∈ guards} (fieldOf g))) :
    RefinedClosed c π es before {before with givens := out}

variable {c : Ctx} {π : Place} {es : List Entry} {before after : Closed}
  {out : alloc.vec.Vec GivenAt} {guards : List Place} {d : Region c} {ids : Indices}

theorem RefinedClosed.length (r : RefinedClosed c π es before after) :
    after.givens.val.length ≤ before.givens.val.length := by
  cases r
  case filtered eq => simp only [eq]; exact List.length_filter_le _ _
  all_goals exact le_rfl

theorem RefinedClosed.subset (r : RefinedClosed c π es before after) :
    ∀ g ∈ after.givens.val, g ∈ before.givens.val := by
  cases r
  case filtered eq =>
    intro g mem
    simp only [eq] at mem
    exact (List.mem_filter.mp mem).1
  all_goals exact fun _ h => h

theorem RefinedClosed.closure (r : RefinedClosed c π es before after) :
    after.closure = before.closure := by
  cases r <;> rfl

theorem RefinedClosed.retained
    (eq : out.val = before.givens.val.filter fun g =>
      decide (LabelPass c c.ann π {q | q ∈ guards} (fieldOf g))) :
    ∀ g ∈ before.givens.val, g ∈ out.val ↔ LabelPass c c.ann π {q | q ∈ guards} (fieldOf g) := by
  intro g mem
  simp [eq,mem]

theorem Selected.guard_set (picked : Selected d es ids) (law : TotalLaw c es)
    (mapped : Row (es.map Entry.place) ids.val guards) :
    {q | q ∈ guards} = {q | Repeated d es q ∧ Terminal c.prog q} := by
  obtain ⟨v,log,rfl,scan,auth,tracks⟩ := picked
  obtain ⟨_,hits,cover,_⟩ := Authentic.schedule law scan auth tracks mapped
  exact Set.ext fun q => ⟨hits q,fun h => cover q h.1 h.2⟩

theorem Selected.mapped (picked : Selected d es ids) :
    ∃ guards, Row (es.map Entry.place) ids.val guards := by
  obtain ⟨v,log,rfl,scan,_,tracks⟩ := picked
  exact scan.row tracks

end Lemma.Ir.Execution.Conditions
