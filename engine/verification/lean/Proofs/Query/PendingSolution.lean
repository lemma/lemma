module
public import Proofs.Query.CloseCalls
public import Proofs.Query.RequiredSpec

@[expose] public section

namespace Lemma.Link.CloseLoop

open Aeneas.Std Lemma.Ir QueryTable CloseCalls RequiredLoop WorldEnsure

variable {nodes : List ir.program.Node} {c : Ctx} {π : Place}
  {W W' : eval.query.world.World} {h h' : eval.heap.Heap} {ps ps' : List Place}
  {ms : eval.query.machine.Requireds} {sets : Option eval.query.machine.Requireds}

/-- The returned sets are the result of the original solve. The world
may have grown while following pending edges, preserving the solver's
numbering as an initial segment of the final table. -/
def Saved (nodes : List ir.program.Node) (c : Ctx) (π : Place)
    (W : eval.query.world.World) (h : eval.heap.Heap) (ps : List Place)
    (ms : eval.query.machine.Requireds) : Prop :=
  ∃ origin W₀ h₀ qs id, Solution origin false nodes c none π W₀ h₀ (ms,id) ∧
    PlaceTableRep nodes h₀ W₀.table qs ∧ WStep nodes c W₀ h₀ qs W h ps ∧
    ∃ place, PlaceRep nodes origin.heap place π ∧
      eval.query.machine.try_solve plan.occurrences.Direct.Insts.Lemma_irEvalQueryMachineRequiredBuffer
        origin.world origin.heap place false () = Result.ok (.Ok (ms,id),W₀,h₀,())

theorem Saved.advance (saved : Saved nodes c π W h ps ms)
    (step : WStep nodes c W h ps W' h' ps') : Saved nodes c π W' h' ps' ms := by
  obtain ⟨origin,W₀,h₀,qs,id,sol,table,before,run⟩ := saved
  exact ⟨origin,W₀,h₀,qs,id,sol,table,before.trans step,run⟩

def Retained (nodes : List ir.program.Node) (c : Ctx) (π : Place)
    (W : eval.query.world.World) (h : eval.heap.Heap) (ps : List Place) :
    Option eval.query.machine.Requireds → Prop
  | none => ¬ MayBePresent (c.widening c.ann) π
  | some ms => MayBePresent (c.widening c.ann) π ∧ Saved nodes c π W h ps ms

end Lemma.Link.CloseLoop
