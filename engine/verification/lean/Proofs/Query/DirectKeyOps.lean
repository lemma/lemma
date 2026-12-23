module

public import Generated.Funs

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Lemma.Link.QueryLists

open Lemma.eval Lemma.eval.query.astep

/-- Projections of the common operations when the direct host grants each request. -/
def directDistinct (ps : Slice outcome.Place) : Result (alloc.vec.Vec outcome.Place) := do
  let (r,_) ← try_distinct plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer
    (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot outcome.Place) ps ()
  plan.types.copied r

def directWitnesses (ctx : context.Ctx) (h : heap.Heap) (p : outcome.Place)
    (rep : query.table.Rep) (mode : Mode) : Result (alloc.vec.Vec outcome.Outcome × heap.Heap) := do
  let (r,h1,_) ← try_witnesses plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepWitnessBuffer
    ctx h p rep mode ()
  let ws ← plan.types.copied r
  ok (ws,h1)

def directTop : Result query.table.Rep := do
  let parts ← query.table.Parts.empty
  ok (.Top parts)

def directReadPlaces (g : Gathered) (ps : Slice outcome.Place) : Result Gathered := do
  let (r,g1,_) ← lists.try_read_places plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer
    (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot outcome.Place) g ps ()
  plan.types.copied r
  ok g1

def directRead (g : Gathered) (p : outcome.Place) : Result Gathered := do
  let (r,g1,_) ← Gathered.try_read plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer
    (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot outcome.Place) g p ()
  plan.types.copied r
  ok g1

def directJoinRep (g : Gathered) (rep : query.table.Rep) : Result Gathered := do
  let (r,g1,_) ← Gathered.try_join_rep
    plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer g rep ()
  plan.types.copied r
  ok g1

def directFinal : Result query.table.Rep := do
  let parts ← query.table.Parts.empty
  ok (.Plain true parts)

end Lemma.Link.QueryLists
