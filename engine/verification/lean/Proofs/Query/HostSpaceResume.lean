module
public import Proofs.Query.HostSpaceQuery
public import Proofs.Query.HostSpaceRequired

@[expose] public section

open Aeneas Aeneas.Std WP Lemma.Link Lemma.Proofs

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval Lemma.Size QueryContract RoomUnit Lemma.Link.HeapSpec

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {b : DependencyMachine host m live} {a : DependencyAbi}
    {state : M} {prior : List Event} {c : Ctx} {ctx : eval.context.Ctx}
    {start heap : eval.heap.Heap} {memo : outcome.Memo}

/-- The state and prefix selected by the concrete successful total call,
    together with both public continuation specifications. -/
abbrev DependencyResponse (b : DependencyMachine host m live) (a : DependencyAbi)
    (state : M) (prior : List Event) (ctx : eval.context.Ctx) (start : eval.heap.Heap)
    (c : Ctx) (memo : outcome.Memo) (heap : eval.heap.Heap) : Prop :=
    let retained := start.cells.val.length - (c.requestCost + c.requestPaths)
    ∃ next history, eval.total_with_host host ctx start state = .ok (.Ok (memo,next),heap) ∧
      prior <+: history ∧ live next history ∧ Passed m history ∧
      ∃ entries, TotalLaw c entries ∧ ∀ pi π,
        PlaceRep ctx.program.exprs.nodes.val heap pi π → HasEntry entries π →
        (requiredStorageBytes a c π retained < 2 ^ (m.bits - 1) →
          eval.query.try_required host ctx heap memo pi next ⦃ r =>
            ∃ writes, Addressable m.bits writes ∧
              ((live r.2.2 (history ++ writes) ∧ Passed m (history ++ writes) ∧
                ∃ keys, r.1 = .Ok keys ∧ RequiredGood c π r.2.1 keys) ∨
               (r.1 = .Err .Refused ∧ GrowthStop m (history ++ writes) .Refused ∧
                ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
                  m.grants (history ++ before) bytes = false)) ⦄) ∧
        (∀ {g : GraphAbi} {s : InferenceLayout}, GraphVectors b g → MeasureVectors b g s →
          s.Native → queryStorageBytes a g c π retained < 2 ^ (m.bits - 1) →
          eval.query.try_query host ctx heap memo pi next ⦃ r =>
            ∃ writes, Addressable m.bits writes ∧
              ((live r.2.2 (history ++ writes) ∧ Passed m (history ++ writes) ∧
                ∃ keys, r.1 = .Ok keys ∧ QueryGood c π keys) ∨
               (r.1 = .Err .Refused ∧ GrowthStop m (history ++ writes) .Refused ∧
                ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
                  m.grants (history ++ before) bytes = false)) ⦄)

/-- Resume either public traversal from the same successful total evaluation.
    The actual history prefixes every refusal. Graph and inference layouts
    are needed only when requesting both graphs. -/
theorem DependencyVectors.resume (v : DependencyVectors b a)
    (headers : FreshHost (alloc.vec.Vec Usize) host m live b.strict.header)
    (result : Lemma.Machine.TotalResult ctx heap c memo start)
    (continuation : Lemma.Machine.TotalContinuation host m live state prior ctx start memo heap) :
    DependencyResponse b a state prior ctx start c memo heap := by
  obtain ⟨next,history,run,pre,here,paid,cells,entries,law,inputs⟩ :=
    checked_dependencies result continuation
  refine ⟨next,history,run,pre,here,paid,entries,law,?_⟩
  intro pi π rep found
  have hin := inputs pi π rep found
  exact ⟨fun fit => v.required_after_total headers hin cells fit here paid,
    fun h p native fit => v.query_after_total h p native hin cells fit here paid⟩

end Lemma.Ir.Execution
