module
public import Proofs.Query.RequiredRulesChecked
public import Proofs.Query.RequiredComputeChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Requireds} {Z : Option Sizes} {nodes : List ir.program.Node}
    {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW.Family Lemma.Link.Lists WorldEnsure


variable {wanted : alloc.vec.Vec eval.outcome.Place}


open Classical
variable {z : Sizes}

theorem MergeHost.possible_run (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (possible : Bool) (rules : KeySet) :
    MergeRun m live bound (try_possible (table.IndexBuffer.Blanket host) possible rules)
      (try_possible QueryTable.directIds possible rules) := by
  change MergeRun m live bound (fun s => try_possible _ _ _ s) (fun s => try_possible _ _ _ s)
  cases possible <;> cases rules <;>
    simp only [try_possible,KeySet.is_all,Bool.false_eq_true,↓reduceIte,bind_ok]
  all_goals first | exact .pure _ | exact b.required_none width

theorem RequiredHost.pad (b : RequiredHost host m live word entry place flag record row stride bound)
    (T : St Z nodes c dp S ms W heap ps) {i : Usize} (hi : i.val < ps.length)
    (places : ps.length ≤ bound) (here : live state prior) (paid : Passed m prior) :
    ∃ writes, Addressable m.bits writes ∧ ∃ t next,
      (ms.try_hold (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) i state =
        ok (.Ok (),t,next) ∧
        ms.try_hold (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) i () = ok (.Ok (),t,()) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        MState t heap ps S ∧ Pads ms t ∧ i.val < t.sets.val.length) ∨
      ∃ reason, ms.try_hold (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) i state =
        ok (.Err reason,t,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨xs,ax,t,s,ans⟩ := WorldEnded.outcome
    (b.records.required_hold b.layout b.keys b.bytes T.requireds.finishedLen T.requireds.waitingLen
      T.requireds.possibleLen T.requireds.reliedLen (hi.trans_le places) here paid)
    (try_hold_spec T.requireds T.world.room i hi)
  refine ⟨xs,ax,t,s,?_⟩
  rcases ans with ⟨r,run,call,active,pass,eq,rest⟩ | stop
  · dsimp only at eq
    subst r
    exact .inl ⟨run,call,active,pass,rest⟩
  · exact .inr stop

abbrev RawAdvance (M : Type) := core.result.Result Unit Halt × Requireds × eval.query.world.World ×
  eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × M

abbrev AdvanceEnded (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (direct : Result (RawAdvance Unit)) (r : RawAdvance M) :=
  WorldEnded m live prior Halt.Stop
    (do let (a,t,w,g,v,_) ← direct; ok (a,t,w,g,v))
    (r.1,(r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1),r.2.2.2.2.2)

end Lemma.Ir.Execution
