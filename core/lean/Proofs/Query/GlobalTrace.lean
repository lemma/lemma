module
public import Proofs.Machine.History
public import Proofs.Query.RoomLedgerWalkGlobSteps

/-! Generated calls retained by the global walk. A batch that stops at
a class root still owns the steps of all the preceding children. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Ir Lemma.Machine

namespace Lemma.Link.QueryWorld

open Lemma.eval.query.world Lemma.eval.query.table

abbrev TourInput := eval.query.world.World × eval.heap.Heap × GlobalWalk × Globals × Usize
abbrev TourOutput := core.result.Result Unit eval.outcome.Place ×
  eval.query.world.World × eval.heap.Heap × GlobalWalk × Globals
abbrev TourUnits := Slice (Usize × Usize × Usize)

def tourBuffers (next : ControlFlow TourInput TourOutput) : GlobalWalk × Globals :=
  match next with
  | .cont s => (s.2.2.1,s.2.2.2.1)
  | .done r => r.2.2.2

structure Batch (ni ng np : Nat) (gw : GlobalWalk) (out : Globals)
    (endWalk : GlobalWalk) (after : Globals) (mine : IdSet)
    (children : alloc.vec.Vec Reached) : Prop where
  ids : ∃ ps : List Place, ps.length ≤ np ∧ ReadsOk ps mine ∧ ReadsAll ps children.val ∧
    ∃ news, endWalk.steps.val = gw.steps.val ++ news ∧ news.length ≤ children.val.length ∧
      ∀ st ∈ news, ReadsOk ps st.2.2 ∧ CanonicalSet st.2.2
  count : children.val.length ≤ ng
  own : endWalk.own.val = gw.own.val ++ [mine]
  ownLimit : endWalk.own.val.length ≤ ni
  instances : gw.insts.val <+: endWalk.insts.val
  instanceLimit : endWalk.insts.val.length ≤ ni + ng
  steps : endWalk.steps.val.length ≤ ng
  edges : out.edges.val <+: after.edges.val
  places : after.places = out.places
  edgeLimit : after.edges.val.length ≤ ng
  index : InstIndex endWalk.insts.val endWalk.index
  made : TableHolds endWalk.made after.edges.val
  growIndex : ∀ t, Inserts t gw.index → Inserts t endWalk.index
  growMade : ∀ t, Inserts t gw.made → Inserts t endWalk.made

def TourTurn (ni ng np : Nat) (units : TourUnits) (leads : Slice Bool)
    (s : TourInput) (r : ControlFlow TourInput TourOutput) : Prop :=
  let (W,h,gw,out,k) := s
  let next := tourBuffers r
  (k.val = gw.insts.val.length ∧ next = (gw,out)) ∨
    ∃ i initial result V h' mine, gw.insts.val[k.val]? = some i ∧ IdSet.new = ok initial ∧
      W.global_children h i units leads initial = ok (result,V,h',mine) ∧
      (∃ (ps : List Place) (cost : Nat), ps.length ≤ np ∧ cost ≤ ng ∧
        ChildParts ps cost W h i units leads initial (result,V,h',mine)) ∧
      match result with
      | .Err q => next = (gw,out) ∧ r = .done (.Err q,V,h',gw,out)
      | .Ok children => ∃ path v status X h'',
          eval.cells.instance_path h i = ok path ∧ gw.own.push mine = ok v ∧
          V.global_steps h' k path children.deref {gw with own := v} out =
            ok (status,X,h'',next.1,next.2) ∧
          CanonResult RootRun ReadRun V h' k path children.deref {gw with own := v} out
            (status,X,h'',next.1,next.2) ∧ Batch ni ng np gw out next.1 next.2 mine children

abbrev TourTrace (ni ng np : Nat) (units : TourUnits) (leads : Slice Bool) :=
  History (fun (W,h,gw,out,k) => eval.query.world.World.global_walk_loop.body units leads W h gw out k)
    (TourTurn ni ng np units leads)

end Lemma.Link.QueryWorld
