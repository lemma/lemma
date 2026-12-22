module
public import Proofs.Paths.Buffer
public import Proofs.Plan.TypeStart
public import Proofs.Plan.IndexStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir.Execution

namespace Lemma.Link.PathsSpec

open eval.paths eval.storage eval.table PlanRoom

variable {M : Type}

/-- The fact cache, dense index and each ancestor stack have independent
capacities. A new ascent can have different spare slots at the same depth. -/
structure IntakeHost (host : Storage M) (m : Machine) (live : M → List Event → Prop) where
  word : Usize
  step : Usize
  fact : Usize
  entry : Usize
  width : m.bits = Usize.numBits
  slots : FreshHost Usize host m live word
  steps : ∀ {s prior} (v : PathSteps), live s prior →
    ∃ available, AtCapacity available host m live step s prior v
  facts : ∀ {s prior} (v : alloc.vec.Vec PathFacts), live s prior →
    ∃ available, AtCapacity available host m live fact s prior v
  entries : ∀ {s prior} (t : KeyTable), live s prior →
    ∃ g : Growth, g.At host m live entry s prior t.entries

variable {host : Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event}

def cachedTable (ix : PathIndex) (t : KeyTable) : Prop :=
  match ix.table with
  | none => KeyTable.new = ok t
  | some current => current = t

/-- Each action names the actual translated call and its storage requests.
A failed action can stop at an earlier reservation than the table write. -/
inductive PathAction (limit : Nat) (b : IntakeHost host m live) (s : M) (before : List Event) :
    M → List Event → core.result.Result Unit Stop → Prop where
  | climb {v : PathSteps} {step result next out available}
      (few : v.val.length < limit)
      (space : AtCapacity available host m live b.step s before v)
      (call : PathBuffer.Blanket.ascend host s v step = ok (result,next,out)) :
      PathAction limit b s before next (appendEvents available b.step.val v.val.length) result
  | store {ps : Paths} {p f result next out available t}
      (few : ps.facts.val.length < limit)
      (sizes : ∃ keys, IxRep ps.index keys ∧ ps.facts.val.length = keys.length)
      (space : AtCapacity available host m live b.fact s before ps.facts)
      (table : cachedTable ps.index t)
      {insert : List Event}
      (writes : (insert = [] ∧ ∃ reason, result = .Err reason) ∨
        ∃ g : Growth, ∃ mid, g.At host m live b.entry mid
          (before ++ pathFactEvents available b.fact.val ps.facts.val.length
            b.word.val ps.index.table.isNone []) t.entries ∧
          insert = keyInsertEvents g b.entry b.word t (p,0#usize,0#usize))
      (call : PathBuffer.Blanket.remember host s ps p f = ok (result,next,out)) :
      PathAction limit b s before next (pathFactEvents available b.fact.val ps.facts.val.length
        b.word.val ps.index.table.isNone insert) result

inductive PathHistory (limit : Nat) (b : IntakeHost host m live) (initial : M) (start : List Event) :
    M → List Event → Prop where
  | startAt (active : live initial start) (passed : Passed m start) :
      PathHistory limit b initial start initial start
  | write {s prior next events}
      (earlier : PathHistory limit b initial start s prior)
      (act : PathAction limit b s prior next events (.Ok ()))
      (active : live next (prior ++ events)) (pass : Passed m (prior ++ events)) :
      PathHistory limit b initial start next (prior ++ events)

variable {initial : M} {start : List Event} {b : IntakeHost host m live}

abbrev IntakeAction := @PathAction M host m live Usize.max
abbrev IntakeHistory := @PathHistory M host m live Usize.max

variable {limit : Nat}

theorem PathHistory.current (hist : PathHistory limit b initial start state prior) :
    live state prior ∧ Passed m prior := by
  cases hist with
  | startAt alive pass => exact ⟨alive,pass⟩
  | write _ _ alive pass => exact ⟨alive,pass⟩

def PathStop (limit : Nat) (b : IntakeHost host m live) (initial : M) (start : List Event)
    (next : M) (reason : Stop) : Prop :=
  ∃ s prior events, PathHistory limit b initial start s prior ∧
    PathAction limit b s prior next events (.Err reason) ∧ GrowthStop m (prior ++ events) reason

abbrev IntakeStop := @PathStop M host m live Usize.max

end Lemma.Link.PathsSpec
