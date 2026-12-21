module
public import Specification.Link.ReportSlots
public import Specification.Link.Discovery

@[expose] public section

open Aeneas.Std Lemma.Ir.Execution

namespace Lemma.Link

inductive DiscoveryKind where
  | typing
  | ranking

def DiscoveryKind.Entry : DiscoveryKind → Type
  | .typing => plan.typing_reasons.Pending
  | .ranking => plan.ranking_reasons.Walked

def DiscoveryKind.Failure : DiscoveryKind → Type
  | .typing => alloc.vec.Vec Usize × Bool
  | .ranking => plan.ranking_reasons.Found

inductive DiagnosticSlot where
  /-- A first occurrence across unit rows takes an output slot. Duplicates update in place. -/
  | merge
  /-- Entering a typed body moves one element type into the owned scope. -/
  | binder

/-- Traversal storage is acquired even when every discovered reason is a duplicate.
The queue starts empty at each root. The output vector persists across roots. -/
inductive DiagnosticAction where
  /-- A fresh type inference starts at the preceding diagnostic history. -/
  | inference (requests : List Event)
  | positions (growth : Growth) (queue : List plan.scope_reasons.AnnPos)
  | discovery (kind : DiscoveryKind) (storage : DiscoveryStorage) (writes : List DiscoveryWrite)
  | slot (kind : DiagnosticSlot) (growth : Growth) (stride occupied : Nat)
  | emit (report : plan.reports.Report)

namespace DiagnosticAction

def reports : List DiagnosticAction → List plan.reports.Report
  | [] => []
  | .inference _ :: rest => reports rest
  | .positions _ _ :: rest => reports rest
  | .discovery _ _ _ :: rest => reports rest
  | .slot _ _ _ _ :: rest => reports rest
  | .emit r :: rest => r :: reports rest

def Spans (steps : List DiagnosticAction) (before after : List plan.reports.Report) : Prop :=
  after.map occupiedReport = (before ++ reports steps).map occupiedReport

/-- Preserve the actual order of allocation requests. An allocator can distinguish
two equal-sized requests by everything that precedes them. -/
def events (output : Growth) (word stride position : Nat) :
    Nat → List DiagnosticAction → List Event
  | _, [] => []
  | n, .inference requests :: rest => requests ++ events output word stride position n rest
  | n, .positions g queue :: rest =>
    positionEvents g word position 0 queue ++ events output word stride position n rest
  | n, .discovery _ s writes :: rest =>
    DiscoveryWrite.events s 0 0 writes ++ events output word stride position n rest
  | n, .slot _ g width occupied :: rest =>
    g.push width occupied ++ events output word stride position n rest
  | n, .emit r :: rest =>
    diagnosticEvents output word stride n true false (reasonPath r.reason) ++
      events output word stride position (n + 1) rest

end DiagnosticAction
end Lemma.Link
