module
public import Proofs.Machine.SweepChecks
public import Proofs.Machine.BodyWriter
public import Proofs.ExecutionBodyPlace

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir.Execution
open Lemma.eval Lemma.Link.PlanRoom Lemma.Ir Lemma.Link.Lists

namespace Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {live : M → List Event → Prop} {word entry place : Usize}

def PlaceHost.bodies (b : PlaceHost host m live word entry place)
    (physical : StrictHost host m live) (width : m.bits = Usize.numBits)
    (prior : List Event) (cells places : Nat) (room : places < Usize.max) :
    BodyWriter M cells places where
  toSweepWriter := b.sweep physical width prior cells places room
  rows := steps_lists.MapBuffer.Blanket host
  body := by
    rintro state nodes h dst out value k t i e x ts p q Φ ⟨xs,cost,here,paid⟩ valid slack small
      frame hx hts lt pick inc bound
    obtain ⟨events,charge,next,attempt⟩ :=
      physical.collect.body_place width here paid valid slack frame hx hts lt pick inc bound
    have history : SweepCost cells places (xs ++ events) := .intern cost (charge.mono small)
    rcases attempt with ⟨made,active,pass⟩ | ⟨reason,partialHeap,failed,_,_,stop⟩
    · rw [made,spec_ok]
      exact ⟨⟨_,history,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩,rfl,rfl⟩
    · rw [failed,spec_ok]
      exact ⟨_,history,by rw [← List.append_assoc]; exact index_denial stop⟩

end Lemma.Machine
