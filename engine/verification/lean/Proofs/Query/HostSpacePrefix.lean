module
public import Proofs.Query.HostSpaceStack

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval

variable {M T : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {stride : Usize} {s : InferenceLayout} {a : StrictAbi s} {t : TableAbi}

/-- A queue visit uses the current host and the complete earlier history.
    Only the local accounting starts at zero. -/
def visitLive (live : M → List Event → Prop) (prior : List Event) (state : M)
    (xs : List Event) : Prop := live state (prior ++ xs)

theorem QueryVector.after (v : QueryVector T host m live stride) (prior : List Event) :
    QueryVector T host (m.after prior) (visitLive live prior) stride := by
  constructor
  intro state xs here dst
  obtain ⟨n,enough,zero,obs⟩ := v.observe (show live state (prior ++ xs) from here) dst
  refine ⟨n,enough,zero,fun i => ⟨(obs i).observed,?_⟩⟩
  intro count eq grow room
  obtain ⟨next,run,alive⟩ := (obs i).grow count eq grow room
  exact ⟨next,run,fun ok => by simpa only [visitLive,List.append_assoc] using alive ok⟩

theorem IndexLive.after (v : IndexLive m live) (prior : List Event) :
    IndexLive (m.after prior) (visitLive live prior) := by
  intro state xs n here fits
  simpa only [visitLive,List.append_assoc] using v (show live state (prior ++ xs) from here) fits

theorem InferenceVectors.after (v : InferenceVectors host m live s) (prior : List Event) :
    InferenceVectors host (m.after prior) (visitLive live prior) s := by
  obtain ⟨d,hd,dims⟩ := v.dimensions
  obtain ⟨k,hk,keys⟩ := v.keys
  obtain ⟨u,hu,tys⟩ := v.binders
  exact ⟨v.copyWord,⟨d,hd,dims.after prior⟩,⟨k,hk,keys.after prior⟩,⟨u,hu,tys.after prior⟩,
    v.rows.after prior,v.names.after prior,v.terms.after prior,v.ranking.after prior⟩

theorem StrictVectors.after (v : StrictVectors host m live a) (prior : List Event) :
    StrictVectors host (m.after prior) (visitLive live prior) a :=
  let h := v.heapStorage
  ⟨v.toInferenceVectors.after prior,v.width,
    ⟨h.cellSize,h.wordSize,h.cells.after prior,h.words.after prior,
      fun heap => by intro u t xs x y; exact h.cellLayout heap x y,
      fun heap => by intro u t xs x y; exact h.slotLayout heap x y⟩,
    v.pairs.after prior,v.wide.after prior,v.words.after prior,v.entries.after prior,
    v.steps.after prior,v.facts.after prior,v.places.after prior,v.values.after prior,
    v.known.after prior,v.found.after prior,v.args.after prior,v.enclosing.after prior,
    v.exponents.after prior,v.rationals.after prior,v.idHeaders.after prior,
    v.argHeaders.after prior,v.wordHeaders.after prior,v.dimHeaders.after prior,
    v.enclosingHeaders.after prior⟩

theorem TableVectors.after {v : StrictVectors host m live a}
    (b : TableVectors v.strict t) (prior : List Event) : TableVectors (v.after prior).strict t :=
  ⟨b.items.after prior,b.rows.after prior,b.rowHeaders.after prior,b.words.after prior,
    b.groups.after prior,b.links.after prior,b.flags.after prior,b.pairs.after prior,
    b.indexes.after prior⟩

theorem ForwardLayout.after {v : StrictVectors host m live a} (layout : ForwardLayout v.strict)
    (prior : List Event) : ForwardLayout (v.after prior).strict := by
  intro state xs here
  obtain ⟨g,observed⟩ := layout (show live state (prior ++ xs) from here)
  refine ⟨g,?_⟩
  intro u dst current
  exact observed u dst (by rw [List.append_assoc]; exact current)

end Lemma.Ir.Execution
