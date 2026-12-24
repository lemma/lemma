module
public import Proofs.Query.ConditionEdge

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness.Work PlanRoom

variable [DecidableEq Place] {es : List Entry} {v : Votes}
  {needs : Place → Option (List Place)} {slack : Place → Nat}
  {target : Place → Prop} {M : Type} {host : storage.Storage M}
  {m : Machine} {live : M → List Event → Prop} {state : M} {prior : List Event} {word : Usize}

/-- The order of the user rows can change the order of the notifications,
but only the multiplicities determine which places settle. -/
theorem finish (unique : (es.map Entry.place).Nodup)
    (reg : Registered (es.map Entry.place) v (reverseIndex needs (es.map Entry.place)))
    (counter : Counters (es.map Entry.place) v.left.val (start needs slack (es.map Entry.place)).left)
    (rules : Closure es needs slack target)
    (fresh : FreshHost Usize host m live word) (width : m.bits = Usize.numBits)
    (room : es.length * word.val < 2 ^ (m.bits-1))
    (active : live state prior) (paid : Passed m prior) :
    ∃ out : Indices, (∃ left, Counters (es.map Entry.place) out.val left ∧
        ∀ x, HasEntry es x → (left x = 0 ↔ target x)) ∧
      PlanRoom.Supplied m live (prior ++ freshEvents es.length word.val)
        (Votes.finish (plan.premises.TableBuffer.Blanket _ host) v state) out := by
  let users := fun x => (reverseIndex needs (es.map Entry.place) x).reverse
  have adj : Indexed needs users (es.map Entry.place) := by
    intro x y
    simpa [users] using indexed needs unique x y
  obtain ⟨out,⟨left,counts,done⟩,call⟩ := checked unique reg adj counter fresh width
    (by simpa using room) active paid
  have spec := finished rules adj _ _ [] (Nat.le_refl _) (initial unique)
    .nil (List.nil_subset _) (by simp)
  refine ⟨out,⟨left,counts,fun x inside => (done x).trans (spec.2.2 x inside)⟩,?_⟩
  simpa only [Votes.finish,List.length_map] using call

end Lemma.Ir.Execution.Conditions
