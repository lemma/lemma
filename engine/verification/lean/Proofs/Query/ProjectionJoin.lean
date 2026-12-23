module
public import Proofs.Query.WorldProject
public import Proofs.Query.ProjectionOperand
public import Proofs.Query.KeyTopWrites
public import Proofs.Query.ProjectPlaces
public import Proofs.Query.RuleLate
public import Proofs.Query.OperandScan

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

open eval.query.astep

/-- A late projection combines two sets from the current heap. Each has at
    most one entry per cell in each of its three collections. -/
theorem RecordHost.projection_join (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (layout : RecordLayout m place flag record row bound)
    (size : 6 * h.cells.val.length ≤ bound)
    {a t : Rep} {X Y : ARep}
    (left : RepOf nodes h a X) (right : RepRep nodes h t Y) :
    ∃ xs, Addressable m.bits xs ∧ ∃ next,
      (∃ dst, Rep.try_join (table.IndexBuffer.Blanket host) a t state = ok (.Ok dst,next) ∧
        live next (prior ++ xs) ∧ Passed m (prior ++ xs) ∧ Rep.join a t = ok dst) ∨
      ∃ reason, Rep.try_join (table.IndexBuffer.Blanket host) a t state = ok (.Err reason,next) ∧
        GrowthStop m (prior ++ xs) reason := by
  obtain ⟨Z,hz,-⟩ := left
  have count : Z.size + Y.size ≤ bound := by
    have := repRep_size hz
    have := repRep_size right
    omega
  obtain ⟨xs,bill,next,answer⟩ := b.merge.join_reps b.width hz right count layout.room here paid
  refine ⟨xs,bill.layout layout.cells layout.start,next,?_⟩
  rcases answer with ⟨dst,call,active,pass,direct⟩ | stop
  · left
    refine ⟨dst,call,active,pass,?_⟩
    unfold Rep.join
    rw [direct]
    simp only [uncurry,bind_ok,plan.types.copied]
  · exact .inr stop

/-- The previous round is immutable except for empty records padding fresh IDs. -/
def LateBudget (W : eval.query.world.World) (E : Place → ARec)
    (allowed : Place → Prop) (bound : Nat) : Prop :=
  ∀ ρ, allowed ρ → ∀ src ∈ WorldId.emptyRec :: W.prev.val, recSize src (E ρ) ≤ bound

theorem LateBudget.move {W' : eval.query.world.World} {ps' : List Place} {n : Nat}
    {h' : heap.Heap} {allowed : Place → Prop}
    (budget : LateBudget W E allowed bound)
    (G : Move nodes c w index W h ps W' h' ps' n) : LateBudget W' E allowed bound := by
  intro x hx src hs
  apply budget x hx
  rw [G.step.prev] at hs
  rcases List.mem_cons.mp hs with eq | mem
  · exact List.mem_cons.mpr (.inl eq)
  rcases List.mem_append.mp mem with old | pad
  · exact List.mem_cons_of_mem _ old
  · exact List.mem_cons.mpr (.inl (List.mem_replicate.mp pad).2)

end Lemma.Ir.Execution
