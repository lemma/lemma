module
public import Proofs.Machine.EvaluationSpace
public import Proofs.Query.DispatchAllowance

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QuerySearch Lemma.Ir Lemma.Ir.AbsStep Lemma.Machine
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Execution
open Lemma.Link.QueryTable Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.eval eval.query.astep Lemma.Link.PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {word place dense witness entry : Usize}

variable {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}
    {ctx : context.Ctx} {rr : ReadReps} {h : heap.Heap} {gv : List Place}
    {R : Place → ARec} {loc : outcome.Place} {π : Place} {N W L C U : Nat}

/-- The widest place sets the capacity of the reused search buffers.
A supplied list is charged only where it can be read. -/
noncomputable def searchUnits (w : Late.World) (A : Annotations) (S : Start)
    (base runs rows : Nat) : Nat :=
  max (planWork w.ctx.prog w.ctx.ann) (max w.ctx.requestIndex
    (max (rows * (w.ctx.prog.maxKey + 1))
      (base + runs + sSup (suppliedCost w.ctx '' {π | Late.MadeP w A S π}))))

/-- Per-vector bytes, including independent candidate, witness, memo,
heap and copy buffers. A previous frame can change the supplied payload
even when the expression is shared. -/
noncomputable def dispatchBytes (a : ListHost host m live word place dense witness)
    (b : ∀ π, DispatchHost host m live word place dense witness entry π)
    (w : Late.World) (A : Annotations) (S : Start)
    (base fixed runs rows units scratch : Nat) : Nat :=
  let places := {π | Late.MadeP w A S π}
  let localBytes := fun π : Place =>
    max (byteLimit (exprPayload π.expr) (max (shapeCost π) π.expr.parts.length) units)
      (2 * units * (b π).strict.place.val)
  max (sSup (localBytes '' places))
    (max ((scratch + 4) * 96)
    (max (max 65536 scratch * 16)
    (max (scratch * place.val)
    (max ((runs + 3 + 3 * base) * witness.val)
    (max ((fixed + runs + 1) * dense.val)
    (max (max 16 (4 * (fixed + runs + 1)) * word.val)
    (max (max scratch w.ctx.prog.maxKey * a.stride.val)
    (max (rows * a.thunk.val)
    (max (rows * a.flag.val) (rows * a.item.val))))))))))

private theorem layout_place {bits : Nat} {π : Place} (o : Outcome)
    (fits : byteLimit (exprPayload π.expr) (max (shapeCost π) π.expr.parts.length) U <
      2 ^ (bits - 1)) :
    ∃ E, StepLayout bits E U ∧ π ∈ E.map (·.place) := by
  refine ⟨[⟨π,o,[]⟩],stepBytes_sufficient ?_,by simp⟩
  simpa [stepBytes,entryWidth,entryPayload,maxOf] using fits

set_option maxHeartbeats 600000 in
theorem dispatchBytes_sufficient {base fixed scratch : Nat}
    {a : ListHost host m live word place dense witness}
    {b : ∀ π, DispatchHost host m live word place dense witness entry π}
    (finite : {ρ | Late.MadeP w A S ρ}.Finite)
    (work : searchUnits w A S base N L ≤ U)
    (space : dispatchBytes a b w A S base fixed N L U scratch < 2 ^ (m.bits - 1))
    (large : 3 * U + 5 ≤ scratch) (count : scratch + 2 ≤ Usize.max)
    (made : Late.MadeP w A S π) :
    DispatchSpace a (b π) w base fixed N L U scratch := by
  simp only [searchUnits,max_le_iff] at work
  obtain ⟨program,request,rows,capacity⟩ := work
  have cap := (Nat.add_le_add_left (le_csSup ((finite.image (suppliedCost w.ctx)).bddAbove)
    (Set.mem_image_of_mem _ made)) (base + N)).trans capacity
  simp only [dispatchBytes,max_lt_iff] at space
  obtain ⟨localSpace,cells,items,places,pool,memo,words,reps,thunks,flags,candidates⟩ := space
  have localLimit := lt_of_le_of_lt (le_csSup (finite.image _).bddAbove
    (Set.mem_image_of_mem _ made)) localSpace
  obtain ⟨payload,strict⟩ := max_lt_iff.mp localLimit
  refine ⟨⟨program,request,layout_place (w.ctx.raise π.frame .present) payload,cap,rows,
    by omega,?_,?_,?_,pool,memo,words,?_⟩,count,cells,items,places,strict,reps,thunks,flags,candidates⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) cells
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (max_le_max le_rfl (by omega))) items
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ large) places
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) places

end Lemma.Size
