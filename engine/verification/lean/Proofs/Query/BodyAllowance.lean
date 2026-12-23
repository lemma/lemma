module
public import Proofs.Query.BodyBudget
public import Proofs.Query.BodyOperator

@[expose] public section

open Aeneas Aeneas.Std WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QuerySearch Lemma.Ir Lemma.Ir.AbsStep Lemma.Machine
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Execution
open Lemma.Link.QueryTable Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.eval eval.query.astep Lemma.Link.PlanRoom

variable {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}
    {ctx : context.Ctx} {rr : ReadReps} {h : heap.Heap} {gv : List Place}
    {R : Place → ARec} {loc : outcome.Place} {Φ : Ir.Frame} {t : Expr} {ks : List Expr}
    {word place dense witness stride : Usize} {more : alloc.vec.Vec outcome.Place}
    {N W L C U : Nat} {m : Lemma.Ir.Execution.Machine}

open Lemma.Link.HeapSpec Lemma.Link.Lists Lemma.Link.WorldEnsure Lemma.Ir.RecordJoin

/-- Charge the row frames using the list bound for this rule. The map search
    starts with an empty memo and keeps the original pending operands. -/
theorem StepAt.checked_body {M : Type} {host : storage.Storage M}
    {live : M → List Event → Prop} {entry lI cell header thunk flag item : Usize}
    {x l e : Expr} {bound : Nat} {state : M} {prior : List Event}
    (H : StepAt w w₀ A S ctx rr h gv R loc ⟨Φ,x⟩ N W L C)
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val l) (hb : x.bodyOp? = some (l,e))
    (cap : h.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom)
    (limits : SearchLimits w.ctx ⟨Φ,x⟩ m.bits word place dense witness
      (h.cells.val.length + 3 * L) 1 0 N L U)
    (initial : SearchLimits w.ctx ⟨Φ,x⟩ m.bits word place dense witness
      h.cells.val.length 0 more.val.length N L U)
    (space : 6 * (U + 3) ≤ bound) (pending : more.val.length + L ≤ bound)
    (room : bound + 2 ≤ Usize.max) (cells : (bound + 4) * 96 < 2 ^ (m.bits - 1))
    (items : max 65536 bound * 16 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    (thunks : L * thunk.val < 2 ^ (m.bits - 1))
    (payload : L * stride.val < 2 ^ (m.bits - 1))
    (bf : L * flag.val < 2 ^ (m.bits - 1)) (bi : L * item.val < 2 ^ (m.bits - 1))
    (b : MergeHost host m live word entry)
    (strict : StrictHost host m live)
    (rows : Collector Usize host m live heap.Heap.ids cell word header thunk 8)
    (fresh : FreshHost outcome.Place host m live place)
    (slots : SlotsAt outcome.Place host m live place)
    (reps : SlotsAt query.table.Rep host m live stride)
    (flags : SlotsAt Bool host m live flag) (candidates : SlotsAt Candidate host m live item)
    (choices : ChoiceHost host m live word place dense witness)
    (entries : FreshHost outcome.Entry host m live dense)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (physical : ∀ state prior, live state prior → StepBuffers host m state prior)
    (retains : ∀ state prior next n writes, live state prior →
      StepAction host m state prior next ⟨Φ,x⟩ n writes none → Passed m (prior ++ writes) →
      live next (prior ++ writes)) :
    lists.try_body_operator (steps_lists.FindBuffer.Blanket host) (SearchBuffer.Blanket host)
        (SearchStep.Blanket host) (plan.typing.Slot.Blanket query.table.Rep host)
        (plan.typing.Slot.Blanket Bool host) (plan.typing.Slot.Blanket Candidate host)
        ctx h ⟨ctx,rr⟩ loc lI more state ⦃ OperatorEnded m live prior
        (fun r => Lemma.Link.QueryLists.directBody ctx h ⟨ctx,rr⟩ loc lI more = Result.ok r ∧
          BodyPost ctx.program.exprs.nodes.val w A h gv ⟨Φ,x⟩ more r) ⦄ := by
  have capacity := limits.capacity
  have sizes : ∀ ρ ∈ gv, (R ρ).rep.size ≤ bound := fun ρ mem =>
    (given_size H.reps.reps ρ mem).trans (by omega)
  refine b.checked_body strict rows fresh slots reps flags candidates width here paid
    H.reps.env.fam H.reps H.place hl hb cap (by omega) sizes room cells items bytes ?_ ?_
  · intro hn id v ts P
    have good := H.reps.goods _ P.list
    have fixed : ¬ MayBePresent w₀ ⟨Φ,l⟩ := fun p => hn ((H.seen.top good).mpr p)
    have len : ts.length ≤ L := by
      rw [← listLen_of_asList P.elems]
      exact H.bounds.list (π := ⟨Φ,x⟩) (H.seen.made (H.sets _ P.list))
        (.inl ⟨fixed,.inl ⟨v,rfl,H.seen.out good ((P.pin _).mpr rfl)⟩⟩)
    have fit := fun k => Nat.mul_le_mul_right k len
    refine ⟨(Nat.add_le_add_left len _).trans pending,by omega,
      lt_of_le_of_lt (fit _) thunks,lt_of_le_of_lt (fit _) payload,
      lt_of_le_of_lt (fit _) bf,lt_of_le_of_lt (fit _) bi,?_⟩
    intro _ i he
    exact H.body_space P he (limits.smaller_search (by omega) (le_refl 1))
      (by omega) b choices strict entries width physical retains
  · intro _ s xs src empty active grants S
    exact choices.checked_search strict b entries width active grants S src more empty hmore
      (H.bounds.search_space S ⟨H.seen,(fun h => nomatch h),H.sets,by simp⟩ H.made initial)
      physical retains

end Lemma.Size
