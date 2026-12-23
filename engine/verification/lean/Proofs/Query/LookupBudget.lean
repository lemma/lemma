module
public import Proofs.Query.LookupChecked
public import Proofs.Query.SearchBudget
public import Proofs.Query.SizeAStepAt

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
    {N W L C U : Nat} {m : Lemma.Ir.Execution.Machine}
    {word place dense witness stride : Usize} {more : alloc.vec.Vec outcome.Place}

/-- The lookup uses the table present at this step. Only a pinned table
can be scanned. Its rows are bounded by the list length charged to this
rule, even when every key place is missing. -/
theorem StepAt.lookup_space (H : StepAt w w₀ A S ctx rr h gv R loc ⟨Φ,.lookup t ks⟩ N W L C)
    (limits : SearchLimits w.ctx ⟨Φ,.lookup t ks⟩ m.bits word place dense witness
      h.cells.val.length 0 more.val.length N L U)
    (inputs : (3 * U + 4) * stride.val < 2 ^ (m.bits - 1)) :
    LookupRoom m place stride w gv R Φ t ks (3 * U + 4) ∧
    SearchSpace (lookup_searchAt H.reps H.place) m.bits word place dense witness more U := by
  refine ⟨?_, H.bounds.search_space (lookup_searchAt H.reps H.place)
    ⟨H.seen,(fun h => nomatch h),H.sets,by simp⟩ H.made limits⟩
  have cap := limits.capacity
  have size := limits.cells
  have smaller := lt_of_le_of_lt (Nat.mul_le_mul_right 96 (Nat.le_succ (3 * U + 5))) size
  refine ⟨?_,?_,?_,limits.count,smaller,?_,?_,inputs⟩
  · obtain ⟨d,Γ,a,occ⟩ := good_placeTyW H.place.good
    rcases occ_hasExpr occ.1 with found | ⟨m,u,eq⟩
    · have large := ((Program.largest_spec H.reps.env.rep.1.2.2.1).2.2 _ found).1
      change ks.length + 1 ≤ w.ctx.prog.largest at large
      have total := limits.program
      unfold planWork Program.size at total
      omega
    · cases eq
  · intro ρ member
    have := given_size H.reps.reps ρ member
    omega
  · intro member pinned rows possible
    have good := H.reps.goods _ member
    have fixed : ¬ MayBePresent w₀ ⟨Φ,t⟩ := fun p => pinned ((H.seen.top good).mpr p)
    have len : rows.length ≤ L :=
      H.bounds.list (π := ⟨Φ,.lookup t ks⟩) (o := .val (.keyed rows))
        (H.seen.made (H.sets _ member)) (.inl ⟨fixed,.inl ⟨_,rfl,H.seen.out good possible⟩⟩)
    have limit := limits.operands
    rw [Nat.mul_add,Nat.mul_one] at limit
    omega
  · have items := limits.items
    clear * - items size
    omega
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) limits.places

/-- The caller needs byte ceilings for this invocation and a host that
retains completed steps. The branch and table bounds come from the rule. -/
theorem StepAt.checked_lookup {M : Type} {host : storage.Storage M}
    {live : M → List Event → Prop} {state : M} {prior : List Event} {entry : Usize}
    (H : StepAt w w₀ A S ctx rr h gv R loc ⟨Φ,.lookup t ks⟩ N W L C)
    (limits : SearchLimits w.ctx ⟨Φ,.lookup t ks⟩ m.bits word place dense witness
      h.cells.val.length 0 more.val.length N L U)
    (inputs : (3 * U + 4) * stride.val < 2 ^ (m.bits - 1))
    (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place) (reps : SlotsAt eval.query.table.Rep host m live stride)
    (limbs : FreshHost U32 host m live 4#usize)
    (choices : ChoiceHost host m live word place dense witness)
    (strict : StrictHost host m live) (entries : FreshHost outcome.Entry host m live dense)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (cap : h.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom)
    (physical : ∀ state prior, live state prior → StepBuffers host m state prior)
    (retains : ∀ state prior next n writes, live state prior →
      StepAction host m state prior next ⟨Φ,.lookup t ks⟩ n writes none → Passed m (prior ++ writes) →
      live next (prior ++ writes)) :
    lists.try_lookup (SearchBuffer.Blanket host) (SearchStep.Blanket host)
      (plan.typing.Slot.Blanket eval.query.table.Rep host) (plan.premises.TableBuffer.Blanket U32 host)
      ctx h ⟨ctx,rr⟩ loc more state
      ⦃ LookupEnded m live prior w A ⟨ctx,rr⟩ h gv loc ⟨Φ,.lookup t ks⟩ ⟨Φ,t⟩ more ⦄ := by
  obtain ⟨decision,search⟩ := H.lookup_space (m := m) (more := more) limits inputs
  exact b.checked_lookup slots reps limbs choices strict entries width here paid H.reps H.place
    cap hmore decision search physical retains

end Lemma.Size
