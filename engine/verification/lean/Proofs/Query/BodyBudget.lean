module
public import Proofs.Query.BodyChecked
public import Proofs.Query.RustLists1EwSpec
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
    {word place dense witness stride : Usize} {more : alloc.vec.Vec outcome.Place}
    {N W L C U : Nat} {m : Lemma.Ir.Execution.Machine}

open Lemma.Link.HeapSpec Lemma.Link.Lists Lemma.Link.WorldEnsure Lemma.Ir.RecordJoin

theorem SearchLimits.smaller_search {ctx : Lemma.Ir.Ctx} {π : Place} {bits base n fixed used pending : Nat}
    (limits : SearchLimits ctx π bits word place dense witness base fixed pending N L U)
    (le : n ≤ base) (few : used ≤ fixed) :
    SearchLimits ctx π bits word place dense witness n used pending N L U where
  program := limits.program
  request := limits.request
  layout := limits.layout
  capacity := by have := limits.capacity; omega
  operands := limits.operands
  count := limits.count
  cells := limits.cells
  items := limits.items
  places := limits.places
  pool := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) limits.pool
  memo := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) limits.memo
  words := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) limits.words
  pendingBytes := limits.pendingBytes

/-- Each elementwise search pays for the actual heap after frame construction.
    The memo starts with just the known list. -/
theorem StepAt.body_space {M : Type} {host : storage.Storage M}
    {live : M → List Event → Prop} {entry lI vI eI : Usize} {bound : Nat}
    {v : Value} {ts : List Thunk} {x l e : Expr}
    (H : StepAt w w₀ A S ctx rr h gv R loc ⟨Φ,x⟩ N W L C)
    (P : ListAt w A ⟨ctx,⟨ctx,rr⟩,loc,{loc with expr := lI}⟩ h gv R Φ x l vI v ts)
    (he : ExprRep ctx.program.exprs.nodes.val eI.val e)
    (limits : SearchLimits w.ctx ⟨Φ,x⟩ m.bits word place dense witness
      (h.cells.val.length + 3 * ts.length) 1 0 N L U)
    (space : 6 * U ≤ bound)
    (b : MergeHost host m live word entry)
    (choices : ChoiceHost host m live word place dense witness)
    (strict : StrictHost host m live) (entries : FreshHost outcome.Entry host m live dense)
    (width : m.bits = Usize.numBits)
    (physical : ∀ state prior, live state prior → StepBuffers host m state prior)
    (retains : ∀ state prior next n writes, live state prior →
      StepAction host m state prior next ⟨Φ,x⟩ n writes none → Passed m (prior ++ writes) →
      live next (prior ++ writes)) :
    BodySpace host m live bound w A ⟨ctx,⟨ctx,rr⟩,loc,{loc with expr := lI}⟩ h gv R Φ x l vI v eI := by
  intro tv pv h1 call Q
  obtain ⟨grow,_,_⟩ := spec_out (element_places_spec H.reps.env.wf.2.2.1 H.reps.env.wf.1.1
    P.room loc vI eI P.val P.elems H.place.rep.1 H.place.rep.2 he) call
  have fit := limits.smaller_search grow.2.2.1 (le_refl 1)
  have seen : Searched w w₀ A S ⟨Φ,x⟩ (modeOf' .Values) gv (ewF ⟨Φ,l⟩ v) :=
    ⟨H.seen,(fun h => nomatch h),H.sets,fun e' mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact H.sets _ P.list⟩
  constructor
  · intro dst growth
    obtain ⟨finite,cost⟩ := H.bounds.runs (seen.seen.made H.made) (fixed_trial Q seen)
    have tree := (treeCost_le Q seen finite).trans cost
    have size := (growth _ (node_grow Q seen)).size
    change dst.cells.val.length ≤ h1.cells.val.length + _ at size
    exact (Nat.mul_le_mul_left 6 (size.trans ((Nat.add_le_add_left tree _).trans
      ((Nat.le_add_right _ _).trans fit.capacity)))).trans space
  · intro t xs here paid
    exact choices.checked_search strict b entries width here paid Q _ _ rfl (by simp)
      (H.bounds.search_space Q seen H.made fit) physical retains

end Lemma.Size
