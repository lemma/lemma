module
public import Proofs.Query.KeyChecked
public import Proofs.Query.BodyBudget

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
open Lemma.Link.HeapSpec Lemma.Link.Lists Lemma.Link.WorldEnsure Lemma.Ir.RecordJoin

/-- Unique and index share the scan and first-witness memo. The final search
    extends the allocation history of both, including the deduplicated keys. -/
theorem StepAt.checked_keyed {M : Type} {host : storage.Storage M}
    {live : M → List Event → Prop} {entry lI cell item header size : Usize}
    {x : Expr} {flag : Bool} {cost budget bound : Nat} {s : M} {prior : List Event}
    (H : StepAt w w₀ A S ctx rr h gv R loc ⟨Φ,x⟩ N W L C)
    (hx : (x = .unique t ∧ flag = false) ∨ (x = .index t ∧ flag = true))
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val t)
    (cap : h.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom)
    (layout : KeyRoom m place stride dense witness w ⟨ctx,rr⟩ h gv R Φ t cost budget bound)
    (limits : SearchLimits w.ctx ⟨Φ,x⟩ m.bits word place dense witness
      (h.cells.val.length + 6 * budget) budget more.val.length N L U)
    (b : MergeHost host m live word entry)
    (strict : StrictHost host m live) (slots : SlotsAt outcome.Place host m live place)
    (reps : SlotsAt query.table.Rep host m live stride)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (outcomes : SlotsAt outcome.Outcome host m live witness)
    (entries : SlotsAt outcome.Entry host m live dense)
    (choices : ChoiceHost host m live word place dense witness)
    (fresh : FreshHost outcome.Entry host m live dense)
    (width : m.bits = Usize.numBits) (here : live s prior) (paid : Passed m prior)
    (physical : ∀ state prior, live state prior → StepBuffers host m state prior)
    (retains : ∀ state prior next n writes, live state prior →
      StepAction host m state prior next ⟨Φ,x⟩ n writes none → Passed m (prior ++ writes) →
      live next (prior ++ writes)) :
    lists.try_keyed (SearchBuffer.Blanket host) (SearchStep.Blanket host)
      (eval.cells.RowBuffer.Blanket host) (eval.cells.FrameBuffer.Blanket host)
      (plan.typing.Slot.Blanket query.table.Rep host) (plan.typing.Slot.Blanket outcome.Entry host)
      h ⟨ctx,rr⟩ loc lI more s ⦃ r => ∃ xs, Addressable m.bits xs ∧
        ((live r.2.2.2 (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
          directKeyed h ⟨ctx,rr⟩ loc lI more = Result.ok (r.1,r.2.1,r.2.2.1) ∧
          KeyedPost ctx.program.exprs.nodes.val w A h gv ⟨Φ,x⟩ ⟨Φ,t⟩ more (r.1,r.2.1,r.2.2.1)) ∨
        ∃ reason, r.1 = .Err (.Stop reason) ∧ GrowthStop m (prior ++ xs) reason ∧
          reason = .Refused ∧ ∃ before bytes after, xs = before ++ .allocate bytes :: after ∧
            m.grants (prior ++ before) bytes = false) ⦄ := by
  refine spec_mono (keyed_with_storage
    (b.key_calls strict slots reps rows outcomes entries width H.reps layout ?_)
    (ScanActive.start here paid) H.reps.env.fam H.reps H.place hl hx cap) ?_
  · intro dst ds F added len given q state xs active grants
    have seen : Searched w w₀ A S ⟨Φ,x⟩ (modeOf' .Pass) gv F :=
      ⟨H.seen,(fun h => nomatch h),H.sets,fun e mem => H.sets _ (given e mem)⟩
    exact choices.checked_search strict b fresh width active grants q _ _ (by rw [deref_val]) hmore
      (H.bounds.search_space q seen H.made (limits.smaller_search added len)) physical retains
  · rintro r (⟨⟨xs,ax,active,grants⟩,post⟩ | ⟨reason,no,xs,ax,stop⟩)
    · exact ⟨xs,ax,.inl ⟨active,grants,post⟩⟩
    · exact ⟨xs,ax,.inr ⟨reason,no,stop,stop.denied paid ax⟩⟩

end Lemma.Size
