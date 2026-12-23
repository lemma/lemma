module
public import Proofs.Query.LookupDispatch
public import Proofs.Query.SearchChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Merge QueryLists QuerySearch QueryDecide Lemma.eval PlanRoom QueryTable
open Lemma.eval.query.table Lemma.eval.query.astep Lemma.eval.query.astep.lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place stride : Usize} {bound : Nat}
    {w : Late.World} {A : Annotations} {look : Look} {loc : outcome.Place}
    {h : heap.Heap} {gv : List Place} {R : Place → ARec}
    {Φ : Frame} {t : Expr} {ks : List Expr}

open AbsStep QueryDepthW QueryDepthW.Family RecordJoin

/-- A decision followed by a search uses one allocation history.
Only an explicit refusal can interrupt a step within its layouts. -/
def LookupEnded (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (w : Late.World) (A : Annotations) (look : Look) (h : heap.Heap) (gv : List Place)
    (loc : outcome.Place) (π table : Place) (more : alloc.vec.Vec outcome.Place) :
    core.result.Result AResult Halt × heap.Heap × alloc.vec.Vec outcome.Place × M → Prop
  | (r,dst,ms,next) => ∃ xs, Addressable m.bits xs ∧
      ((live next (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
        directLookup look.ctx h look loc more = ok (r,dst,ms) ∧
        LookupPost look.ctx.program.exprs.nodes.val w A h gv π table more (r,dst,ms)) ∨
      ∃ reason, r = .Err (.Stop reason) ∧ GrowthStop m (prior ++ xs) reason ∧
        reason = .Refused ∧ ∃ before bytes after, xs = before ++ .allocate bytes :: after ∧
          m.grants (prior ++ before) bytes = false)

variable {more : alloc.vec.Vec outcome.Place}

/-- The lookup proof permits the actual result of any completed search
over the current table, including an exhausted search or a missing key. -/
theorem lookup_handoff (fam : FamWorld w A) (env : RepsAt w A look h gv R)
    (atPlace : PlaceAt w A look.ctx.program.exprs.nodes.val h loc ⟨Φ,.lookup t ks⟩)
    (cap : h.cells.val.length ≤ heapRoom)
    (decision : lookup_decision directIds (lookupDirectSlot outcome.Place) directReps SortHost.direct.limbs
      look.ctx h look loc () = ok (.Ok none,()))
    {r : core.result.Result Gathered Halt} {dst : heap.Heap} {ms : alloc.vec.Vec outcome.Place}
    (post : SearchPost (lookup_searchAt env atPlace).loop more (r,dst,ms)) :
    LookupPost look.ctx.program.exprs.nodes.val w A h gv ⟨Φ,.lookup t ks⟩ ⟨Φ,t⟩ more
      (match r with
        | .Ok g => (.Ok ⟨g.rep,g.reads⟩,dst,ms)
        | .Err reason => (.Err reason,dst,ms)) := by
  obtain ⟨result,call,_,sem⟩ := spec_imp_exists (lookup_after fam env atPlace cap
    (fun _ => ok (r,dst,ms)) (fun _ _ => by rw [spec_ok]; exact post))
  unfold lookupAfter at call
  erw [decision,bind_ok] at call
  cases r <;> simp only [uncurry,bind_ok,Gathered.into_result] at call <;> cases ok_injective call <;> exact sem

theorem MergeHost.checked_lookup {dense witness : Usize} {W : Nat}
    (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place) (reps : SlotsAt Rep host m live stride)
    (limbs : FreshHost U32 host m live 4#usize)
    (choices : ChoiceHost host m live word place dense witness)
    (strict : StrictHost host m live) (entries : FreshHost outcome.Entry host m live dense)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : RepsAt w A look h gv R)
    (atPlace : PlaceAt w A look.ctx.program.exprs.nodes.val h loc ⟨Φ,.lookup t ks⟩)
    (cap : h.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom)
    (layout : LookupRoom m place stride w gv R Φ t ks bound)
    (space : SearchSpace (lookup_searchAt env atPlace) m.bits word place dense witness more W)
    (physical : ∀ state prior, live state prior → StepBuffers host m state prior)
    (retains : ∀ state prior next n writes, live state prior →
      StepAction host m state prior next ⟨Φ,.lookup t ks⟩ n writes none → Passed m (prior ++ writes) →
      live next (prior ++ writes)) :
    try_lookup (SearchBuffer.Blanket host) (SearchStep.Blanket host)
      (plan.typing.Slot.Blanket Rep host) (plan.premises.TableBuffer.Blanket U32 host)
      look.ctx h look loc more state
      ⦃ LookupEnded m live prior w A look h gv loc ⟨Φ,.lookup t ks⟩ ⟨Φ,t⟩ more ⦄ := by
  obtain ⟨xs,sx,mid,⟨decision,call,active,grants,direct,_⟩ | ⟨reason,call,stop⟩⟩ :=
    b.lookup_dispatch slots reps limbs width here paid env.env.fam env atPlace cap layout
  all_goals unfold try_lookup
  · rw [call,bind_ok]
    rcases decision with (_|answer) | err
    · simp only [uncurry,QueryWorld.branch_ok',bind_ok,lift]
      obtain ⟨⟨res,dst,ms,next⟩,run,ys,sy,post⟩ := spec_imp_exists
        (choices.checked_search strict b entries width active grants (lookup_searchAt env atPlace)
          (Array.to_slice (Std.Array.empty outcome.Entry)) more rfl hmore space physical retains)
      rw [run,bind_ok]
      rcases post with ⟨current,passed,replay,_,post⟩ | ⟨reason,rfl,stop,_⟩
      · have result := lookup_handoff env.env.fam env atPlace cap direct post
        have ordinary : directSearch h look loc .Pass (Array.to_slice (Std.Array.empty outcome.Entry))
            more = ok (res,dst,ms) := by
          unfold directSearch
          change try_search _ _ h look loc .Pass _ more () = _ at replay
          rw [replay,bind_ok]
          rfl
        cases res <;> simp only [uncurry, QueryWorld.branch_ok', QueryWorld.branch_err',
          QueryWorld.from_residual_err', bind_ok, Gathered.into_result, spec_ok]
        all_goals
          refine ⟨_,sx.append sy,.inl ?_⟩
          rw [← List.append_assoc]
          refine ⟨current,passed,?_,result⟩
          rw [direct_lookup]
          unfold lookupAfter
          erw [direct,bind_ok]
          simp only [uncurry,ordinary,bind_ok,Gathered.into_result]
      · simp only [uncurry,QueryWorld.branch_err',QueryWorld.from_residual_err',bind_ok,spec_ok]
        rw [List.append_assoc] at stop
        exact ⟨_,sx.append sy,.inr ⟨reason,rfl,stop,stop.denied paid (sx.append sy)⟩⟩
    all_goals
      obtain ⟨result,original,_,post⟩ := spec_imp_exists
        (lookup_motion env.env.fam env atPlace cap hmore)
      have same := original
      rw [direct_lookup] at original
      unfold lookupAfter at original
      erw [direct,bind_ok] at original
      cases ok_injective original
      simp only [uncurry, QueryWorld.branch_ok', QueryWorld.branch_err',
        QueryWorld.from_residual_err',bind_ok,spec_ok]
      exact ⟨xs,sx,.inl ⟨active,grants,same,post⟩⟩
  · rw [call,bind_ok]
    simp only [uncurry,QueryWorld.branch_err',QueryWorld.from_residual_err',bind_ok,spec_ok]
    exact ⟨xs,sx,.inr ⟨reason,rfl,stop,stop.denied paid sx⟩⟩

end Lemma.Ir.Execution
