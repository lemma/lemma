module
public import Proofs.Reasons.ScopeAdd
public import Proofs.Reasons.PositionHistory
public import Proofs.Heap.Bind
public import Proofs.Heap.Slots

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.PositionWriter

open HeapSpec plan.scope_reasons

variable {M : Type} {w : PositionWriter M}
  {rp : ir.program.Program} {ra : ir.annotations.Annotations}

def Tracks (w : PositionWriter M) (out : Positions) (direct : Enqueued Unit)
    (run : M → Enqueued M) : Prop :=
  ∀ result, direct = ok (result,()) → ∃ v, result = .Ok v ∧ w.Follows out v run

theorem Tracks.read {out : Positions} {α : Type} {x : Result α}
    {left : α → Enqueued Unit} {right : M → α → Enqueued M}
    (tail : ∀ a, x = ok a → w.Tracks out (left a) (fun s => right s a)) :
    w.Tracks out (Std.bind x left) (fun s => Std.bind x (right s)) := by
  intro result direct
  obtain ⟨a,step,more⟩ := (bind_eq_ok ..).mp direct
  simp only [step,bind_ok]
  exact tail a step result more

theorem Tracks.bind {out : Positions} {op : Enqueued Unit} {run : M → Enqueued M}
    {left : core.result.Result Positions eval.storage.Stop × Unit → Enqueued Unit}
    {right : core.result.Result Positions eval.storage.Stop × M → Enqueued M}
    (first : w.Tracks out op run)
    (stops : ∀ reason s, right (.Err reason,s) = ok (.Err reason,s))
    (tail : ∀ v, op = ok (.Ok v,()) → w.Tracks v (left (.Ok v,())) (fun s => right (.Ok v,s))) :
    w.Tracks out (Std.bind op left) (fun s => Std.bind (run s) right) := by
  intro result direct
  obtain ⟨⟨r,⟨⟩⟩,step,more⟩ := (bind_eq_ok ..).mp direct
  obtain ⟨mid,rfl,observed⟩ := first r step
  obtain ⟨v,eq,rest⟩ := tail mid step result more
  refine ⟨v,eq,observed.thenRun rest ?_ ?_⟩
  · intro s next made
    simp only [made,bind_ok]
  · intro s next reason denied
    simp only [denied,bind_ok,stops]

theorem tracks_stay (w : PositionWriter M) (out : Positions) :
    w.Tracks out (ok (.Ok out,())) (fun s => ok (.Ok out,s)) := by
  intro result direct
  exact ⟨out,(congrArg Prod.fst (ok_injective direct)).symm,w.stays out⟩

open plan.reports

private def enqueue (w : PositionWriter M) (q : Positions) (child : plan.occurrences.Occurrence)
    (source : alloc.vec.Vec Usize) (k : Usize) (s : M) : Enqueued M := do
  let (result, mid) ← ReportBuffer.Blanket.child_path w.host s source.deref k
  match result with
  | .Err reason => ok (.Err reason,mid)
  | .Ok path =>
    let (answer, final, buffer) ← ReportBuffer.Blanket.position w.host mid q
      ⟨child.expr,child.ann,child.in_body,true,path⟩
    match answer with
    | .Err reason => ok (.Err reason,final)
    | .Ok _ => ok (.Ok buffer,final)

private theorem children_unfold (inst : ReportBuffer M) (q : Positions) (next : Usize)
    (s : M) (i : Usize) (b : Bool) (a : plan.AnnRef) (node : ir.program.Node) (count k : Usize) :
    enqueue_children_loop inst ra q next s i b a node count k = (do
      let action ← enqueue_children_loop.body inst ra next i b a node count q s k
      match action with
      | .cont t => enqueue_children_loop inst ra t.1 next t.2.1 i b a node count t.2.2
      | .done x => ok x) := by
  unfold enqueue_children_loop
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

theorem tracks_children (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (q : Positions) (next i : Usize)
    (b : Bool) (a : plan.AnnRef) (node : ir.program.Node) (count k : Usize) :
    w.Tracks q (enqueue_children_loop directReports ra q next () i b a node count k)
      (fun s => enqueue_children_loop (ReportBuffer.Blanket w.host) ra q next s i b a node count k) := by
  rw [children_unfold]
  conv => arg -1; ext s; rw [children_unfold]
  by_cases more : k < count
  · obtain ⟨j,inc,step⟩ := usize_add_ok (x := k) (y := 1#usize) (by scalar_tac)
    simp only [enqueue_children_loop.body,more,ite_true,Std.bind_assoc,inc,bind_ok]
    apply Tracks.read
    intro found read
    cases found with
    | none => simp only [bind_ok]; exact w.tracks_stay q
    | some item =>
      simp only [Std.bind_assoc]
      apply Tracks.read
      intro parent located result direct
      obtain ⟨v,copy,contents⟩ := Lemma.Proofs.spec_imp_exists (to_vec_usize_spec parent.path.deref)
      have same : v = parent.path := by
        apply alloc.vec.Vec.ext
        rw [contents,Lemma.Proofs.deref_val]
      subst v
      simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.child_path,
        plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.position,copy,Std.bind_assoc,
        uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at direct
      obtain ⟨path,extended,more⟩ := (bind_eq_ok ..).mp direct
      obtain ⟨mid,push,tail⟩ := (bind_eq_ok ..).mp more
      have first : w.Follows q mid (enqueue w q item parent.path k) := by
        apply child (pos := ⟨item.expr,item.ann,item.in_body,true,path⟩) physical width extended push
        · intro state reason s failed
          simp [enqueue,failed,bind_ok,uncurry]
        · intro state s made res last cells written
          cases res <;> simp [enqueue,made,written,bind_ok,uncurry]
      obtain ⟨last,eq,rest⟩ := tracks_children physical width mid next i b a node count j result tail
      refine ⟨last,eq,first.thenRun rest ?_ ?_⟩
      · intro state s call
        unfold enqueue at call
        obtain ⟨⟨r,z⟩,copied,after⟩ := (bind_eq_ok ..).mp call
        cases r with
        | Err => cases ok_injective after
        | Ok path =>
          obtain ⟨⟨r,t,queue⟩,wrote,done⟩ := (bind_eq_ok ..).mp after
          cases r with
          | Err => cases ok_injective done
          | Ok =>
            cases ok_injective done
            simp [copied,wrote,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro state s reason call
        unfold enqueue at call
        obtain ⟨⟨r,z⟩,copied,after⟩ := (bind_eq_ok ..).mp call
        cases r with
        | Err =>
          cases ok_injective after
          simp [copied,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        | Ok path =>
          obtain ⟨⟨r,t,queue⟩,wrote,done⟩ := (bind_eq_ok ..).mp after
          cases r with
          | Ok => cases ok_injective done
          | Err =>
            cases ok_injective done
            simp [copied,wrote,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
  · simp only [enqueue_children_loop.body,more,ite_false,bind_ok]
    exact w.tracks_stay q
termination_by Usize.max - k.val
decreasing_by scalar_tac

end Lemma.Link.SC.PositionWriter
