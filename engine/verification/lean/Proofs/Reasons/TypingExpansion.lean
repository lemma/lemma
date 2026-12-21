module
public import Proofs.Reasons.TypingEnqueue
public import Proofs.Reasons.ScopeSequence
public import Proofs.Reasons.TypingNoTypeExpand

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.DiscoveryWriter

open HeapSpec plan.typing_reasons plan.reports

variable {types : List Ir.Ty} {source : Pending} {M : Type} {w : DiscoveryWriter M}

theorem pushes_part (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (members : eval.table.KeyTable) (rp : ir.program.Program)
    (q : PendingQueue) (parent index expr : Usize)
    (ready : OperandWrites members rp source.scope none expr)
    (hit : q.val[parent.val]? = some source)
    (rep : List.Forall₂ TyRep source.scope.binders.val types)
    (room : source.scope.binders.val.length < Usize.max) :
    w.Pushes types q (enqueue_part directReports () members rp q parent index expr)
      (fun state => enqueue_part (ReportBuffer.Blanket w.host) state members rp q parent index expr) := by
  simp only [enqueue_part,alloc.vec.Vec.index_slice_index,vec_idx parent hit,bind_ok]
  apply Pushes.inference ready
  · typing_stop
  intro o call
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  by_cases missing : core.option.Option.is_none o = true
  · simp only [missing,ite_true]
    exact pushes_child physical width q parent index expr none source.alive hit rep room
  · simp only [missing]
    exact w.stay q ()

private theorem unfold_parts (inst : ReportBuffer M) (s : M) (members : eval.table.KeyTable)
    (rp : ir.program.Program) (q : PendingQueue) (parent : Usize) (node : ir.program.Node)
    (count i : Usize) :
    enqueue_parts_loop inst s members rp q parent node count i = (do
      let action ← enqueue_parts_loop.body inst members rp parent node count s q i
      match action with
      | .cont t => enqueue_parts_loop inst t.1 members rp t.2.1 parent node count t.2.2
      | .done result => ok result) := by
  unfold enqueue_parts_loop
  rw [loop.eq_def]
  congr 1
  funext a
  cases a <;> rfl

theorem pushes_parts (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (members : eval.table.KeyTable) (rp : ir.program.Program)
    (q : PendingQueue) (parent : Usize) (node : ir.program.Node) (count i : Usize)
    (ready : ∀ i, i < count → ∀ e, plan.occurrences.part node i = ok e →
      OperandWrites members rp source.scope none e)
    (hit : q.val[parent.val]? = some source)
    (rep : List.Forall₂ TyRep source.scope.binders.val types)
    (room : source.scope.binders.val.length < Usize.max) :
    w.Pushes types q (enqueue_parts_loop directReports () members rp q parent node count i)
      (fun state => enqueue_parts_loop (ReportBuffer.Blanket w.host) state members rp q parent node count i) := by
  rw [unfold_parts]
  conv => arg -1; ext state; rw [unfold_parts]
  by_cases more : i < count
  · obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    simp only [enqueue_parts_loop.body,more,ite_true,Std.bind_assoc,inc,bind_ok]
    apply Pushes.read
    intro expr read
    have part := pushes_part (w := w) physical width members rp q parent i expr (ready i more expr read) hit rep room
    apply Pushes.bind part
    · typing_stop
    rintro ⟨⟩ mid call
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    obtain ⟨v,items,eq,append,-⟩ := part _ mid call
    have access : mid.val[parent.val]? = some source := by
      rw [append,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1,hit]
    exact pushes_parts physical width members rp mid parent node count j ready access rep room
  · simp only [enqueue_parts_loop.body,more,ite_false,bind_ok]
    exact w.stay q ()
termination_by count.val - i.val
decreasing_by scalar_tac

theorem pushes_expand (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (members : eval.table.KeyTable) (rp : ir.program.Program)
    (q : PendingQueue) (parent : Usize) (ready : ExpansionReady members rp source)
    (hit : q.val[parent.val]? = some source)
    (rep : List.Forall₂ TyRep source.scope.binders.val types)
    (room : source.scope.binders.val.length < Usize.max) :
    w.Pushes types q (expand directReports () members rp q parent)
      (fun state => expand (ReportBuffer.Blanket w.host) state members rp q parent) := by
  obtain ⟨node,nodeAt,op,body,checks⟩ := ready
  simp only [expand,enqueue_parts,Std.bind_assoc,alloc.vec.Vec.index_slice_index,vec_idx parent hit,
    vec_idx source.expr nodeAt,body,bind_ok]
  cases op with
  | none =>
    apply Pushes.read
    intro count length
    apply Pushes.bind (pushes_parts physical width members rp q parent node count 0#usize
      (checks count length) hit rep room)
    · typing_stop
    rintro ⟨⟩ mid call
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    exact w.stay _ _
  | some pair =>
    rcases pair with ⟨l,b⟩
    obtain ⟨operand,inner⟩ := checks
    apply Pushes.inference operand
    · typing_stop
    intro value call
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    cases value with
    | none =>
      apply Pushes.bind (pushes_child physical width _ _ _ _ _ _ hit rep room)
      · typing_stop
      rintro ⟨⟩ mid result
      simp only [uncurry,bind_ok]
      exact w.stay _ _
    | some ty =>
      apply Pushes.read
      intro base element
      cases base with
      | none => exact w.stay _ _
      | some head =>
        apply Pushes.inference (inner ty call head element)
        · typing_stop
        intro bodyTy inferred
        simp only [uncurry,bind_ok]
        split
        · apply Pushes.bind (pushes_child physical width _ _ _ _ _ _ hit rep room)
          · typing_stop
          rintro ⟨⟩ mid result
          simp only [uncurry,bind_ok]
          exact w.stay _ _
        · exact w.stay _ _

end Lemma.Link.SC.DiscoveryWriter
