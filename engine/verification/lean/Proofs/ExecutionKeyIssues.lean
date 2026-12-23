module
public import Proofs.ExecutionStated
public import Proofs.ExecutionMergeSources
public import Proofs.Steps.KeyedRaiseAllR

/-! A keyed diagnostic stores each distinct cause once. An allocation
refusal can follow a successful source write or index insertion. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

abbrev IssueCost (base bound values : Nat) :=
  KeyIssueWrites values (StrictWrites base 0) (fun n => Collection bound n 8)
    (fun xs => ∃ k ≤ bound, MergeWrites k xs)
    (fun n xs => ∃ k ≤ bound, Collection k n 8 xs)

theorem issue_layout {base bound values bits work writes}
    (c : IssueCost base bound values writes) (start : base ≤ bound) (le : bound ≤ work)
    (few : values ≤ work) (room : (work + 3) * 96 < 2 ^ (bits - 1))
    (items : max 65536 work * 16 < 2 ^ (bits - 1)) :
    Addressable bits writes := by
  induction c with
  | empty => simp [Addressable]
  | owner w => exact w.layout (start.trans le) (by omega) room items
  | cause small w => exact w.layout (by omega) (by omega)
  | keep w =>
    obtain ⟨_,lt,h⟩ := w
    exact h.layout (by omega) (by omega)
  | finish small w =>
    obtain ⟨_,lt,h⟩ := w
    exact h.layout (by omega) (by omega)
  | append _ _ left right => exact Addressable.append left right

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {prior : List Event} {base : heap.Heap} {ctx : context.Ctx}
    {f : Usize} {Φ : Frame} {bound values : Nat}

private def Running (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (n bound values : Nat) (s : M) : Prop :=
  ∃ xs, IssueCost n bound values xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs)

private def Stopped (m : Machine) (prior : List Event)
    (n bound values : Nat) (reason : storage.Stop) : Prop :=
  ∃ xs, IssueCost n bound values xs ∧ GrowthStop m (prior ++ xs) reason

private theorem issue_write {n : Nat} {xs ys : List Event} {h out : heap.Heap} {id : Usize}
    {s : M} {call : Result (core.result.Result Usize storage.Stop × heap.Heap × M)}
    (priorCost : IssueCost n bound values xs) (cost : IssueCost n bound values ys)
    (effect : (call = ok (.Ok id,out,s) ∧ live s (prior ++ xs ++ ys) ∧ Passed m (prior ++ xs ++ ys)) ∨
      ∃ reason, call = ok (.Err reason,h,s) ∧ GrowthStop m (prior ++ xs ++ ys) reason) :
    Issued (Running m live prior n bound values) (Stopped m prior n bound values)
      (do let (r,dst,t) ← call; ok (r,t,dst)) h id out := by
  cases effect with
  | inl done =>
    obtain ⟨eq,here⟩ := done
    exact ⟨s,.inl ⟨by simp [eq,uncurry],_,priorCost.append cost,by rwa [← List.append_assoc]⟩⟩
  | inr denied =>
    obtain ⟨reason,eq,stop⟩ := denied
    exact ⟨s,.inr ⟨reason,by simp [eq,uncurry],_,priorCost.append cost,by rwa [← List.append_assoc]⟩⟩

private def issueBuffer (b : StrictHost host m live) (width : m.bits = Usize.numBits)
    (valid : WfHeap ctx.program.exprs.nodes.val base)
    (frame : FrameRep ctx.program.exprs.nodes.val base f.val Φ)
    (first : base.cells.val.length + 4 ≤ Usize.max) (room : bound + 2 ≤ Usize.max)
    (prior : List Event) (values : Nat) : IssueHost M ctx base f bound values where
  table := table.IndexBuffer.Blanket host
  issues := keyed.IssueBuffer.Blanket host
  live := Running m live prior base.cells.val.length bound values
  stop := Stopped m prior base.cells.val.length bound values
  owner := by
    rintro s x out ⟨xs,cost,here,paid⟩ call
    obtain ⟨_,charge,next,effect⟩ := b.subject width here paid valid frame first call 0
    exact issue_write cost (.owner charge) effect
  start := by
    rintro s t ⟨xs,cost,here,paid⟩ call
    obtain ⟨next,⟨get,done⟩ | ⟨reason,get,bytes,denied⟩⟩ :=
      checked_new_index b.merge.slots here paid width call
    all_goals have total := cost.append (.keep ⟨bound,le_rfl,.start b.merge.wordSize⟩)
    · exact ⟨next,.inl ⟨get,_,total,by rwa [← List.append_assoc]⟩⟩
    · refine ⟨next,.inr ⟨reason,get,_,total,?_⟩⟩
      rw [← List.append_assoc]
      rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  empty := by
    rintro s x out owner v h ⟨xs,cost,here,paid⟩ wf few call
    obtain ⟨_,charge,next,effect⟩ :=
      b.collect.single (length := 0) (h := h) (d := .Source owner (.KeyContainsValue v))
        width here paid trivial (by omega) few call
    exact issue_write cost (.cause (Nat.zero_le _) charge) effect
  duplicate := by
    rintro s x out owner key h ⟨xs,cost,here,paid⟩ wf few small call
    obtain ⟨_,charge,next,effect⟩ :=
      b.collect.complete width here paid (by omega) few wf.inv.few.1
        (length := key.val.length) (by simp) (duplicate_payload owner key) call
    exact issue_write cost (.cause small charge) effect
  keep := by
    rintro s seen x h ids ⟨xs,cost,here,paid⟩ wf few space pool recorded unique sources
    let one := Array.to_slice (Array.make 1#usize [x])
    have single : one.val = [x] := rfl
    obtain ⟨_,charge,next,⟨dst,index,get,there,pass,kept,eq⟩ | ⟨reason,dst,index,get,stop⟩⟩ :=
      b.merge.row width here paid wf.1 space one (by simpa [single] using pool)
        (v := ids) (t := seen) ⟨recorded,unique,sources⟩ 0#usize
    all_goals have total := cost.append (.keep ⟨_,few,charge⟩)
    · exact ⟨next,dst,index,.inl ⟨get,⟨_,total,by rwa [← List.append_assoc],
        by rwa [← List.append_assoc]⟩,kept.seen,by simpa [single] using eq⟩⟩
    · exact ⟨next,dst,index,.inr ⟨reason,get,_,total,by rwa [← List.append_assoc]⟩⟩
  finish := by
    rintro s x out ids h ⟨xs,cost,here,paid⟩ wf few ne small call
    obtain ⟨_,charge,next,effect⟩ :=
      b.collect.violation width here paid (by omega) wf.inv.few.1 ne call
    exact issue_write cost (.finish small ⟨_,few,charge⟩) effect

open Lemma.Link.Lists

theorem StrictHost.key_issues {state : M} {data : keyed.KeyIssues}
    {c : Ctx} {rs : List Requirement}
    (b : StrictHost host m live) (width : m.bits = Usize.numBits)
    (here : live state prior) (paid : Passed m prior)
    (env : PureEnvR ctx base c) (frame : FrameRep ctx.program.exprs.nodes.val base f.val Φ)
    (input : KeyInputs ctx.program.exprs.nodes.val base data rs)
    (sizes : ∀ q ∈ rs, HeapSpec.ReqSmall q)
    (ne : rs ≠ []) (count : rs.length ≤ Usize.max)
    (space : base.cells.val.length + (2 + KrD c Φ rs rs.length) + 1 < Usize.max) :
    ∃ writes, IssueCost base.cells.val.length (base.cells.val.length + 1 + KrD c Φ rs rs.length)
      (max data.values.val.length rs.length) writes ∧ ∃ next out,
      (∃ o, keyed.try_key_issues (table.IndexBuffer.Blanket host)
        (keyed.IssueBuffer.Blanket host) ctx base f data state = ok (.Ok o,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        keyed.try_key_issues directSources
          plan.occurrences.Direct.Insts.Lemma_irEvalKeyedIssueBuffer ctx base f data () =
            ok (.Ok o,out,()) ∧
        Grew ctx.program.exprs.nodes.val base out (2 + KrD c Φ rs rs.length) ∧
        OptOutcomeRep ctx.program.exprs.nodes.val out (some o) (c.raiseAll Φ rs)) ∨
      ∃ reason, keyed.try_key_issues (table.IndexBuffer.Blanket host)
        (keyed.IssueBuffer.Blanket host) ctx base f data state = ok (.Err reason,out,next) ∧
        GrowthStop m (prior ++ writes) reason ∧ HeapExtends base out ∧
        WfHeap ctx.program.exprs.nodes.val out := by
  let a := issueBuffer b width env.2.2.1 frame (by omega)
    (bound := base.cells.val.length + 1 + KrD c Φ rs rs.length) (by omega)
    prior (max data.values.val.length rs.length)
  have started : a.live state := ⟨[],.empty,by simpa using here,by simpa using paid⟩
  obtain ⟨⟨decision,out,next⟩,call,post⟩ := spec_imp_exists
    (a.run started env frame input sizes ne count le_rfl (by omega)
      (le_max_left _ _) (le_max_right _ _))
  cases decision with
  | Err reason =>
    obtain ⟨⟨writes,charge,denied⟩,ext,wf⟩ := post
    exact ⟨writes,charge,next,out,.inr ⟨reason,call,denied,ext,wf⟩⟩
  | Ok o =>
    obtain ⟨⟨writes,charge,active,passed⟩,trace,growth,result⟩ := post
    let direct := IssueHost.direct ctx base f Usize.max (max data.values.val.length rs.length)
    obtain ⟨⟨r,dst,⟨⟩⟩,plain,post⟩ := spec_imp_exists
      (direct.run (s := ()) trivial env frame input sizes ne count (by omega) (by omega)
        (le_max_left ..) (le_max_right ..))
    cases r with
    | Err => exact False.elim post.1
    | Ok =>
      obtain ⟨rfl,rfl⟩ := post.2.1.unique trace
      exact ⟨writes,charge,next,_,.inl ⟨_,call,active,passed,plain,growth,result⟩⟩

end Lemma.Ir.Execution
