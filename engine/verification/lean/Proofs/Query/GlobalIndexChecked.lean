module

public import Proofs.Query.GlobalWalk
public import Proofs.Query.WalkFunding

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure Globals
open plan.occurrences.Direct.Insts
open QueryWorld (slice_index_usize_ok)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record slot stride : Usize} {bound : Nat} {ps : List Place}

/-- When an instance is new, the table is updated before the append.
    A denied append discards the partial index. -/
theorem RecordHost.child_index {state : M} {prior : List Event}
    (b : RecordHost host m live word entry place flag record slot)
    (layout : RecordLayout m place flag record slot bound)
    (here : live state prior) (paid : Passed m prior)
    (g : GlobalWalk) (a : Usize) (ix : Indexed g.index g.insts.val)
    (fresh : a ∉ g.insts.val) (space : g.insts.val.length < bound) :
    ∃ writes, Addressable m.bits writes ∧ ∃ mid,
      (∃ added t, g.index.insert (a,0#usize,0#usize) g.insts.len = ok (added,t) ∧
        g.index.try_insert host (a,0#usize,0#usize) g.insts.len state = ok (.Ok added,t,mid) ∧
        live mid (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        Indexed t (g.insts.val ++ [a])) ∨
      ∃ reason, g.index.try_insert host (a,0#usize,0#usize) g.insts.len state =
        ok (.Err reason,g.index,mid) ∧ GrowthStop m (prior ++ writes) reason := by
  have room := layout.room
  obtain ⟨⟨added,t⟩,insert,valid⟩ := spec_imp_exists (ix.insert a g.insts.len fresh (by omega) (by simp))
  have len := congrArg List.length ix.2.1
  simp only [List.length_map] at len
  obtain ⟨xs,bill,mid,result⟩ := b.merge.mark b.width here paid (len.trans_lt space) insert
  refine ⟨xs,bill.layout layout.cells layout.start,mid,?_⟩
  rcases result with ⟨call,active,pass⟩ | stop
  · exact .inl ⟨added,t,insert,call,active,pass,valid⟩
  · exact .inr stop

theorem RecordHost.global_edges {state : M} {prior : List Event}
    (b : RecordHost host m live word entry place flag record slot)
    (edges : SlotsAt StepE host m live stride)
    (layout : RecordLayout m place flag record slot bound)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (here : live state prior) (paid : Passed m prior)
    (k : Usize) (children : Slice eval.query.world.Reached) (g : GlobalWalk) (i : Usize)
    (reads : ∀ a ∈ children.val, a.reads.items.val.length ≤ bound)
    (ix : Indexed g.index g.insts.val)
    (insts : g.insts.val.length + (children.val.length - i.val) ≤ bound)
    (steps : g.steps.val.length + (children.val.length - i.val) ≤ bound) :
    try_global_steps_loop (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) k children g state i ⦃ r =>
      WorldEnded m live prior id (do
        let (res,dst,_) ← try_global_steps_loop directIds (Lemma_irPlanTypingSlot _) k children g () i
        ok (res,dst)) r ⦄ := by
  unfold try_global_steps_loop
  rw [loop.eq_1]
  conv in (loop _ (g,(),i)) => rw [loop.eq_1]
  simp only [try_global_steps_loop.body]
  by_cases lt : i < Slice.len children
  case neg =>
    simp only [lt,ite_false,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hi : i.val < children.val.length := by simpa using lt
  obtain ⟨a,pick⟩ : ∃ a, children.val[i.val]? = some a := ⟨_,List.getElem?_eq_getElem hi⟩
  have small := reads _ (List.mem_of_getElem? pick)
  have size := children.property
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
  have hj : j.val = i.val + 1 := by simpa using step
  obtain ⟨o,find,found⟩ := spec_imp_exists (ix.get a.«instance»)
  simp only [lt,ite_true,slice_index_usize_ok _ _ pick,find,bind_ok]
  have room := layout.room
  cases o
  case some x =>
    obtain ⟨xs,bill,mid,result⟩ := b.merge.decision_copy b.width here paid a.reads small room
    have cx := bill.layout layout.cells layout.start
    rcases result with ⟨s,copy,active,pass,direct⟩ | ⟨reason,copy,stop⟩
    case inr =>
      simp only [copy,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact .stopped paid cx stop rfl
    obtain ⟨ys,cy,next,wrote⟩ := edges.write_bounded b.width active pass (v := g.steps)
      (k,x,s) (by omega) room bytes
    rcases wrote with ⟨v,store,push,alive,passing⟩ | ⟨reason,store,stop⟩
    case inr =>
      simp only [copy,store,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.prepend (.stopped pass cy stop rfl) cx paid
    obtain ⟨v',eq,len⟩ := gv_push_ok g.steps (k,x,s) (by omega)
    rw [push,ok.injEq] at eq
    cases eq
    have length := congrArg List.length len
    rw [List.length_append,List.length_singleton] at length
    simp only [copy,direct,store,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,inc]
    refine spec_mono (b.global_edges edges layout bytes alive passing k children {g with steps := v}
      j reads ix (by dsimp only; omega) (by dsimp only; omega)) ?_
    exact fun _ h => WorldEnded.prepend (WorldEnded.prepend h cy pass) cx paid
  case none =>
    obtain ⟨xs,cx,mid,result⟩ := b.child_index layout here paid g a.«instance» ix found (by omega)
    rcases result with ⟨added,t,ins,call,active,pass,valid⟩ | ⟨reason,call,stop⟩
    case inr =>
      simp only [table.IndexBuffer.Blanket.remember,call,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
      exact .stopped paid cx stop rfl
    have cap : bound * word.val < 2 ^ (m.bits - 1) := by
      have := b.merge.wordSize
      have := layout.cells
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show bound ≤ bound + 1 by omega))
        (lt_of_le_of_lt (Nat.mul_le_mul_left _ (show word.val ≤ 96 by omega)) layout.cells)
    obtain ⟨ys,cy,next,wrote⟩ := SlotsAt.write_bounded b.merge.ids b.width active pass
      (v := g.insts) a.«instance» (by omega) room cap
    rcases wrote with ⟨v,store,push,alive,passing⟩ | ⟨reason,store,stop⟩
    case inr =>
      simp only [table.IndexBuffer.Blanket.remember,call,store,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
      exact WorldEnded.prepend (.stopped pass cy stop rfl) cx paid
    obtain ⟨v',eq,len⟩ := gv_push_ok g.insts a.«instance» (by omega)
    rw [push,ok.injEq] at eq
    cases eq
    rw [← len] at valid
    simp only [table.IndexBuffer.Blanket.remember,call,store,
      Lemma_irEvalTableIndexBuffer.remember,ins,Lemma_irPlanTypingSlot.store,push,
      uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨zs,charge,last,copyResult⟩ := b.merge.decision_copy b.width alive passing a.reads small room
    have cz := charge.layout layout.cells layout.start
    rcases copyResult with ⟨s,copy,ready,passed,direct⟩ | ⟨reason,copy,stop⟩
    case inr =>
      simp only [copy,uncurry,bind_ok,
        WorldId.from_err,spec_ok]
      exact WorldEnded.prepend (WorldEnded.prepend (.stopped passing cz stop rfl) cy pass) cx paid
    obtain ⟨us,cu,top,save⟩ := edges.write_bounded b.width ready passed (v := g.steps)
      (k,g.insts.len,s) (by omega) room bytes
    rcases save with ⟨w,write,append,finalState,finalPass⟩ | ⟨reason,write,stop⟩
    case inr =>
      simp only [copy,write,uncurry,bind_ok,
        WorldId.from_err,spec_ok]
      exact WorldEnded.prepend (WorldEnded.prepend
        (WorldEnded.prepend (.stopped passed cu stop rfl) cz passing) cy pass) cx paid
    obtain ⟨w',eq,more⟩ := gv_push_ok g.steps (k,g.insts.len,s) (by omega)
    rw [append,ok.injEq] at eq
    cases eq
    simp only [copy,direct,write,append,uncurry,bind_ok,
      inc]
    refine spec_mono (b.global_edges edges layout bytes finalState finalPass k children
      {g with insts := v, index := t, steps := w} j reads valid
      (by simp only [len,List.length_append,List.length_singleton]; omega)
      (by simp only [more,List.length_append,List.length_singleton]; omega)) ?_
    exact fun _ h => WorldEnded.prepend (WorldEnded.prepend
      (WorldEnded.prepend (WorldEnded.prepend h cu passed) cz passing) cy pass) cx paid
termination_by children.val.length - i.val
decreasing_by all_goals omega

end Lemma.Ir.Execution
