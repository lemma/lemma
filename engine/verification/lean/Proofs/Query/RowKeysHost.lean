module
import all Aeneas.Data.List.List
public import Proofs.Query.RowValueHost
public import Proofs.Machine.TreeRoom

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph HeapSpec QueryTable
open query.table plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge : Usize} {bound : Nat}
open QueryWorld

theorem GraphHost.row_loop (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {heap : heap.Heap} (hw : WfHeap nodes heap)
    (hroom : heap.cells.val.length ≤ heapRoom) (space : heap.cells.val.length < bound)
    (ctx : context.Ctx)
    (hwf : ∀ i v, ctx.request.values.val[i]? = some v → ∀ j ∈ reqValParts v, j < i)
    {keys : List (Usize × Usize)} (held : ∀ q ∈ keys, ∃ k, PathRep heap q.1.val k)
    {rv : ReqVal} (budget : rv.cost ≤ bound) :
    ∀ n : Nat, ∀ (sn : paths.PathIndex) (out st : alloc.vec.Vec Usize),
      (st.val.map fun x => szOf ctx.request.values.val heap x.val).sum = n →
      RkInv ctx.request.values.val heap rv keys (sn,out,st) →
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
      query.graph.try_row_keys_loop (paths.PathBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) ctx.request heap sn state out st ⦃ r =>
        WorldEnded m live prior id
          (do let (a,t,_) ← query.graph.try_row_keys_loop Lemma_irEvalPathsPathBuffer
                (Lemma_irPlanTypingSlot _) ctx.request heap sn () out st
              ok (a,t)) r ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro sn out st measure inv state prior here paid
    have body := row_keys_body hw ctx hwf held hroom sn out st inv
    obtain ⟨St,hSt,_,hcst,extra,index,extraHeld,size,_⟩ := inv
    dsimp only at hSt index size
    unfold query.graph.try_row_keys_loop
    conv in (loop _ (sn,(),out,st)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have hemp : alloc.vec.Vec.is_empty st = ok (decide (st.length = 0)) := rfl
    simp only [query.graph.try_row_keys_loop.body,hemp,bind_ok] at body ⊢
    rcases List.eq_nil_or_concat st.val with hnil | ⟨S, x, hSx⟩
    · have h0 : st.length = 0 := by
        show st.val.length = 0
        rw [hnil]; rfl
      simp only [h0,decide_true,↓reduceIte,uncurry,bind_ok,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
    rw [List.concat_eq_append] at hSx
    have h0 : ¬ st.length = 0 := by
      show ¬ st.val.length = 0
      rw [hSx]; simp
    obtain ⟨i, hie, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len st) (y := 1#usize)
      (by simp [alloc.vec.Vec.len]; rw [hSx]; simp)
    have hi' : i.val = S.length := by
      simp [alloc.vec.Vec.len] at hiv; rw [hiv, hSx]; simp
    have hxi : st.val[i.val]? = some x := by rw [hSx, hi']; simp
    obtain ⟨st1, hst1, hst1v⟩ := spec_imp_exists
      (alloc.vec.Vec.resize_spec core.clone.CloneUsize st i 0#usize (by rfl))
    have hst1' : st1.val = S := by
      rw [hst1v, hSx, hi']
      simp [List.resize]
    rw [hSx] at hSt
    obtain ⟨St0, y, rfl, hSt0, hy⟩ := Lemma.Machine.forall₂_snoc_inv hSt
    obtain ⟨value,get⟩ : ∃ v, ctx.request.values.val[x.val]? = some v := by
      cases hy <;> exact ⟨_,by assumption⟩
    have small : st1.val.length + y.cost ≤ bound := by
      have count := Lemma.Machine.length_le_costs St0
      rw [costs_eq] at count
      rw [hst1',hSt0.length_eq]
      simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton] at hcst
      omega
    have allHeld : ∀ q ∈ keys ++ extra, ∃ k, PathRep heap q.1.val k := by
      intro q hq
      exact (List.mem_append.mp hq).elim (held q) (extraHeld q)
    simp only [h0,decide_false,Bool.false_eq_true,↓reduceIte,hie,bind_ok,vec_index_ok hxi,
      hst1,vec_index_ok get] at body ⊢
    obtain ⟨⟨z,t,o,s,u⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.row_value cache cells hw hroom space index allHeld out st1
        (by simp; omega) hy get small here paid)
    case inr =>
      change z = .Err reason at eq
      subst z
      simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    obtain ⟨⟨r,t',o',s',⟨⟩⟩,direct,eq⟩ := (bind_eq_ok ..).mp same
    simp only [uncurry,ok.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
    cases r with
    | Err reason =>
      simp only [run,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact .granted a h1 p1 rfl
    | Ok val =>
      simp only [run,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok] at body ⊢
      refine WorldEnded.after_writes a paid ?_
      exact ih _ (measure ▸ body.2) t' o' s' rfl body.1 h1 p1

/-- Begin from the caller's existing path index and grant history, including
the reservation for the first stack item. A completed walk agrees with
`row_keys_spec` for exactly that index. -/
theorem GraphHost.row_keys (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {heap : heap.Heap} (hw : WfHeap nodes heap)
    (hroom : heap.cells.val.length ≤ heapRoom) (space : heap.cells.val.length < bound)
    (ctx : context.Ctx)
    (hwf : ∀ i v, ctx.request.values.val[i]? = some v → ∀ j ∈ reqValParts v, j < i)
    {sn : paths.PathIndex} {keys : List (Usize × Usize)} (index : IxMap sn keys)
    (held : ∀ q ∈ keys, ∃ k, PathRep heap q.1.val k)
    {v : Usize} {rv : ReqVal} (rep : ReqValRep ctx.request.values.val heap v.val rv)
    (budget : rv.cost ≤ bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    query.graph.try_row_keys (paths.PathBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) ctx heap v sn state ⦃ r =>
      WorldEnded m live prior id (do
        let (decision,index,_) ← query.graph.try_row_keys Lemma_irEvalPathsPathBuffer
          (Lemma_irPlanTypingSlot _) ctx heap v sn ()
        ok (decision,index)) r ⦄ := by
  unfold query.graph.try_row_keys
  obtain ⟨xs,a,t,⟨stack,save,push,h1,p1⟩ | ⟨reason,save,stop⟩⟩ :=
    SlotsAt.write_bounded b.merge.ids b.width here paid (v := alloc.vec.Vec.new Usize)
      v (by simp; omega) b.room b.word_bytes
  case inr =>
    simp only [save,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid a stop rfl
  simp only [save,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes a paid ?_
  have room := b.room
  obtain ⟨w,save1,wv⟩ := spec_imp_exists
    (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) v (by simp; omega))
  rw [push,ok.injEq] at save1
  subst w
  refine b.row_loop cache cells hw hroom space ctx hwf held budget _ sn _ stack rfl ?_ h1 p1
  exact ⟨[rv],by rw [wv]; simpa using rep,
    fun y hy k hk => by simp at hy; subst hy; exact hk,
    by simp,[],by simpa using index,by simp,by simp,by simp,
    fun k hk => Or.inr (Or.inr ⟨rv,by simp,hk⟩),by simp⟩

end Lemma.Ir.Execution
