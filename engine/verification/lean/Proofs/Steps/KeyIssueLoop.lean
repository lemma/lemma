module
public import Proofs.Steps.KeyIssueReplay

/-! The scan interns a cause before looking for it in the first-occurrence
index. Refusal during that lookup preserves the newly extended heap. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Link Lemma.Link.Lists Lemma.Ir

namespace Lemma.Proofs

theorem kr_count_le (c : Ctx) (Φ : Frame) (rs : List Requirement) (i : Nat)
    (hi : i ≤ rs.length) : KrD c Φ rs i ≤ i := by
  induction i with
  | zero => simp [KrD,KrSources,Sources.dedup_nil]
  | succ i ih =>
    have := ih (by omega)
    rw [kr_D_succ c Φ rs i (by omega)]
    split <;> omega

namespace IssueHost

variable {M : Type} {ctx : eval.context.Ctx} {base : eval.heap.Heap} {frame : Usize}
    {bound values : Nat} {c : Ctx} {Φ : Frame} {rs : List Requirement}
    {data : eval.keyed.KeyIssues} {s : M}

def Post (a : IssueHost M ctx base frame bound values) (c : Ctx) (Φ : Frame)
    (rs : List Requirement) (data : eval.keyed.KeyIssues) :
    core.result.Result eval.outcome.Outcome eval.storage.Stop × eval.heap.Heap × M → Prop
  | (.Err reason,h,_) => a.stop reason ∧ HeapExtends base h ∧ WfHeap ctx.program.exprs.nodes.val h
  | (.Ok o,h,t) => a.live t ∧ Finished ctx base frame data rs.length o h ∧
      Grew ctx.program.exprs.nodes.val base h (2 + KrD c Φ rs rs.length) ∧
      OptOutcomeRep ctx.program.exprs.nodes.val h (some o) (c.raiseAll Φ rs)

theorem scan (a : IssueHost M ctx base frame bound values)
    (input : KeyInputs ctx.program.exprs.nodes.val base data rs)
    (small : CellsSmall base) (sizes : ∀ q ∈ rs, HeapSpec.ReqSmall q)
    (nonempty : rs ≠ []) (count : Usize) (len : count.val = rs.length)
    (budget : base.cells.val.length + 1 + KrD c Φ rs rs.length ≤ bound)
    (space : base.cells.val.length + 2 + KrD c Φ rs rs.length < Usize.max)
    (payload : data.values.val.length ≤ values) (capacity : rs.length ≤ values)
    {h : eval.heap.Heap} {owner : Usize} {seen : eval.table.KeyTable}
    (here : a.live s) (fresh : S1Seen seen [])
    (start : eval.outcomes.subject ctx base frame = ok (owner,h))
    (init : KrPrefix ctx.program.exprs.nodes.val base c Φ rs owner h [] 0) :
    eval.keyed.try_key_issues_loop a.table a.issues h data.rows data.values data.empty
      data.conflicting s owner seen (alloc.vec.Vec.new Usize) count 0#usize
      ⦃ r => a.Post c Φ rs data r ⦄ := by
  unfold eval.keyed.try_key_issues_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × M × eval.table.KeyTable × alloc.vec.Vec Usize × Usize) =>
      rs.length - q.2.2.2.2.val)
    (inv := fun q => q.2.2.2.2.val ≤ rs.length ∧ a.live q.2.1 ∧
      S1Seen q.2.2.1 q.2.2.2.1.val ∧
      Writes ctx base frame data q.2.2.2.2.val owner q.1 q.2.2.2.1.val ∧
      KrPrefix ctx.program.exprs.nodes.val base c Φ rs owner q.1 q.2.2.2.1.val q.2.2.2.2.val)
  · rintro ⟨heap,current,t,ids,i⟩ ⟨hi,active,recorded,path,p⟩
    simp only at hi active recorded path p ⊢
    unfold eval.keyed.try_key_issues_loop.body
    have charge : heap.cells.val.length ≤ bound := by
      have := p.grew.2.2.1
      have := kr_D_le c Φ rs i.val
      omega
    by_cases done : i ≥ count
    · simp only [done,↓reduceIte]
      have eq : i.val = rs.length := by scalar_tac
      rw [eq] at p path
      obtain ⟨id,out,put,growth,answer⟩ := p.finish nonempty (p.room space)
      have few : ids.deref.val.length ≤ values := by
        rw [deref_val,p.sources.length_eq]
        exact (kr_count_le c Φ rs _ le_rfl).trans capacity
      obtain ⟨next,⟨call,live⟩ | ⟨reason,call,stop⟩⟩ :=
        a.finish active p.grew.2.1 charge (by
          rw [deref_val]
          intro nil
          have zero := p.sources.length_eq
          rw [nil,List.length_nil,List.take_length] at zero
          obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ nonempty
          have mem : (⟨c.subject Φ,r⟩ : Source) ∈ Sources.dedup (KrSources c Φ rs) :=
            Sources.mem_dedup.mpr (List.mem_map_of_mem hr)
          exact List.ne_nil_of_mem mem (List.length_eq_zero_iff.mp zero.symm)) few put
      · simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
        refine ⟨live,⟨owner,heap,ids.deref,id,?_,put,rfl⟩,growth,answer⟩
        rwa [deref_val]
      · simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,Post]
        exact ⟨stop,p.grew.1,p.grew.2.1⟩
    simp only [done,↓reduceIte]
    have lt : i.val < rs.length := by scalar_tac
    have size := sizes _ (List.getElem_mem lt)
    have room := p.room space
    have nextRoom : i.val + 1 ≤ Usize.max := by scalar_tac
    by_cases field : i < data.empty.len
    · have inside : i.val < data.empty.val.length := by scalar_tac
      simp only [field,↓reduceIte]
      step as ⟨v,hv⟩
      subst v
      obtain ⟨rd,id,dst,draft,put,growth,source,after⟩ := p.next lt small room
        (input.empty i.val inside lt) size
      simp only [eval.heap.req_draft,ok.injEq] at draft
      subst rd
      have write := a.empty active p.grew.2.1 charge put
      obtain ⟨u,⟨call,ready⟩ | ⟨reason,call,stop⟩⟩ := write
      case inr =>
        simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,Post]
        exact ⟨stop,p.grew.1,p.grew.2.1⟩
      simp only [call,uncurry,bind_ok,lift,core.result.Result.Insts.CoreOpsTry.branch]
      have paid : dst.cells.val.length ≤ bound := by
        have := after.grew.2.2.1
        have := kr_D_le c Φ rs (i.val + 1)
        omega
      have pool : S1Pool dst.cells.val id := by cases source with | mk cell _ _ => exact ⟨_,_,cell⟩
      have prior : ∀ y ∈ ids.val, S1Pool dst.cells.val y := by
        intro y hy
        obtain ⟨q,hq⟩ := s1_forall₂_mem p.sources hy
        cases HeapSpec.heapExtends_source growth.1 hq with
        | mk cell _ _ => exact ⟨_,_,cell⟩
      obtain ⟨next,kept,index,⟨merge,there,seen',eq⟩ | ⟨reason,merge,fail⟩⟩ :=
        a.keep (ids := ids) ready growth.2.1 paid (after.room space) pool recorded p.unique prior
      case inr =>
        simp [merge,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,Post]
        exact ⟨fail,after.grew.1,after.grew.2.1⟩
      simp only [merge,uncurry,bind_ok]
      step as ⟨j,hj⟩
      refine ⟨by omega,there,seen',?_,by rw [eq,hj]; exact after,by omega⟩
      rw [eq,hj]
      exact path.next (r := _) (.empty inside) put
    · simp only [field,↓reduceIte]
      have ge : data.empty.val.length ≤ i.val := by scalar_tac
      step as ⟨j,hj⟩
      have pos : j.val < data.conflicting.val.length := by
        have := input.count
        have el : data.empty.length = data.empty.val.length := rfl
        have elen : data.empty.len.val = data.empty.val.length := rfl
        omega
      have idx : data.empty.val.length + j.val = i.val := by
        have el : data.empty.length = data.empty.val.length := rfl
        have elen : data.empty.len.val = data.empty.val.length := rfl
        omega
      obtain ⟨inside,key,read,width,rep⟩ := input.key j.val pos (by omega)
      simp only [idx] at rep
      step as ⟨row,r⟩
      subst row
      step as ⟨item,e⟩
      subst item
      rw [read,bind_ok]
      obtain ⟨rd,id,dst,draft,put,growth,source,after⟩ := p.next lt small room rep size
      simp only [eval.heap.req_draft,ok.injEq] at draft
      subst rd
      have de : (⟨key⟩ : alloc.vec.Vec Usize).deref = key := Slice.ext _ _ (by rw [deref_val]; rfl)
      rw [de] at put
      have write := a.duplicate active p.grew.2.1 charge (width.trans payload) put
      obtain ⟨u,⟨call,ready⟩ | ⟨reason,call,stop⟩⟩ := write
      case inr =>
        simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,Post]
        exact ⟨stop,p.grew.1,p.grew.2.1⟩
      simp only [call,uncurry,bind_ok,lift,core.result.Result.Insts.CoreOpsTry.branch]
      have paid : dst.cells.val.length ≤ bound := by
        have := after.grew.2.2.1
        have := kr_D_le c Φ rs (i.val + 1)
        omega
      have pool : S1Pool dst.cells.val id := by cases source with | mk cell _ _ => exact ⟨_,_,cell⟩
      have prior : ∀ y ∈ ids.val, S1Pool dst.cells.val y := by
        intro y hy
        obtain ⟨q,hq⟩ := s1_forall₂_mem p.sources hy
        cases HeapSpec.heapExtends_source growth.1 hq with
        | mk cell _ _ => exact ⟨_,_,cell⟩
      obtain ⟨next,kept,index,⟨merge,there,seen',eq⟩ | ⟨reason,merge,fail⟩⟩ :=
        a.keep (ids := ids) ready growth.2.1 paid (after.room space) pool recorded p.unique prior
      case inr =>
        simp [merge,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,Post]
        exact ⟨fail,after.grew.1,after.grew.2.1⟩
      simp only [merge,uncurry,bind_ok]
      step as ⟨j,hj⟩
      refine ⟨by omega,there,seen',?_,by rw [eq,hj]; exact after,by omega⟩
      rw [eq,hj]
      exact path.next (r := _) (by rw [← idx]; exact .duplicate pos inside read) put
  · exact ⟨by simp,here,fresh,by simp [alloc.vec.Vec.new]; exact .start start,init⟩

end IssueHost
end Lemma.Proofs
