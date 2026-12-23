module
public import Proofs.ExecutionItemPass

/-! A completed list read produces exactly the direct heap. At a
nonzero cursor the evaluator visits the remaining suffix before the
full collection. At zero the two traversals can use the same visit. -/

@[expose] public section
open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution
open Lemma.eval PlanRoom Lists Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx} {c : Ctx}
    {known : given.KnownPaths} {memo : outcome.Memo} {e : ir.syntax.Elem}
    {bound : Nat} {f i d l : Usize} {items : alloc.vec.Vec Usize}

/-- A fresh cursor collects immediately. For a resumed suffix no IDs are
stored until collection starts at zero. -/
theorem StrictHost.item_suffix {α R : Type} {ops : paths.ItemReader R α} {reader : R}
    {kind : Elem → Prop} {wrap : α → outcome.Outcome}
    (delivery : ItemDelivery host m live ctx c memo f i d l e items bound kind ops reader wrap)
    (here : live state prior) (paid : Passed m prior)
    (data : IndependentList kind ctx h c memo f i d l e items bound)
    (known : given.KnownPaths) (cursor : Usize)
    (room : h.cells.val.length + itemCells e * items.val.length + 64 ≤ Usize.max)
    (le : h.cells.val.length + itemCells e * items.val.length + 2 ≤ bound) :
    let call := paths.try_items ops host reader ctx h items.deref cursor (alloc.vec.Vec.new _) state
    ∃ writes, InputListCost bound writes ∧ ∃ next,
      (∃ dst, Grew ctx.program.exprs.nodes.val h dst (itemCells e * items.val.length) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        ((cursor = 0#usize ∧ dst = h ∧ next = state) ∨
          (cursor ≠ 0#usize ∧ call = ok (.Ok (alloc.vec.Vec.new _),dst,next) ∧
           ∃ suffix, ItemPass ctx memo known f i d l e items wrap (itemCells e) h cursor dst suffix))) ∨
      ∃ reason part, cursor ≠ 0#usize ∧ call = ok (.Err reason,part,next) ∧
        HeapExtends h part ∧ WfHeap ctx.program.exprs.nodes.val part ∧
        GrowthStop m (prior ++ writes) reason := by
  dsimp only
  by_cases zero : cursor = 0#usize
  · obtain ⟨_,env⟩ := data.model
    exact ⟨[],.empty,state,.inl ⟨h,(Grew.refl env.2.1.2.2.1).mono (Nat.zero_le _),
      by simpa using here,by simpa using paid,.inl ⟨zero,rfl,rfl⟩⟩⟩
  have fewer := Nat.mul_le_mul_left (itemCells e) (Nat.sub_le items.val.length cursor.val)
  obtain ⟨_,cost,t,result⟩ := StrictHost.item_loop delivery (ids := alloc.vec.Vec.new _) (start := cursor)
    (j := cursor) here paid data known (by simp [zero,alloc.vec.Vec.new]) (by omega) (by omega)
  refine ⟨_,cost,t,?_⟩
  rcases result with ⟨dst,ids,suffix,call,run,eq,active,granted⟩ | ⟨reason,part,call,ext,wf,denied⟩
  · have same : ids = alloc.vec.Vec.new _ := by
      apply alloc.vec.Vec.ext
      simpa [zero] using eq
    subst ids
    have facts := run.summary
    exact .inl ⟨dst,facts.1.mono (by rwa [facts.2.1]),active,granted,
      .inr ⟨zero,call,suffix,run⟩⟩
  · exact .inr ⟨reason,part,zero,call,ext,wf,denied⟩

/-- For an initial call, the collecting pass both establishes the
items and identifies what replay will read. At a later cursor it is
preceded by the actual suffix scan. -/
theorem StrictHost.item_passes {α R : Type} {ops : paths.ItemReader R α} {reader : R}
    {kind : Elem → Prop} {wrap : α → outcome.Outcome}
    (delivery : ItemDelivery host m live ctx c memo f i d l e items bound kind ops reader wrap)
    (here : live state prior) (paid : Passed m prior)
    (data : IndependentList kind ctx h c memo f i d l e items bound)
    (known : given.KnownPaths) (cursor : Usize)
    (room : h.cells.val.length + 2 * (itemCells e * items.val.length) + 64 ≤ Usize.max)
    (le : h.cells.val.length + 2 * (itemCells e * items.val.length) + 2 ≤ bound) :
    let scan := paths.try_items ops host reader ctx h items.deref cursor (alloc.vec.Vec.new _) state
    let resume := fun mid t => (cursor = 0#usize ∧ mid = h ∧ t = state) ∨
      (cursor ≠ 0#usize ∧ scan = ok (.Ok (alloc.vec.Vec.new _),mid,t))
    let pass := fun mid t =>
      paths.try_items ops host reader ctx mid items.deref 0#usize (alloc.vec.Vec.new _) t
    ∃ writes, InputListCost bound writes ∧ ∃ next,
      (∃ dst vs, (∃ mid t, resume mid t ∧ pass mid t = ok (.Ok vs,dst,next)) ∧
        Grew ctx.program.exprs.nodes.val h dst (2 * (itemCells e * items.val.length)) ∧
        (∃ start suffix, ItemPass ctx memo known f i d l e items wrap (itemCells e) h cursor start suffix ∧
          ItemPass ctx memo known f i d l e items wrap (itemCells e) start 0#usize dst vs.val) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason part,
        ((cursor ≠ 0#usize ∧ scan = ok (.Err reason,part,next)) ∨
          ∃ mid t, resume mid t ∧ pass mid t = ok (.Err reason,part,next)) ∧
        HeapExtends h part ∧ WfHeap ctx.program.exprs.nodes.val part ∧
        GrowthStop m (prior ++ writes) reason := by
  dsimp only
  obtain ⟨_,cost2,s2,⟨mid,g2,live2,pass2,resumed⟩ | ⟨reason,part,nz,call2,ext,wf,stop⟩⟩ :=
    StrictHost.item_suffix delivery here paid data known cursor (by omega) (by omega)
  case inr => exact ⟨_,cost2,s2,.inr ⟨reason,part,.inl ⟨nz,call2⟩,ext,wf,stop⟩⟩
  have few2 := g2.2.2.1
  obtain ⟨_,cost3,s3,⟨dst,vs,values,call3,all,eq,live3,pass3⟩ | ⟨reason,part,call3,ext,wf,stop⟩⟩ :=
    StrictHost.item_loop delivery (ids := alloc.vec.Vec.new _) (start := 0#usize) (j := 0#usize)
      live2 pass2 (data.extend g2) known rfl (by simpa using (show mid.cells.val.length +
        itemCells e * items.val.length + 64 ≤ Usize.max by omega))
      (by simpa using (show mid.cells.val.length + itemCells e * items.val.length + 2 ≤ bound by omega))
  all_goals
    refine ⟨_,cost2.append cost3,s3,?_⟩
    rw [← List.append_assoc]
  case inr =>
    refine .inr ⟨reason,part,.inr ⟨mid,s2,?_,call3⟩,heapExtends_trans g2.1 ext,wf,stop⟩
    exact resumed.imp id (fun x => ⟨x.1,x.2.1⟩)
  simp [alloc.vec.Vec.new] at eq
  subst values
  obtain ⟨g3,size,_⟩ := all.summary
  simp at size
  refine .inl ⟨dst,vs,⟨mid,s2,resumed.imp id (fun x => ⟨x.1,x.2.1⟩),call3⟩,
    (g2.trans g3).mono (by rw [size]; omega),?_,live3,pass3⟩
  rcases resumed with ⟨rfl,rfl,rfl⟩ | ⟨_,_,suffix,scan⟩
  · exact ⟨dst,_,all,all.reuse (heapExtends_refl _) g3.2.1⟩
  · exact ⟨mid,suffix,scan,all⟩

theorem StrictHost.input_list (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (data : IndependentList Independent ctx h c memo f i d l e items bound)
    (known : given.KnownPaths) (cursor : Usize)
    (plain : (gvrSup f i d l e).independent_list = ok true)
    (len : items.val.length ≤ stepRoom)
    (room : h.cells.val.length + 2 * (itemCells e * items.val.length) +
      items.val.length + 64 ≤ Usize.max)
    (le : h.cells.val.length + 2 * (itemCells e * items.val.length) +
      items.val.length + 2 ≤ bound) :
    let call := paths.try_input host ctx h (gvrSup f i d l e) (.List items) cursor state
    ∃ writes, InputListCost bound writes ∧ ∃ next,
      (∃ id out, call = ok (.Ok (some id),out,next) ∧
        given.reads_top_loop0 ctx.program ctx.annotations ctx.tables ctx.request.values
          ctx.request.entries ctx.request.first h memo known f i d l e items cursor =
          ok (.Done (alloc.vec.Vec.new _) (.Val id),out) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason part, call = ok (.Err reason,part,next) ∧
        HeapExtends h part ∧ WfHeap ctx.program.exprs.nodes.val part ∧
        GrowthStop m (prior ++ writes) reason := by
  dsimp only
  obtain ⟨_,env⟩ := data.model
  have cap : items.len.val ≤ bound := by simp [alloc.vec.Vec.len]; omega
  obtain ⟨s1,⟨call1,live1,pass1⟩ | ⟨reason,call1,bytes,denied⟩⟩ :=
    CopyTrace.checked_fresh b.collect.fresh width ⟨here,paid⟩ items.len
  all_goals
    change plan.premises.TableBuffer.Blanket.fresh Usize host state items.len = _ at call1
    have c1 : InputListCost bound _ := .ids (.piece cap (show 8 ≤ 16 by decide)
      (.start b.collect.itemSize))
    simp only [paths.try_input,plain,ite_true,call1,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch]
  case inr =>
    refine ⟨_,c1,s1,.inr ⟨reason,h,?_,heapExtends_refl _,env.2.1.2.2.1,?_⟩⟩
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  obtain ⟨_,cost,s3,⟨dst,vs,⟨mid,s2,resumed,call3⟩,growth,⟨start,suffix,scan,all⟩,live3,pass3⟩ |
      ⟨reason,part,failed,ext,wf,stop⟩⟩ :=
    StrictHost.item_passes (b.list_item width) live1 pass1 data known cursor (by omega) (by omega)
  all_goals have c3 := c1.append cost
  case inr =>
    refine ⟨_,c3,s3,.inr ⟨reason,part,?_,ext,wf,by rwa [← List.append_assoc]⟩⟩
    rcases failed with ⟨nz,call2⟩ | ⟨mid,s2,⟨rfl,rfl,rfl⟩ | ⟨nz,call2⟩,call3⟩ <;>
      simp_all only [plainReader] <;> simp_all [uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  rw [List.append_assoc] at live3 pass3
  have few := growth.2.2.1
  have size := all.summary.2.1
  simp at size
  obtain ⟨thunks,last,id,final,direct,trace,g,length,make⟩ := finish_items scan all len (by omega)
  rw [← size] at length g
  obtain ⟨_,cost4,s4,done⟩ := b.ready_items (bound := bound) width live3 pass3
    growth.2.1 (by omega) (by omega) trace g length make
  refine ⟨_,c3.append (.ids cost4),s4,?_⟩
  rw [← List.append_assoc]
  rcases done with ⟨mid',call4,call5,current,pass⟩ | ⟨reason,part,fail,ext,wf,stop⟩
  · refine .inl ⟨id,final,?_,direct,current,pass⟩
    rcases resumed with ⟨rfl,rfl,rfl⟩ | ⟨nz,call2⟩
    · simp [call3,call4,call5,uncurry]
    · simp [nz,call2,call3,call4,call5,uncurry]
  · refine .inr ⟨reason,part,?_,heapExtends_trans growth.1 ext,wf,stop⟩
    rcases fail with call4 | ⟨t,call4,call5⟩ <;>
      rcases resumed with ⟨rfl,rfl,rfl⟩ | ⟨nz,call2⟩ <;>
      simp_all [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

end Lemma.Ir.Execution
