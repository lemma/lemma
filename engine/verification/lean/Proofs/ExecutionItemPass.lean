module
public import Proofs.ExecutionReady
public import Proofs.Steps.GivenSizeNodes

/-! A list whose elements have no dependencies has one stable outcome
per occurrence. A resumed suffix pays for the writes it performs, but
only the complete pass fills the reserved buffer. -/

@[expose] public section
open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution
open Lemma.eval PlanRoom Lists Lemma.Machine

structure IndependentList (kind : Elem → Prop) (ctx : context.Ctx) (h : heap.Heap) (c : Ctx) (memo : outcome.Memo)
    (f i d l : Usize) (e : ir.syntax.Elem) (items : alloc.vec.Vec Usize) (bound : Nat) : Prop where
  model : ∃ es : List Entry, StepEnvCore ctx h c memo es
  small : CellsSmall h
  element : ∃ Φ : Frame, ∃ label E,
    kind E ∧ ElemRep e E ∧
    SupRep ctx.program.exprs.nodes.val h (gvrSup f i d l e) Φ Φ.instance label (.list E) ∧
    (∃ (D : Definition) (m : MemberDecl),
      c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member label = some m) ∧
    ∀ x ∈ items.val, ∃ value, ReqValRep ctx.request.values.val h x.val value ∧
      Shape c Φ.instance.definition label (.elem E) value ∧ value.index ≤ bound

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx} {c : Ctx}
    {known : given.KnownPaths} {memo : outcome.Memo} {e : ir.syntax.Elem}
    {bound : Nat} {f i d l j start : Usize} {items : alloc.vec.Vec Usize} {kind : Elem → Prop}

theorem IndependentList.extend (data : IndependentList kind ctx h c memo f i d l e items bound)
    {n : Nat} (growth : Grew ctx.program.exprs.nodes.val h out n) :
    IndependentList kind ctx out c memo f i d l e items bound := by
  obtain ⟨⟨es,model⟩,small,Φ,label,E,ind,typed,source,member,each⟩ := data
  refine ⟨⟨es,ga_stepEnv_ext model growth.1 growth.2.1⟩,growth.2.2.2 small,
    Φ,label,E,ind,typed,ga_supRep_ext growth.1 source,member,?_⟩
  intro x mem
  obtain ⟨v,rep,shape,fit⟩ := each x mem
  exact ⟨v,gv_reqValRep_ext growth.1 rep,shape,fit⟩


abbrev plainReader := paths.PlainItem.Insts.Lemma_irEvalPathsItemReaderUsize
abbrev ratioReader := given.Sup.Insts.Lemma_irEvalPathsItemReaderOutcome

/-- The same traversal stores raw IDs for total leaves and outcomes
for conversions. Every finished read can be replayed after a later
item extends the heap. -/
def ItemDelivery (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (ctx : context.Ctx) (c : Ctx) (memo : outcome.Memo)
    (f i d l : Usize) (e : ir.syntax.Elem) (items : alloc.vec.Vec Usize) (bound : Nat)
    (kind : Elem → Prop) {α R : Type} (ops : paths.ItemReader R α) (reader : R)
    (wrap : α → outcome.Outcome) : Prop :=
  ∀ {state prior h}, live state prior → Passed m prior →
    IndependentList kind ctx h c memo f i d l e items bound → ∀ known : given.KnownPaths,
    h.cells.val.length + 64 ≤ Usize.max → h.cells.val.length + itemCells e + 2 ≤ bound →
    ∀ {u : Usize}, u ∈ items.val →
    ∃ raw, ctx.request.values.val[u.val]? = some raw ∧
    ∃ writes, InputItemCost bound writes ∧ ∃ next,
      (∃ id dst, ops.read host reader ctx h raw state = ok (.Ok id,dst,next) ∧
        ItemResult ctx h memo known (gvrSup f i d l e) e u (wrap id) dst (itemCells e) ∧
        (∀ after, HeapExtends dst after → WfHeap ctx.program.exprs.nodes.val after →
          given.reads_elem ctx after memo known (gvrSup f i d l e) e u =
            ok (.Done (alloc.vec.Vec.new _) (wrap id),after)) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason part, ops.read host reader ctx h raw state = ok (.Err reason,part,next) ∧
        HeapExtends h part ∧ WfHeap ctx.program.exprs.nodes.val part ∧
        GrowthStop m (prior ++ writes) reason

theorem StrictHost.list_item (b : StrictHost host m live) (width : m.bits = Usize.numBits) :
    ItemDelivery host m live ctx c memo f i d l e items bound Independent plainReader () .Val := by
  intro state prior h here paid data known room small u mem
  obtain ⟨⟨es,model⟩,few,Φ,label,E,ind,typed,source,member,each⟩ := data
  obtain ⟨value,rep,shape,fit⟩ := each u mem
  obtain ⟨raw,node⟩ := reqValRep_node rep
  obtain ⟨off,_⟩ | ⟨_,charge,next,call⟩ :=
    b.element (src := gvrSup f i d l e) (rv := u) width here paid
      (ga_pure model few) (by omega) (by omega : h.cells.val.length + 2 ≤ bound) typed rep fit shape node known memo
  · exact (off ind).elim
  refine ⟨raw,node,_,.plain charge,next,?_⟩
  simp only [paths.PlainItem.Insts.Lemma_irEvalPathsItemReaderUsize.read]
  rcases call with ⟨id,dst,inserted,read,active,granted⟩ | stop
  · obtain ⟨v,validValue⟩ := read.value
    refine .inl ⟨id,dst,?_,⟨read.read,read.grows,_,.val validValue⟩,?_,active,granted⟩
    · simp [inserted,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    intro after ext valid
    exact gv_reads_elem_stable ctx h dst after c memo memo es es known _ e u Φ Φ.instance
      label (.list E) E value _ _ model (sizeNodes_of_program model.1.2.2.2) member source typed
      rep (by cases ind <;> trivial) read.read ext
      (ga_stepEnv_ext model (heapExtends_trans read.grows.1 ext) valid) (List.prefix_refl _)
  · obtain ⟨reason,part,call,rest⟩ := stop
    refine .inr ⟨reason,part,?_,rest⟩
    simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

theorem StrictHost.item_loop {α R : Type} {ops : paths.ItemReader R α} {reader : R}
    {wrap : α → outcome.Outcome}
    (delivery : ItemDelivery host m live ctx c memo f i d l e items bound kind ops reader wrap)
    {state : M} {prior : List Event} {h : heap.Heap} {ids : alloc.vec.Vec α} {j : Usize}
    (here : live state prior) (paid : Passed m prior)
    (data : IndependentList kind ctx h c memo f i d l e items bound) (known : given.KnownPaths)
    (size : ids.val.length = if start = 0#usize then j.val else 0)
    (room : h.cells.val.length + itemCells e * (items.val.length - j.val) + 64 ≤ Usize.max)
    (le : h.cells.val.length + itemCells e * (items.val.length - j.val) + 2 ≤ bound) :
    let call := paths.try_items_loop ops host reader ctx.program ctx.annotations ctx.tables ctx.request h
      items.deref start ids state j
    ∃ writes, InputListCost bound writes ∧ ∃ next,
      (∃ dst result values, call = ok (.Ok result,dst,next) ∧
        ItemPass ctx memo known f i d l e items wrap (itemCells e) h j dst values ∧
        result.val = ids.val ++ (if start = 0#usize then values else []) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason part, call = ok (.Err reason,part,next) ∧
        HeapExtends h part ∧ WfHeap ctx.program.exprs.nodes.val part ∧
        GrowthStop m (prior ++ writes) reason := by
  dsimp only
  unfold paths.try_items_loop
  rw [loop.eq_1]
  dsimp only
  rw [paths.try_items_loop.body]
  by_cases lt : j.val < items.val.length
  · have cmp : ¬ j ≥ items.deref.len := by simp [deref_val]; scalar_tac
    have read := List.getElem?_eq_getElem lt
    have index : Slice.index_usize items.deref j = ok items.val[j.val] :=
      slice_index_ok (by rw [deref_val]; exact read)
    have eta : context.Ctx.mk ctx.program ctx.annotations ctx.tables ctx.request = ctx := rfl
    have reserve : itemCells e ≤ itemCells e * (items.val.length - j.val) :=
      Nat.le_mul_of_pos_right _ (by omega)
    obtain ⟨raw,node,_,cost,next,⟨id,dst,call,item,stable,active,granted⟩ |
        ⟨reason,part,call,ext,wf,denied⟩⟩ :=
      delivery here paid data known (by omega) (by omega) (List.getElem_mem lt)
    case inr =>
      refine ⟨_,.item cost,next,.inr ⟨reason,part,?_,ext,wf,denied⟩⟩
      simp only [cmp,ite_false,index,bind_ok,vec_index_ok node,eta,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      simp
    have less : j < items.len := by simp [alloc.vec.Vec.len]; scalar_tac
    obtain ⟨k,inc,advance⟩ := s1_spec_exists (show (j + 1#usize) ⦃ k => k.val = j.val + 1 ⦄ by step*)
    have tail : itemCells e * (items.val.length - j.val) =
        itemCells e * (items.val.length - k.val) + itemCells e := by
      conv => lhs; rw [show items.val.length - j.val = items.val.length - k.val + 1 by omega]
      rw [Nat.mul_add,Nat.mul_one]
    obtain ⟨filled,fill,contents,full⟩ :
        ∃ filled : alloc.vec.Vec α,
          (if start = 0#usize then ids.push id else ok ids) = ok filled ∧
          filled.val = ids.val ++ (if start = 0#usize then [id] else []) ∧
          filled.val.length = (if start = 0#usize then k.val else 0) := by
      by_cases zero : start = 0#usize
      · simp only [zero,ite_true] at size ⊢
        obtain ⟨filled,fill,contents⟩ := s1_spec_exists (alloc.vec.Vec.push_spec ids id (by scalar_tac))
        exact ⟨filled,fill,contents,by simp [contents,size,advance]⟩
      · exact ⟨ids,by simp [zero],by simp [zero],by simpa [zero] using size⟩
    have growth := item.grows.2.2.1
    obtain ⟨_,rest,t,ret⟩ :=
      StrictHost.item_loop delivery (ids := filled) (j := k) active granted
        (data.extend item.grows) known full (by omega) (by omega)
    refine ⟨_,.append (.item cost) rest,t,?_⟩
    rw [← List.append_assoc]
    simp only [cmp,ite_false,index,bind_ok,vec_index_ok node,eta,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,fill,inc]
    rcases ret with ⟨final,result,values,done,run,eq,alive,pass⟩ |
        ⟨why,part,failed,ext,wf,denied⟩
    · exact .inl ⟨_,result,_,done,.next less inc advance read item stable run,
        by rw [eq,contents]; by_cases zero : start = 0#usize <;> simp [zero,List.append_assoc,
          List.append_nil],alive,pass⟩
    · exact .inr ⟨why,part,failed,heapExtends_trans item.grows.1 ext,wf,denied⟩
  · have done : j ≥ items.deref.len := by simp [deref_val]; scalar_tac
    have endOf : ¬ j < items.len := by simp [alloc.vec.Vec.len]; scalar_tac
    obtain ⟨_,model⟩ := data.model
    refine ⟨[],.empty,state,.inl ⟨h,ids,[],?_,.finish endOf model.2.1.2.2.1,by simp,
      by simpa using here,by simpa using paid⟩⟩
    simp [done]
termination_by items.val.length - j.val
decreasing_by omega

end Lemma.Ir.Execution
