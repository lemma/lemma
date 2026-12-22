module
public import Proofs.Machine.SuppliedRange
public import Proofs.Steps.GivenReadsListLoop

/-! A supplied list visits items in request order. Its first visit
establishes every outcome in the heap. A repeated visit then reuses that
exact entry, including for duplicate elements. -/

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir HeapSpec Lists Lemma.eval

/-- An item with no external reads may yield a value or a complete
violation. Its replay preserves the physical ID in either case. -/
structure ItemResult (ctx : context.Ctx) (h : heap.Heap) (memo : outcome.Memo)
    (known : given.KnownPaths) (src : given.Sup) (e : ir.syntax.Elem) (rv : Usize)
    (result : outcome.Outcome) (out : heap.Heap) (charge : Nat) : Prop where
  read : given.reads_elem ctx h memo known src e rv = ok (.Done (alloc.vec.Vec.new _) result,out)
  grows : Grew ctx.program.exprs.nodes.val h out charge
  value : ∃ v, OutcomeRep ctx.program.exprs.nodes.val out result v

inductive ItemPass (ctx : context.Ctx) (memo : outcome.Memo) (known : given.KnownPaths)
    (f i d l : Usize) (e : ir.syntax.Elem) (items : alloc.vec.Vec Usize)
    {α : Type} (result : α → outcome.Outcome) (charge : Nat) :
    heap.Heap → Usize → heap.Heap → List α → Prop where
  | finish {h j} : ¬ j < items.len → WfHeap ctx.program.exprs.nodes.val h →
      ItemPass ctx memo known f i d l e items result charge h j h []
  | next {h h' out j k u id values} :
      j < items.len → j + 1#usize = ok k → k.val = j.val + 1 → items.val[j.val]? = some u →
      ItemResult ctx h memo known (gvrSup f i d l e) e u (result id) h' charge →
      (∀ endHeap, HeapExtends h' endHeap → WfHeap ctx.program.exprs.nodes.val endHeap →
        given.reads_elem ctx endHeap memo known (gvrSup f i d l e) e u =
          ok (.Done (alloc.vec.Vec.new _) (result id),endHeap)) →
      ItemPass ctx memo known f i d l e items result charge h' k out values →
      ItemPass ctx memo known f i d l e items result charge h j out (id :: values)

variable {ctx : context.Ctx} {h dst out : heap.Heap} {memo : outcome.Memo}
    {known : given.KnownPaths} {e : ir.syntax.Elem} {items : alloc.vec.Vec Usize}
    {f i d l j : Usize} {α : Type} {result : α → outcome.Outcome} {charge : Nat} {values : List α}

variable (run : ItemPass ctx memo known f i d l e items result charge h j out values)
include run

theorem ItemPass.summary :
    Grew ctx.program.exprs.nodes.val h out (charge * values.length) ∧
    values.length = items.val.length - j.val ∧
    ∀ id ∈ values, ∃ v, OutcomeRep ctx.program.exprs.nodes.val out (result id) v := by
  induction run with
  | finish done valid =>
    have size := not_lt.mp done
    simp [alloc.vec.Vec.len] at size
    exact ⟨Grew.refl valid,by simp; omega,by simp⟩
  | @next _ _ _ a b _ _ _ lt _ next _ item _ _ ih =>
    obtain ⟨growth,len,all⟩ := ih
    have less : a.val < items.val.length := by simpa [alloc.vec.Vec.len] using lt
    refine ⟨(item.grows.trans growth).mono (by simp [Nat.mul_add]; omega),by simp; omega,?_⟩
    intro id mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · obtain ⟨v,value⟩ := item.value
      exact ⟨v,heapExtends_outcome growth.1 value⟩
    · exact all id earlier

theorem ItemPass.reuse (ext : HeapExtends out dst) (valid : WfHeap ctx.program.exprs.nodes.val dst) :
    ItemPass ctx memo known f i d l e items result charge dst j dst values := by
  induction run with
  | finish done => exact .finish done valid
  | next lt inc val index item stable more ih =>
    have larger := heapExtends_trans (ItemPass.summary more).1.1 ext
    obtain ⟨v,value⟩ := item.value
    exact .next lt inc val index ⟨stable dst larger valid,(Grew.refl valid).mono (Nat.zero_le _),
      v,heapExtends_outcome larger value⟩ (fun z hz => stable z (heapExtends_trans larger hz)) (ih ext)

theorem ItemPass.collect (os : alloc.vec.Vec outcome.Outcome) (size : os.val.length = j.val) :
    ∃ final : alloc.vec.Vec outcome.Outcome,
      given.reads_top_loop0_loop0 ctx.program ctx.annotations ctx.tables ctx.request.values
        ctx.request.entries ctx.request.first h memo known f i d l e items
        (alloc.vec.Vec.new _) os j = ok (out,alloc.vec.Vec.new _,final) ∧
      final.val = os.val ++ values.map result := by
  induction run generalizing os with
  | finish done =>
    refine ⟨os,?_,by simp⟩
    unfold given.reads_top_loop0_loop0
    rw [loop.eq_1]
    simp [given.reads_top_loop0_loop0.body,done]
  | @next _ _ _ j k _ id _ lt inc val index item _ _ ih =>
    have less : j.val < items.len.val := by scalar_tac
    obtain ⟨os',push,eq⟩ := s1_spec_exists (alloc.vec.Vec.push_spec os (result id) (by scalar_tac))
    obtain ⟨final,call,atEnd⟩ := ih os' (by simp [eq,size,val])
    refine ⟨final,?_,by simp [atEnd,eq]⟩
    have empty : given.reads_top_loop0_loop0_loop0 (alloc.vec.Vec.new _)
        (alloc.vec.Vec.new _) 0#usize = ok (alloc.vec.Vec.new _) := by
      unfold given.reads_top_loop0_loop0_loop0
      rw [loop.eq_1]
      simp [given.reads_top_loop0_loop0_loop0.body,alloc.vec.Vec.new,alloc.vec.Vec.len]
    unfold given.reads_top_loop0_loop0
    rw [loop.eq_1]
    dsimp only
    rw [given.reads_top_loop0_loop0.body]
    simp only [lt,ite_true,vec_index_ok index,bind_ok,item.read,uncurry,given.split,push,inc,empty]
    exact call

theorem ItemPass.scan {st : outcome.Stepped} {os : alloc.vec.Vec outcome.Outcome}
    {last : heap.Heap}
    (second : given.reads_top_loop0_loop0 ctx.program ctx.annotations ctx.tables ctx.request.values
      ctx.request.entries ctx.request.first out memo known f i d l e items
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = ok (last,alloc.vec.Vec.new _,os))
    (endList : gvrListFin (γ := heap.Heap × Usize) last (alloc.vec.Vec.new _) os =
      ok (.done (st,dst))) :
    given.reads_top_loop0 ctx.program ctx.annotations ctx.tables ctx.request.values
      ctx.request.entries ctx.request.first h memo known f i d l e items j = ok (st,dst) := by
  induction run with
  | finish done =>
    unfold given.reads_top_loop0
    rw [loop.eq_1]
    dsimp only
    rw [given.reads_top_loop0.body]
    simp only [done,ite_false,second,bind_ok,uncurry_apply_pair]
    unfold gvrListFin at endList
    erw [endList]
    simp only [bind_ok]
  | next lt inc _ index item _ _ ih =>
    unfold given.reads_top_loop0
    rw [loop.eq_1]
    dsimp only
    rw [given.reads_top_loop0.body]
    simp only [lt,ite_true,vec_index_ok index,bind_ok,item.read,given.split,uncurry,inc]
    exact ih second

end Lemma.Machine
