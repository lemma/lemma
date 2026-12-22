module
public import Proofs.Machine.InputItems
public import Proofs.Plan.TypingFormsKit

/-! The second pass has one value per element. Strict collection thus
returns the same IDs in order, and only the thunk and list writes remain. -/

@[expose] public section
open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir HeapSpec Lists Lemma.eval

variable {ctx : context.Ctx} {h dst out : heap.Heap} {memo : outcome.Memo}
    {known : given.KnownPaths} {e : ir.syntax.Elem} {items values : alloc.vec.Vec Usize}
    {f i d l j : Usize}

private theorem strict_ids {os : alloc.vec.Vec outcome.Outcome}
    (h : heap.Heap) (records : os.val = values.val.map outcome.Outcome.Val) :
    outcomes.strict h os.deref = ok (.Values values,h) := by
  have hall : ∀ o ∈ os.deref.val, S1IsVal o = true := by simp [deref_val,records,S1IsVal]
  obtain ⟨r,hr,test⟩ := spec_imp_exists (s1_all_val os.deref)
  obtain ⟨vs,hv,hvs⟩ := spec_imp_exists (s1_strict_loop os.deref (alloc.vec.Vec.new Usize) 0#usize
    (by simp) (by simp [alloc.vec.Vec.new]) (by simpa using hall))
  have eq : vs = values := by
    apply alloc.vec.Vec.ext
    simpa [alloc.vec.Vec.new,deref_val,records,List.filterMap_map,Function.comp_def,S1ValOf] using hvs
  simp only [outcomes.strict,outcomes.values_of,hr,test.mpr hall,bind_ok,ite_true,hv,eq]

theorem finish_values {xs : List Value} {os : alloc.vec.Vec outcome.Outcome}
    (reads : alloc.vec.Vec outcome.Place)
    (valid : WfHeap ctx.program.exprs.nodes.val out)
    (direct : outcomes.strict out os.deref = ok (.Values values,out))
    (related : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val out) (ids values) xs)
    (count : values.val.length = items.val.length)
    (len : items.val.length ≤ stepRoom)
    (space : out.cells.val.length + items.val.length + 2 ≤ Usize.max) :
    ∃ thunks last id final,
      gvrListFin (γ := heap.Heap × Usize) out reads os =
        ok (.done (.Done reads (.Val id),final)) ∧
      ReadyRun ctx.program.exprs.nodes.val out values.val last (alloc.vec.Vec.val thunks) ∧
      Grew ctx.program.exprs.nodes.val out last items.val.length ∧
      thunks.val.length = items.val.length ∧ cells.value_list last thunks = ok (id,final) := by
  have size := related.length_eq
  simp only [ids,List.length_map] at size
  have loop := gvr_thunks_loop values xs out related (by omega) out
    (alloc.vec.Vec.new Usize) 0#usize (by simp) (Grew.refl valid)
    (by simp [ids,alloc.vec.Vec.new])
  obtain ⟨⟨last,thunks⟩,call,g,th,trace⟩ := s1_spec_exists loop
  simp only [count] at g
  simp at trace
  have n : thunks.val.length = items.val.length := by
    have := th.length_eq
    simp [ids] at this
    omega
  obtain ⟨⟨id,final⟩,make,-⟩ := s1_spec_exists
    (value_list_spec last thunks (xs.map Thunk.ready) g.2.1 (by have := g.2.2.1; omega) (by omega) th)
  refine ⟨thunks,last,id,final,?_,trace,g,n,make⟩
  simp [gvrListFin,direct,call,make,uncurry]

theorem finish_items {suffix : List Usize}
    (first : ItemPass ctx memo known f i d l e items outcome.Outcome.Val (itemCells e) h j dst suffix)
    (all : ItemPass ctx memo known f i d l e items outcome.Outcome.Val (itemCells e) dst 0#usize out values.val)
    (len : items.val.length ≤ stepRoom)
    (space : out.cells.val.length + items.val.length + 2 ≤ Usize.max) :
    ∃ thunks last id final,
      given.reads_top_loop0 ctx.program ctx.annotations ctx.tables ctx.request.values
        ctx.request.entries ctx.request.first h memo known f i d l e items j =
          ok (.Done (alloc.vec.Vec.new _) (.Val id),final) ∧
      ReadyRun ctx.program.exprs.nodes.val out values.val last (alloc.vec.Vec.val thunks) ∧
      Grew ctx.program.exprs.nodes.val out last items.val.length ∧
      thunks.val.length = items.val.length ∧ cells.value_list last thunks = ok (id,final) := by
  obtain ⟨growth,count,each⟩ := ItemPass.summary all
  simp at count
  obtain ⟨os,second,records⟩ := ItemPass.collect all (alloc.vec.Vec.new _) rfl
  have direct := strict_ids (values := values) out (os := os) (by simpa [alloc.vec.Vec.new] using records)
  obtain ⟨xs,related⟩ := Typing.forall₂_exists (R := ValueRep ctx.program.exprs.nodes.val out)
    (ids values) (by
      intro id included
      obtain ⟨v,mem,rfl⟩ := List.mem_map.mp included
      obtain ⟨x,rep⟩ := each v mem
      cases rep with
      | val hv => exact ⟨_,hv⟩)
  obtain ⟨thunks,last,id,final,finish,rest⟩ :=
    finish_values (alloc.vec.Vec.new _) growth.2.1 direct related count len space
  exact ⟨thunks,last,id,final,ItemPass.scan first second finish,rest⟩

end Lemma.Machine
