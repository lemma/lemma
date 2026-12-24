module
public import Proofs.Query.FieldRuns
import Proofs.Machine.Stacks
import Proofs.Query.RustSearchChoices

/-! Compact in place. The prefix contains exactly the retained rows in
    order, and writes never touch the unread suffix. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions query.machine PlanRoom Classical

variable {M : Type} {m : Machine} {live : M → List Event → Prop}
    {frame : cells.FrameBuffer M} {outer : plan.premises.TableBuffer M (alloc.vec.Vec Usize)}
    {word : plan.premises.TableBuffer M Usize} {bits : plan.premises.TableBuffer M Bool}
    {idx : table.IndexBuffer M} {ctx : context.Ctx} {h : heap.Heap} {sel : Selection}
    {seeds : Slice Bool} {keep : Nat × Bool → Prop} {limit : Nat} {labels : table.KeyTable}
    {gs : List GivenAt} {state : M} {prior : List Event}

theorem Filtered.prepend {writes : List Event}
    {call : Result (core.result.Result (alloc.vec.Vec GivenAt) storage.Stop × heap.Heap × M)}
    (fit : Addressable m.bits writes)
    (tail : call ⦃ r => Filtered m live (prior ++ writes) h keep gs r ⦄) :
    call ⦃ r => Filtered m live prior h keep gs r ⦄ := by
  refine spec_mono tail ?_
  rintro r ⟨eq,more,space,answer⟩
  rw [List.append_assoc] at answer
  exact ⟨eq,_,fit.append space,answer⟩

private theorem finish_filter {out : alloc.vec.Vec GivenAt}
    (exactly : out.val = gs.filter fun g => decide (keep (fieldOf g)))
    (active : live state prior) (paid : Passed m prior) :
    Filtered m live prior h keep gs (.Ok out,h,state) := by
  refine ⟨rfl,[],by simp [Addressable],.inl ?_⟩
  rw [List.append_nil]
  exact ⟨active,paid,out,rfl,exactly⟩

set_option maxHeartbeats 600000 in
private theorem compact {givens : alloc.vec.Vec GivenAt} {kept i : Usize}
    {labels : table.KeyTable} {state : M} {prior : List Event}
    (calls : FieldRuns frame outer word bits idx m live ctx h sel seeds keep limit)
    (small : gs.length ≤ limit) (size : givens.val.length = gs.length)
    (atRow : i.val ≤ gs.length) (behind : kept.val ≤ i.val)
    (saved : givens.val.take kept.val = (gs.take i.val).filter fun g => decide (keep (fieldOf g)))
    (unread : ∀ j, i.val ≤ j → givens.val[j]? = gs[j]?)
    (cache : FieldCache keep labels i.val) (active : live state prior) (paid : Passed m prior) :
    filter_loop frame outer word bits idx ctx.program ctx.annotations ctx.tables ctx.request h
      sel.memo sel.target sel.guards seeds givens state labels kept i ⦃ r =>
        Filtered m live prior h keep gs r ⦄ := by
  have cap := givens.property
  have len := alloc.vec.Vec.len_val givens
  simp only [alloc.vec.Vec.length] at len
  unfold filter_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < givens.len
  case neg =>
    have done : i.val = gs.length := by scalar_tac
    rw [done,List.take_length] at saved
    simp only [filter_loop.body,lt,↓reduceIte]
    by_cases shrink : kept < givens.len
    · have first : (0#usize).val < givens.val.length := by scalar_tac
      obtain ⟨dst,resize,vals⟩ := spec_imp_exists (alloc.vec.Vec.resize_spec
        GivenAt.Insts.CoreCloneClone givens kept givens.val[(0#usize).val] (by rfl))
      simp only [shrink,↓reduceIte,vec_index_ok (List.getElem?_eq_getElem first),bind_ok,
        resize,spec_ok]
      exact finish_filter (by rw [vals,QuerySearch.resize_eq_take _ _ _ (by scalar_tac),saved])
        active paid
    · have all : kept.val = givens.val.length := by scalar_tac
      rw [all,List.take_length] at saved
      simp only [shrink,↓reduceIte,bind_ok,spec_ok]
      exact finish_filter saved active paid
  have inside : i.val < gs.length := by scalar_tac
  have get := (unread i.val le_rfl).trans (List.getElem?_eq_getElem inside)
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  obtain ⟨⟨r,h1,t,s⟩,call,eq,writes,space,res⟩ := spec_imp_exists
    (calls gs[i.val] labels i.val state prior (by omega) cache active paid)
  dsimp only at eq res
  subst h1
  simp only [filter_loop.body,lt,↓reduceIte,vec_index_ok get,call,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rcases res with ⟨here,pass,next,out,rfl,answer⟩ | ⟨rfl,denied⟩
  case inr =>
    simp only [bind_ok,WorldId.from_err,spec_ok]
    exact ⟨rfl,_,space,.inr ⟨rfl,denied⟩⟩
  rw [← succ] at next
  cases out
  · simp only [Bool.false_eq_true,↓reduceIte,bind_ok,uncurry,add]
    refine Filtered.prepend space (compact calls small size (by omega) (by omega) ?_
      (fun k after => unread k (by omega)) next here pass)
    rw [succ,List.take_succ_eq_append_getElem inside,List.filter_append]
    simp [saved,← answer]
  · have fit : kept.val < givens.val.length := by omega
    obtain ⟨k,advance,incK⟩ := usize_add_ok (x := kept) (y := 1#usize) (by scalar_tac)
    have after : k.val = kept.val + 1 := by scalar_tac
    simp only [↓reduceIte,vec_index_mut_ok (List.getElem?_eq_getElem fit),bind_ok,uncurry,advance,add]
    refine Filtered.prepend space (compact (givens := givens.set kept gs[i.val]) (kept := k)
      calls small (by simp [alloc.vec.Vec.set_val_eq,size]) (by omega) (by omega) ?_ ?_ next here pass)
    · rw [succ,List.take_succ_eq_append_getElem inside,List.filter_append,after,alloc.vec.Vec.set_val_eq,
        Lemma.Machine.take_set_succ _ _ _ fit,saved]
      simp [answer.mp rfl]
    · intro p later
      rw [alloc.vec.Vec.set_val_eq,List.getElem?_set_ne (by omega),unread p (by omega)]
termination_by gs.length - i.val
decreasing_by all_goals omega

theorem FieldRuns.filter_loop
    (calls : FieldRuns frame outer word bits idx m live ctx h sel seeds keep limit)
    (givens : alloc.vec.Vec GivenAt) (small : givens.val.length ≤ limit)
    (cache : FieldCache keep labels 0) (active : live state prior) (paid : Passed m prior) :
    query.conditions.filter_loop frame outer word bits idx ctx.program ctx.annotations ctx.tables
      ctx.request h sel.memo sel.target sel.guards seeds givens state labels 0#usize 0#usize ⦃ r =>
        Filtered m live prior h keep givens.val r ⦄ :=
  compact calls small rfl (by simp) (by simp) (by simp) (fun _ _ => rfl) cache active paid

end Lemma.Ir.Execution.Conditions
