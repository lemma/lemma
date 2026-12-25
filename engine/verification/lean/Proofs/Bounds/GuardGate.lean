module
public import Proofs.Bounds.GuardEdges
public import Proofs.Query.ConditionAdd

/-! Gate evaluation on the direct host. The registered reverse rows and
the pending counts are the same as for a granted checked call. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks QueryRequired PatternWitness PatternWitness.Work
open plan.occurrences.Direct.Insts

variable {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π : Place} {parent : Usize}
  {users : Rows} {v : Votes} {row : outcome.Entry} {split : query.conditions.Split}
  [DecidableEq Place] {e : Entry} {Φ : Frame} {base aligned : Place → Bool}

private theorem direct_choose (input : QueryInputs ctx h c memo es root π)
    {test yes no : Expr} {ty : Ty} {result : Outcome} {reads : List Place}
    (get : es[parent.val]? = some ⟨⟨Φ,.choose no [(test,yes)] ty⟩,result,reads⟩)
    (raw : memo.entries.val[parent.val]? = some row)
    (place : PlaceRep ctx.program.exprs.nodes.val h row.place ⟨Φ,.choose no [(test,yes)] ty⟩)
    (off : base ⟨Φ,.choose no [(test,yes)] ty⟩ = false)
    (flags : FlagsFor (es.map Entry.place) split.same.val aligned)
    (reg : Registered (es.map Entry.place) v users)
    (size : v.left.val.length = (es.map Entry.place).length)
    (small : ∀ q, (users q).length + 4 ≤ Usize.max) :
    ∃ dst, Votes.gate (Lemma_irPlanTypingSlot _) Lemma_irEvalCellsFrameBuffer
        v ctx h memo parent split () = ok (.Ok (),dst,h,()) ∧
      Built (es.map Entry.place) v users parent ⟨Φ,.choose no [(test,yes)] ty⟩
        (gate c.prog base aligned split.value ⟨Φ,.choose no [(test,yes)] ty⟩) dst := by
  have inside : HasEntry es ⟨Φ,.choose no [(test,yes)] ty⟩ := ⟨_,List.mem_of_getElem? get,rfl⟩
  have owner : (es.map Entry.place)[parent.val]? = some ⟨Φ,.choose no [(test,yes)] ty⟩ := by simp [get]
  obtain ⟨scope,expr⟩ := place
  dsimp only at expr scope
  cases expr with
  | @choose _ d bs _ _ _ _ form hd branches _ =>
    have len : bs.len = 1#usize := by
      apply UScalar.eq_of_val_eq
      exact s1_branches_length branches
    generalize hb : bs.val = l at branches
    cases branches with
    | @cons arm _ _ _ _ ht hy tail =>
      cases tail
      have first : bs.val[(0#usize).val]? = some arm := by rw [hb]; rfl
      obtain ⟨it,rt,kt⟩ := locate_entry input (p := ⟨row.place.frame,arm.condition⟩)
        (ρ := ⟨Φ,test⟩) ⟨scope,ht⟩ (part_entry input.total inside
          (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))
      obtain ⟨iy,ry,ky⟩ := locate_entry input (p := ⟨row.place.frame,arm.value⟩)
        (ρ := ⟨Φ,yes⟩) ⟨scope,hy⟩ (part_entry input.total inside
          (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))
      obtain ⟨id,rd,kd⟩ := locate_entry input (p := ⟨row.place.frame,d⟩)
        (ρ := ⟨Φ,no⟩) ⟨scope,hd⟩ (part_entry input.total inside
          (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))
      unfold Votes.gate
      simp only [gate,off,Bool.false_eq_true,↓reduceIte,vec_index_ok raw,vec_index_ok form,len,
        vec_index_ok first,rt,ry,rd,bind_ok,slice_index_ok (flags _ _ kt)]
      cases same : aligned ⟨Φ,test⟩ with
      | false =>
        obtain ⟨dst,call,post⟩ := direct_choice reg input.total.1.1 kt owner ky kd none size small
        exact ⟨dst,by simp [call],post⟩
      | true =>
        obtain ⟨dst,call,post⟩ := direct_choice reg input.total.1.1 kt owner ky kd
          (some split.value) size small
        exact ⟨dst,by simp [call],post⟩

theorem direct_gate (input : QueryInputs ctx h c memo es root π)
    (get : es[parent.val]? = some e)
    (off : base e.place = false)
    (flags : FlagsFor (es.map Entry.place) split.same.val aligned)
    (reg : Registered (es.map Entry.place) v users)
    (size : v.left.val.length = (es.map Entry.place).length)
    (small : ∀ q, (users q).length + allowance e.place ≤ Usize.max) :
    ∃ dst, Votes.gate (Lemma_irPlanTypingSlot _) Lemma_irEvalCellsFrameBuffer
        v ctx h memo parent split () = ok (.Ok (),dst,h,()) ∧
      Built (es.map Entry.place) v users parent e.place
        (gate c.prog base aligned split.value e.place) dst := by
  obtain ⟨row,raw,rep⟩ := (Lemma.Machine.memoRep_get input.memo).2 _ _ get
  have place := rep.1
  have owner : (es.map Entry.place)[parent.val]? = some e.place := by simp [get]
  by_cases other : Other e.place.expr
  · obtain ⟨node,form,regular⟩ := regular_node other place.2
    have cap : (strictIds node).length ≤ Usize.max := by
      rw [(strictIds_rep place.2 form).length_eq]
      have := small π
      unfold allowance at this
      omega
    obtain ⟨⟨r,⟨⟩⟩,parts,ids,rfl,eq⟩ := spec_imp_exists (try_strict_parts_spec node cap)
    have mapped := mapped_parts input get place form eq
    obtain ⟨dst,call,post⟩ := direct_strict (i := 0#usize) input reg owner (parts := ids.deref)
      (by rw [deref_val,show (0#usize).val = 0 by rfl,List.drop_zero]; exact mapped)
      (fun q => by rw [List.length_map]; exact (Nat.add_le_add_left (le_max_right _ _) _).trans (small q))
    refine ⟨dst,?_,?_⟩
    · rw [gate_parts_with (frames := Lemma_irEvalCellsFrameBuffer) raw form regular parts]
      simp only [Votes.strict,call,uncurry,bind_ok]
    · rw [ordinary_rule other off,any_built]
      exact post
  have few : ∀ q, (users q).length + 4 ≤ Usize.max :=
    fun q => (Nat.add_le_add_left (le_max_left _ _) _).trans (small q)
  rcases e with ⟨⟨Φ,x⟩,result,reads⟩
  dsimp only at other off place owner ⊢
  unfold Other at other
  split at other
  · rename_i l
    have inside : HasEntry es ⟨Φ,.name l⟩ := ⟨_,List.mem_of_getElem? get,rfl⟩
    obtain ⟨scope,expr⟩ := place
    dsimp only at expr scope
    obtain ⟨inst,read,hinst⟩ := spec_imp_exists (gv_frame_instance scope)
    have step := input.total.1.2 _ _ get
    cases step with
    | «name» hd hm hit =>
      cases expr with
      | @«name» _ u _ form label =>
        have child := name_entry input.total inside hd hm
        obtain ⟨q,hq,_,call⟩ := named_both input hinst label hd hm child
          ⟨fun _ _ v => ok ((1#usize,alloc.vec.Vec.len v),v),fun _ v _ => ok (true,(),v)⟩ ()
        obtain ⟨id,lookup,key⟩ := locate_entry input hq child
        have all : ∀ q, (users q).length < Usize.max := fun q => by have := few q; omega
        obtain ⟨dst,save,post⟩ := direct_edge reg input.total.1.1 key owner (all _)
        refine ⟨dst,?_,?_⟩
        · simp only [Votes.gate,vec_index_ok raw,vec_index_ok form,read,call,
            uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,lookup,save]
        · simp only [gate,off,Bool.false_eq_true,↓reduceIte,hd,Option.bind_some,hm,any_built,
            List.foldl_cons,List.foldl_nil]
          exact post
  · exact direct_choose input get raw place off flags reg size few
  · contradiction

end Lemma.Ir.Execution.Conditions
