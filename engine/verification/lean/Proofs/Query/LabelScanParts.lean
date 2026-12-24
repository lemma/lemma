module
public import Proofs.Query.LabelScan
public import Proofs.Query.ConditionAlign

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks

variable {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π : Place}
  {e : Entry} {n : Nat} {prior : Slice Bool} {test : Place → Bool}
  {frame : Usize} {Φ : Frame} {args : Slice Usize} {xs : List Expr}

theorem prior_read (input : QueryInputs ctx h c memo es root π)
    (get : es[n]? = some e)
    (bits : prior.val = (es.take n).map fun a => test a.place)
    {p : outcome.Place} {q : Place}
    (place : PlaceRep ctx.program.exprs.nodes.val h p q) (read : q ∈ e.reads) :
    ∃ j, entry memo p = ok j ∧ prior.val[j.val]? = some (test q) := by
  obtain ⟨i,row,lt,atRow,rfl⟩ := read_earlier input.total.1 get read
  obtain ⟨r,raw,atRaw⟩ := concrete input.wf.2.2.1 input.wf.1.1 input.memo atRow place
  obtain ⟨j,found,index⟩ := locate input.memo.2.2
    (Lists.entries_nodup input.wf.2.2.1 input.wf.1.1 input.memo.1 input.total.1.1) raw atRaw
  exact ⟨j,by simp [entry,found],by simp [bits,index,List.getElem?_take_of_lt lt,atRow]⟩

theorem free_parts_loop_spec (input : QueryInputs ctx h c memo es root π)
    (get : es[n]? = some e)
    (bits : prior.val = (es.take n).map fun a => test a.place)
    (scope : FrameRep ctx.program.exprs.nodes.val h frame.val Φ)
    (rep : List.Forall₂ (fun id : Usize => ExprRep ctx.program.exprs.nodes.val id.val) args.val xs)
    (read : ∀ x ∈ xs, (⟨Φ,x⟩ : Place) ∈ e.reads) (i : Usize) (free : Bool) :
    free_parts_loop memo prior frame args i free =
      ok (free && (xs.drop i.val).all fun x => test ⟨Φ,x⟩) := by
  have count := rep.length_eq
  have size : args.len.val = args.val.length := by simp
  unfold free_parts_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < args.len
  case neg =>
    have done : xs.length ≤ i.val := by scalar_tac
    simp [free_parts_loop.body,lt,List.drop_eq_nil_of_le done]
  cases free with
  | false => simp [free_parts_loop.body,lt]
  | true =>
    have inside : i.val < args.val.length := by scalar_tac
    have inList : i.val < xs.length := by omega
    have atArg := List.getElem?_eq_getElem inside
    obtain ⟨x,hx,rx⟩ := Lemma.Ir.forall₂_getElem? rep atArg
    have place : PlaceRep ctx.program.exprs.nodes.val h ⟨frame,args.val[i.val]⟩ ⟨Φ,x⟩ := ⟨scope,rx⟩
    obtain ⟨k,found,atBit⟩ := prior_read input get bits place (read x (List.mem_of_getElem? hx))
    obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have succ : j.val = i.val + 1 := by scalar_tac
    have eq := Option.some.inj ((List.getElem?_eq_getElem inList).symm.trans hx)
    simp only [free_parts_loop.body,lt,↓reduceIte,slice_index_ok atArg,found,slice_index_ok atBit,
      add,bind_ok]
    refine Eq.trans (free_parts_loop_spec input get bits scope rep read j (test ⟨Φ,x⟩)) ?_
    rw [List.drop_eq_getElem_cons inList]
    simp [eq,succ]
termination_by args.val.length - i.val
decreasing_by omega

theorem free_parts_spec {v : alloc.vec.Vec Usize}
    (input : QueryInputs ctx h c memo es root π)
    (get : es[n]? = some e)
    (bits : prior.val = (es.take n).map fun a => test a.place)
    (scope : FrameRep ctx.program.exprs.nodes.val h frame.val Φ)
    (rep : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val) (ids v) xs)
    (read : ∀ x ∈ xs, InspectionScan.Edge c.prog e.place ⟨Φ,x⟩) :
    free_parts memo prior frame v.deref = ok (xs.all fun x => test ⟨Φ,x⟩) := by
  have operands : List.Forall₂ (fun id : Usize => ExprRep ctx.program.exprs.nodes.val id.val)
      v.deref.val xs := by simpa [alloc.vec.Vec.deref,Link.ids,List.forall₂_map_left_iff] using rep
  simpa only [free_parts,show (0#usize).val = 0 from rfl,List.drop_zero,Bool.true_and] using
    free_parts_loop_spec input get bits scope operands
      (fun x mem => (read x mem).read (input.total.1.2 _ _ get)) 0#usize true

end Lemma.Ir.Execution.Conditions
