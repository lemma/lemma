module
public import Proofs.Query.LabelScanInput
public import Proofs.Query.LabelScanParts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions

variable {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root p : outcome.Place} {π : Place}
  {M : Type} {state : M} {buf : cells.FrameBuffer M}
  {e : Entry} {n : Nat} {prior : Slice Bool} {test : Place → Bool}

theorem free_at_spec (input : QueryInputs ctx h c memo es root π)
    (get : es[n]? = some e)
    (bits : prior.val = (es.take n).map fun a => test a.place)
    (place : PlaceRep ctx.program.exprs.nodes.val h p e.place)
    (label : Usize × Bool) (readable : MemberReads buf state) :
    free_at buf ctx h memo prior p label state = ok
      (.Ok (LabelFree.visit c.prog (label.1.val,label.2) test e.place),h,state) := by
  obtain ⟨⟨Φ,x⟩,result,reads⟩ := e
  obtain ⟨scope,expr⟩ := place
  dsimp only at scope expr ⊢
  have step := input.total.1.2 n _ get
  unfold free_at
  cases expr with
  | givenNone form index =>
    rw [vec_index_ok form,bind_ok]
    simp only [free_input_spec input scope index label test,bind_ok]
  | @«name» _ u l form index =>
    cases step with
    | «name» hd hm hit =>
      obtain ⟨inst,read,hinst⟩ := spec_imp_exists (gv_frame_instance scope)
      obtain ⟨j,a,_,ha,eq⟩ := read_earlier input.total.1 get (List.mem_singleton_self _)
      obtain ⟨q,hq,call⟩ := readable input hinst index hd hm
        ⟨a,List.mem_of_getElem? ha,eq⟩
      obtain ⟨k,found,atBit⟩ := prior_read input get bits hq (List.mem_singleton_self _)
      simp only [vec_index_ok form,bind_ok,read,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        found,slice_index_ok atBit,LabelFree.visit,hd,Option.bind_some,hm]
  | prim form args =>
    have call := free_parts_spec input get bits scope args (fun _ part => .strict part)
    simp only [vec_index_ok form,bind_ok,call,LabelFree.visit]
  | violate form _ args _ =>
    have call := free_parts_spec input get bits scope args (fun _ part => .stated part)
    simp only [vec_index_ok form,bind_ok,call,LabelFree.visit]
  | @isVeto _ a x form child =>
    have rep : PlaceRep ctx.program.exprs.nodes.val h {p with expr := a} ⟨Φ,x⟩ := ⟨scope,child⟩
    obtain ⟨k,found,atBit⟩ := prior_read input get bits rep (InspectionScan.Edge.inspect.read step)
    simp only [vec_index_ok form,bind_ok,found,slice_index_ok atBit,LabelFree.visit]
  | _ => rw [vec_index_ok (by assumption),bind_ok]; rfl

end Lemma.Ir.Execution.Conditions
