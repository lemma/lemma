module
public import Proofs.Query.ConditionBindScan

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions query.machine QueryRequired QueryContract PlanRoom

variable {c : Ctx} {d : Region c} {ctx : eval.context.Ctx} {memo : outcome.Memo}
  {root : outcome.Place} {π : Place} {es : List Entry} {e : Entry} {h cur : heap.Heap}
  {i id : Usize} {M : Type} {buf : ScanBuffers M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {a : Answers} {ps : List Place} {n : Nat}

abbrev ScanBuffers.bind (buf : ScanBuffers M) :=
  Answers.bind buf.index buf.frame buf.app buf.flags

set_option maxHeartbeats 600000 in
theorem bind_step_fallible (input : QueryInputs ctx h c memo es root π)
    (scans : Scans buf m live d ctx h memo es)
    (valid : ScanHeap d ctx.program.exprs.nodes.val es h cur i.val)
    (b : BoundRows d ps n es i.val cur a)
    (get : es[i.val]? = some e) (slot : ColumnSlot d ps n e.place id)
    (here : live state prior) (paid : Passed m prior) :
    (∃ writes, Addressable m.bits writes ∧ ∃ dst out next,
      (buf.bind a ctx cur memo i id state = ok (.Ok (),dst,out,next) ∧
        directBuffers.bind a ctx cur memo i id () = ok (.Ok (),dst,out,()) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        ScanHeap d ctx.program.exprs.nodes.val es h out (i.val+1) ∧
        BoundRows d ps n es (i.val+1) out dst) ∨
      (buf.bind a ctx cur memo i id state = ok (.Err .Refused,dst,out,next) ∧
        GrowthStop m (prior ++ writes) .Refused)) ∨
    (heapRoom < h.cells.val.length + probeCells d es es.length + 1 ∧
      ∃ out, directBuffers.bind a ctx cur memo i id () = ok (.Err .Index,a,out,())) := by
  obtain ⟨entry,read,rel⟩ := Lemma.Link.forall₂_getElem?' input.memo.1 get
  have pick : (es.map Entry.place)[i.val]? = some e.place := by simp [get]
  have size : a.sets.len.val = n+1 := by simpa using b.count
  obtain ⟨last,sub,eq⟩ := gv_sub1 a.sets.len (by omega)
  have lastEq : last.val = n := by omega
  have lt := (List.getElem?_eq_some_iff.mp get).1
  have cap : es.length ≤ Usize.max := input.memo.1.length_eq ▸ memo.entries.property
  obtain ⟨v,push,eqv⟩ := gv_push_ok a.rows id (by rw [b.length]; omega)
  have skip (plain : d.active e.place → probe e.place.expr = false) :=
    b.push eqv pick slot (b.plain slot plain)
  unfold ScanBuffers.bind Answers.bind
  simp only [vec_index_ok read,bind_ok,sub]
  rcases slot with ⟨equal,inactive⟩ | ⟨before,loc,active⟩
  · have same := usize_ext (equal.trans lastEq.symm)
    left
    cases same
    simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte,push,bind_ok]
    refine ⟨[],by simp [Addressable],_,_,_,.inl ⟨rfl,rfl,?_,?_,valid.skip,?_⟩⟩
    · simpa using here
    · simpa using paid
    · exact skip (fun active => (inactive active).elim)
  have ne : id ≠ last := fun same => by rw [same,lastEq] at before; omega
  simp only [bne_iff_ne.mpr ne,↓reduceIte,probe_spec (ctx := ctx) rel.1,bind_ok]
  cases test : probe e.place.expr
  case false =>
    left
    simp only [Bool.false_eq_true,↓reduceIte,push,bind_ok]
    exact ⟨[],by simp [Addressable],_,_,_,.inl ⟨rfl,rfl,by simpa using here,by simpa using paid,
      valid.skip,skip (fun _ => test)⟩⟩
  rcases scan_probe_fallible input get active test valid with
    ⟨ids,out,plain,grew,ext,keys⟩ | ⟨large,out,failed⟩
  case inr =>
    unfold ScanBuffers.scan at failed
    refine .inr ⟨large,out,?_⟩
    simp only [↓reduceIte,failed,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err]
  left
  obtain ⟨writes,fit,next,answer⟩ := scans get active test valid plain here paid
  unfold ScanBuffers.scan at plain
  rcases answer with ⟨call,alive,grants⟩ | ⟨failed,call,denied⟩
  · unfold ScanBuffers.scan at call
    have readKey := List.getElem?_eq_getElem (show id.val < a.sets.val.length by rw [b.count]; omega)
    simp only [↓reduceIte,call,plain,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      vec_index_mut_ok readKey,push]
    obtain ⟨updated,new⟩ := b.update before loc ext keys
    exact ⟨writes,fit,_,out,next,.inl ⟨rfl,rfl,alive,grants,grew,
      updated.push eqv pick (.inr ⟨before,loc,active⟩) new⟩⟩
  · unfold ScanBuffers.scan at call
    simp only [↓reduceIte,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err]
    exact ⟨writes,fit,_,failed,next,.inr ⟨rfl,denied⟩⟩

theorem bind_step (input : QueryInputs ctx h c memo es root π)
    (space : h.cells.val.length + probeCells d es es.length + 1 ≤ heapRoom)
    (scans : Scans buf m live d ctx h memo es)
    (valid : ScanHeap d ctx.program.exprs.nodes.val es h cur i.val)
    (b : BoundRows d ps n es i.val cur a)
    (get : es[i.val]? = some e) (slot : ColumnSlot d ps n e.place id)
    (here : live state prior) (paid : Passed m prior) :
    ∃ writes, Addressable m.bits writes ∧ ∃ dst out next,
      (buf.bind a ctx cur memo i id state = ok (.Ok (),dst,out,next) ∧
        directBuffers.bind a ctx cur memo i id () = ok (.Ok (),dst,out,()) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        ScanHeap d ctx.program.exprs.nodes.val es h out (i.val+1) ∧
        BoundRows d ps n es (i.val+1) out dst) ∨
      (buf.bind a ctx cur memo i id state = ok (.Err .Refused,dst,out,next) ∧
        GrowthStop m (prior ++ writes) .Refused) := by
  exact (bind_step_fallible input scans valid b get slot here paid).resolve_right
    (fun overflow => (Nat.not_lt.mpr space) overflow.1)

end Lemma.Ir.Execution.Conditions
