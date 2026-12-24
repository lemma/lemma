module
public import Proofs.Query.LabelScanVisit
public import Proofs.Query.ConditionForms

/-! One Boolean per memo row, in memo order. Looking up an earlier row
    cannot allocate. The host can refuse only the initial bitmap. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PlanRoom plan.occurrences.Direct.Insts

variable {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π : Place}
  {M : Type} {state : M} {buf : cells.FrameBuffer M} {host : storage.Storage M}
  {label : Usize × Bool}

open Classical in
noncomputable def labelBit (P : Program) (field : Nat × Bool) (q : Place) : Bool :=
  decide (LabelFree P field q)

theorem label_detects {field : Nat × Bool} :
    (!labelBit c.prog field π) = true ↔ ¬ LabelFree c.prog field π := by
  simp [labelBit]

theorem label_flags {flags : List Bool} {field : Nat × Bool}
    (bits : flags = (es.map Entry.place).map (labelBit c.prog field)) :
    FlagsFor (es.map Entry.place) flags (labelBit c.prog field) :=
  fun i q get => by rw [bits,List.getElem?_map,get]; rfl

theorem label_free_loop_spec {i : Usize} {prior : alloc.vec.Vec Bool}
    (input : QueryInputs ctx h c memo es root π)
    (bits : prior.val = (es.take i.val).map fun e => labelBit c.prog (label.1.val,label.2) e.place)
    (limit : i.val ≤ es.length) (readable : MemberReads buf state) :
    ∃ dst : alloc.vec.Vec Bool,
      dst.val = (es.map Entry.place).map (labelBit c.prog (label.1.val,label.2)) ∧
      label_free_loop buf ctx.program ctx.annotations ctx.tables ctx.request h
        memo.entries memo.slots label state prior i = ok (.Ok dst,h,state) := by
  have count : memo.entries.val.length = es.length := input.memo.1.length_eq
  have entries := memo.entries.property
  have size := alloc.vec.Vec.len_val memo.entries
  simp only [alloc.vec.Vec.length] at size
  unfold label_free_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < memo.entries.len
  case neg =>
    have done : es.length ≤ i.val := by scalar_tac
    exact ⟨prior,by simpa [List.take_of_length_le done,Function.comp_def] using bits,
      by simp only [label_free_loop.body,lt,↓reduceIte,bind_ok]⟩
  have inside : i.val < es.length := by scalar_tac
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  let test := labelBit c.prog (label.1.val,label.2)
  have get := List.getElem?_eq_getElem inside
  obtain ⟨row,raw,rep⟩ := (Lemma.Machine.memoRep_get input.memo).2 i.val _ get
  have call := free_at_spec (prior := prior.deref) input get (by rw [deref_val]; exact bits)
    (test := test) rep.1 label readable
  have eq : LabelFree.visit c.prog (label.1.val,label.2) test es[i.val].place =
      test es[i.val].place := by
    apply Bool.eq_iff_iff.mpr
    rw [LabelFree.visit_at input.total.1 get (by intros; simp [test,labelBit])]
    simp [test,labelBit]
  rw [eq] at call
  have len : prior.val.length = i.val := by simp [bits,Nat.min_eq_left limit]
  obtain ⟨s,push,vals⟩ := gv_push_ok prior (test es[i.val].place) (by omega)
  have next : s.val = (es.take j.val).map fun e => test e.place := by
    rw [vals,bits,succ,List.take_succ_eq_append_getElem inside,List.map_append]
    rfl
  obtain ⟨dst,full,rest⟩ := label_free_loop_spec (i := j) input next (by omega) readable
  refine ⟨dst,full,?_⟩
  simp only [label_free_loop.body,lt,↓reduceIte,vec_index_ok raw,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,push,add]
  exact rest
termination_by es.length - i.val
decreasing_by omega

theorem direct_label_free (input : QueryInputs ctx h c memo es root π) (label : Usize × Bool) :
    ∃ dst : alloc.vec.Vec Bool,
      label_free Lemma_irEvalCellsFrameBuffer (Lemma_irPlanPremisesTableBuffer _) ctx h memo label () =
        ok (.Ok dst,h,()) ∧
      dst.val = (es.map Entry.place).map (labelBit c.prog (label.1.val,label.2)) := by
  obtain ⟨dst,bits,call⟩ := label_free_loop_spec (label := label)
    (prior := alloc.vec.Vec.new Bool) (i := 0#usize) input (by simp [alloc.vec.Vec.new])
    (by simp) MemberReads.direct
  exact ⟨dst,by simp only [label_free,Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,call],bits⟩

theorem label_storage {m : Machine} {live : M → List Event → Prop} {prior : List Event} {stride : Usize}
    (input : QueryInputs ctx h c memo es root π) (label : Usize × Bool)
    (fresh : FreshHost Bool host m live stride) (width : m.bits = Usize.numBits)
    (room : es.length * stride.val < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    ∃ dst : alloc.vec.Vec Bool,
      dst.val = (es.map Entry.place).map (labelBit c.prog (label.1.val,label.2)) ∧
      ∃ (out : core.result.Result (alloc.vec.Vec Bool) storage.Stop) (next : M),
        label_free (cells.FrameBuffer.Blanket host)
          (plan.premises.TableBuffer.Blanket _ host) ctx h memo label state = ok (out,h,next) ∧
        PlanRoom.Supplied m live (prior ++ freshEvents es.length stride.val)
          (ok (out,next)) dst := by
  have len : memo.entries.len.val = es.length := input.memo.1.length_eq
  obtain ⟨s,status⟩ := supply_row fresh active paid width memo.entries.len (by rwa [len,← width])
  rw [len] at status
  obtain ⟨dst,bits,call⟩ := label_free_loop_spec (label := label)
    (prior := alloc.vec.Vec.new Bool) (i := 0#usize) input (by simp [alloc.vec.Vec.new])
    (by simp) (MemberReads.checked host s)
  refine ⟨dst,bits,?_⟩
  rcases status with ⟨first,here,pass⟩ | ⟨first,denied⟩
  · exact ⟨.Ok dst,s,by simp only [label_free,first,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,call],s,.inl ⟨rfl,here,pass⟩⟩
  · exact ⟨.Err .Refused,s,by simp only [label_free,first,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err],s,.inr ⟨rfl,denied⟩⟩

end Lemma.Ir.Execution.Conditions
