module
public import Proofs.Memo.Storage
public import Proofs.Memo.Slots
public import Proofs.Plan.ExpressionStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.MemoSpec

open HeapSpec PlanRoom Lemma.Bytes eval.outcome

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word entry : Usize}

theorem checked_new (width : m.bits = Usize.numBits)
    (entries : FreshHost Entry host m live entry) (slots : FreshHost Usize host m live word)
    (here : live state prior) (passed : Passed m prior)
    (count : Usize) {out : Memo} (ordinary : Memo.with_capacity count = ok out) :
    let history := prior ++ memoStart count.val entry.val word.val
    ∃ next, (Memo.try_with_capacity host count state = ok (.Ok out,next) ∧
      live next history ∧ Passed m history) ∨
      ∃ reason, Memo.try_with_capacity host count state = ok (.Err reason,next) ∧
        GrowthStop m history reason := by
  obtain ⟨⟨decision,s,v⟩,reserve,same,status⟩ := spec_imp_exists
    (fresh_reserve_checked entries count here passed width)
  change v = alloc.vec.Vec.new Entry at same
  subst v
  unfold Memo.try_with_capacity memoStart
  simp only [reserve,uncurry,bind_ok,← List.append_assoc]
  cases decision with
  | Err reason =>
    refine ⟨s,.inr ⟨reason,?_,growthStop_of status.1 (status.2 _)⟩⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok =>
    obtain ⟨alive,pass,backed⟩ := status
    obtain ⟨⟨decision,t,v⟩,growCall,same,status⟩ := spec_imp_exists
      (fresh_reserve_checked slots 16#usize alive pass width)
    change v = alloc.vec.Vec.new Usize at same
    subst v
    simp only [core.result.Result.Insts.CoreOpsTry.branch,growCall,uncurry,bind_ok]
    cases decision with
    | Err reason =>
      refine ⟨t,.inr ⟨reason,?_,growthStop_of status.1 (by simpa using status.2 [])⟩⟩
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok =>
      obtain ⟨words,clear,trace,empty⟩ := spec_imp_exists (clear_slots 16#usize)
      obtain ⟨zeros,fill,zeroEq,_⟩ := spec_imp_exists
        (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize 16#usize (by rfl))
      have eq : words = zeros := by apply alloc.vec.Vec.ext; rw [empty,zeroEq]
      subst words
      unfold Memo.with_capacity alloc.vec.Vec.with_capacity at ordinary
      rw [fill,bind_ok] at ordinary
      refine ⟨t,.inl ⟨?_,status.1,status.2.1⟩⟩
      simp [clear,← ok_injective ordinary]

theorem checked_push {capacity : Nat} {e out : Memo} {value : Entry}
    (width : m.bits = Usize.numBits) (slots : FreshHost Usize host m live word)
    (entries : AtCapacity capacity host m live entry state prior e.entries)
    (here : live state prior) (passed : Passed m prior)
    (absent : e.index_of value.place = ok none)
    (ordinary : e.push value = ok out) :
    let history := prior ++ memoWrite capacity entry.val word.val e.entries.val.length
      e.slots.val.length (grownSlots e.slots.val.length)
    ∃ next, (Memo.try_push host e value state = ok (.Ok (),out,next) ∧
      live next history ∧ Passed m history) ∨
      ∃ reason, Memo.try_push host e value state = ok (.Err reason,e,next) ∧
        GrowthStop m history reason := by
  unfold Memo.push at ordinary
  unfold Memo.try_push memoWrite
  simp only [absent,bind_ok,core.option.Option.is_some,Option.isSome_none,
    Bool.false_eq_true,not_false_eq_true,massert_True] at ordinary ⊢
  obtain ⟨n,inc,run⟩ := (bind_eq_ok ..).mp ordinary
  obtain ⟨half,div,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨idx,resize,write⟩ := (bind_eq_ok ..).mp run
  have hn : n.val = e.entries.val.length + 1 := (usize_add_eq_ok.mp inc).2
  have small : e.entries.val.length < Usize.max := by scalar_tac
  obtain ⟨q,hq,hval⟩ := UScalar.div_spec e.slots.len (y := 2#usize) (by simp)
  rw [div,ok.injEq] at hq
  subst q
  have hh : half.val = e.slots.val.length / 2 := hval
  have active : (n > half) = (e.entries.val.length + 1 > e.slots.val.length / 2) := by
    change (n.val > half.val) = _
    rw [hn,hh]
  obtain ⟨⟨decision,s,v⟩,reserve,same,status⟩ := spec_imp_exists
    (AtCapacity.reserve_next entries here passed width small)
  change v = e.entries at same
  subst v
  simp only [reserve,uncurry,bind_ok,← List.append_assoc]
  cases decision with
  | Err reason =>
    refine ⟨s,.inr ⟨reason,?_,growthStop_of status.1 (status.2 _)⟩⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok =>
    obtain ⟨alive,pass,backed⟩ := status
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,inc,div]
    split at resize
    next grow =>
      obtain ⟨count,size,countEq⟩ := spec_imp_exists (Lemma.Bytes.grown_count_spec e.slots.len)
      rw [alloc.vec.Vec.len_val,alloc.vec.Vec.length] at countEq
      obtain ⟨zeros,fill,zeroEq,_⟩ := spec_imp_exists
        (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize count (by rfl))
      unfold Memo.grow at resize
      dsimp only at resize
      rw [size,bind_ok,fill,bind_ok] at resize
      obtain ⟨⟨decision,t,v⟩,growCall,same,status⟩ := spec_imp_exists
        (fresh_reserve_checked slots count alive pass width)
      change v = alloc.vec.Vec.new Usize at same
      subst v
      simp only [grow,ite_true,← active,← countEq,size,growCall,uncurry,bind_ok]
      cases decision with
      | Err reason =>
        refine ⟨t,.inr ⟨reason,?_,growthStop_of status.1 (by simpa using status.2 [])⟩⟩
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok =>
        obtain ⟨slots,clear,trace,empty⟩ := spec_imp_exists (clear_slots count)
        have eq : slots = zeros := by apply alloc.vec.Vec.ext; rw [empty,zeroEq]
        subst slots
        refine ⟨t,.inl ⟨?_,status.1,status.2.1⟩⟩
        simp [clear,resize,write]
    next kept =>
      have same := ok_injective resize
      subst idx
      simp only [← active,kept,ite_false,List.append_nil]
      exact ⟨s,.inl ⟨by simp [write],alive,pass⟩⟩

end Lemma.Link.MemoSpec
