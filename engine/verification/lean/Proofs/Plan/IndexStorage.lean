module
public import Proofs.Plan.SearchPush
public import Proofs.Table.Slots

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec Lemma.Bytes eval.table

structure IndexHost {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word entry : Usize) (g : Growth) : Prop where
  width : m.bits = Usize.numBits
  slots : FreshHost Usize host m live word
  entries : ∀ {s prior} (e : KeyTable), live s prior →
    g.At host m live entry s prior e.entries

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word entry : Usize} {g : Growth}

noncomputable def keyInsertEvents (g : Growth) (entry word : Usize) (e : KeyTable)
    (key : Usize × Usize × Usize) : List Event :=
  indexedEvents g entry.val word.val e.entries.val.length e.slots.val.length
    (grownSlots e.slots.val.length) (okOpt (e.position key)).join.isSome

/-- A duplicate name retains the first index. A new name may grow the dense
entry vector and the sparse index, in that order, before either is changed. -/
theorem insert_at {e : KeyTable}
    (width : m.bits = Usize.numBits) (slots : FreshHost Usize host m live word)
    (here : live state prior) (passed : Passed m prior)
    {out : KeyTable} {key : Usize × Usize × Usize} {value : Usize} {added : Bool}
    (entries : (okOpt (e.position key)).join.isSome = false →
      g.At host m live entry state prior e.entries)
    (ordinary : e.insert key value = ok (added,out)) :
    let history := prior ++ keyInsertEvents g entry word e key
    ∃ next, (KeyTable.try_insert host e key value state = ok (.Ok added,out,next) ∧
      live next history ∧ Passed m history) ∨
      ∃ reason, KeyTable.try_insert host e key value state = ok (.Err reason,e,next) ∧
        GrowthStop m history reason := by
  unfold KeyTable.insert at ordinary
  obtain ⟨hit,find,run⟩ := (bind_eq_ok ..).mp ordinary
  dsimp only
  unfold KeyTable.try_insert keyInsertEvents
  rw [find,bind_ok,show okOpt (ok hit) = some hit from rfl]
  cases hit with
  | some k =>
    simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false] at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
    exact ⟨state,.inl ⟨rfl,by simpa [indexedEvents] using here,
      by simpa [indexedEvents] using passed⟩⟩
  | none =>
    simp only [core.option.Option.is_none,Option.isNone_none,ite_true] at run
    simp only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false]
    specialize entries (by rw [find]; rfl)
    obtain ⟨n,inc,run⟩ := (bind_eq_ok ..).mp run
    obtain ⟨half,div,run⟩ := (bind_eq_ok ..).mp run
    obtain ⟨idx,resize,done⟩ := (bind_eq_ok ..).mp run
    obtain ⟨inserted,write,result⟩ := (bind_eq_ok ..).mp done
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective result)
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
      (Growth.reserve_next entries here passed width small)
    change v = e.entries at same
    subst v
    simp only [reserve,uncurry,bind_ok,indexedEvents,show (some (none : Option Usize)).join.isSome = false from rfl,
      Bool.false_eq_true,ite_false,← List.append_assoc]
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
        unfold KeyTable.grow at resize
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

theorem try_insert_same (physical : IndexHost host m live word entry g)
    (here : live state prior) (passed : Passed m prior)
    {e out : KeyTable} {key : Usize × Usize × Usize} {value : Usize} {added : Bool}
    (ordinary : e.insert key value = ok (added,out)) :
    let history := prior ++ keyInsertEvents g entry word e key
    ∃ next, (KeyTable.try_insert host e key value state = ok (.Ok added,out,next) ∧
      live next history ∧ Passed m history) ∨
      ∃ reason, KeyTable.try_insert host e key value state = ok (.Err reason,e,next) ∧
        GrowthStop m history reason :=
  insert_at physical.width physical.slots here passed (fun _ => physical.entries e here) ordinary

end Lemma.Link.PlanRoom
