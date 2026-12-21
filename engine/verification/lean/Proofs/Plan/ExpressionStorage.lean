module
public import Specification.Ir.ExpressionStorage
public import Proofs.Plan.SlotStorage
public import Proofs.ExecutionWrites
public import Proofs.Encode.ExprSlots

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec Encode Lemma.Bytes ir.program

structure ExpressionHost {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word : Usize) : Prop where
  width : m.bits = Usize.numBits
  slots : FreshHost Usize host m live word

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word node : Usize} {g : Growth}

def GrowthStop (m : Machine) (history : List Event) (reason : eval.storage.Stop) : Prop :=
  match reason with
  | .Refused => ∃ bytes, ResourceFailureAt m history (.refused bytes)
  | .Layout => ∃ bytes, ResourceFailureAt m history (.layout bytes)
  | .Index => False

theorem growthStop_of {reason : eval.storage.Stop} {history : List Event}
    {n : Nat} {stride : Usize} (kind : reason = .Refused ∨ reason = .Layout)
    (failed : ResourceFailureAt m history (stopAt n stride reason)) :
    GrowthStop m history reason := by
  rcases kind with rfl | rfl <;> exact ⟨_,failed⟩

noncomputable def internEvents (g : Growth) (node word : Usize) (e : Exprs)
    (a : Node) : List Event :=
  indexedEvents g node.val word.val e.nodes.val.length e.slots.val.length
    (grownSlots e.slots.val.length) (okOpt (e.find a)).join.isSome

theorem try_intern_same (physical : ExpressionHost host m live word)
    (here : live state prior) (passed : Passed m prior)
    {e out : Exprs} {a : Node} {id : Usize} (ordinary : e.intern a = ok (id,out))
    (miss : e.find a = ok none → g.At host m live node state prior e.nodes) :
    let history := prior ++ internEvents g node word e a
    ∃ next, (Exprs.try_intern host e a state = ok (.Ok id,out,next) ∧
      live next history ∧ Passed m history) ∨
      ∃ reason, Exprs.try_intern host e a state = ok (.Err reason,e,next) ∧
        GrowthStop m history reason := by
  unfold Exprs.intern at ordinary
  obtain ⟨hit,find,run⟩ := (bind_eq_ok ..).mp ordinary
  dsimp only
  unfold Exprs.try_intern internEvents
  rw [find,bind_ok,show okOpt (ok hit) = some hit from rfl]
  cases hit with
  | some k =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
    exact ⟨state,.inl ⟨rfl,by simpa [indexedEvents] using here,
      by simpa [indexedEvents] using passed⟩⟩
  | none =>
    dsimp only at run ⊢
    obtain ⟨n,inc,run⟩ := (bind_eq_ok ..).mp run
    obtain ⟨half,div,run⟩ := (bind_eq_ok ..).mp run
    obtain ⟨idx,resize,done⟩ := (bind_eq_ok ..).mp run
    have hn : n.val = e.nodes.val.length + 1 := (usize_add_eq_ok.mp inc).2
    have small : e.nodes.val.length < Usize.max := by scalar_tac
    obtain ⟨q,hq,hval⟩ := UScalar.div_spec e.slots.len (y := 2#usize) (by simp)
    rw [div,ok.injEq] at hq
    subst q
    have hh : half.val = e.slots.val.length / 2 := hval
    have active : (n > half) = (e.nodes.val.length + 1 > e.slots.val.length / 2) := by
      change (n.val > half.val) = _
      rw [hn,hh]
    obtain ⟨⟨decision,s,v⟩,reserve,same,status⟩ := spec_imp_exists
      (Growth.reserve_next (miss find) here passed physical.width small)
    change v = e.nodes at same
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
        unfold Exprs.grow at resize
        dsimp only at resize
        rw [size,bind_ok,fill,bind_ok] at resize
        obtain ⟨⟨decision,t,v⟩,growCall,same,status⟩ := spec_imp_exists
          (fresh_reserve_checked physical.slots count alive pass physical.width)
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
          simp [clear,resize,done,uncurry]
      next kept =>
        have same := ok_injective resize
        subst idx
        simp only [← active,kept,ite_false,List.append_nil]
        exact ⟨s,.inl ⟨by simp [done,uncurry],alive,pass⟩⟩

theorem GrowthStop.extend {reason : eval.storage.Stop} {history : List Event}
    (fail : GrowthStop m history reason) (tail : List Event) :
    GrowthStop m (history ++ tail) reason := by
  cases reason <;> simp only [GrowthStop] at fail ⊢
  all_goals
    obtain ⟨bytes,before,e,after,eq,stop,pass⟩ := fail
    exact ⟨bytes,before,e,after ++ tail,by simp [eq],stop,pass⟩

end Lemma.Link.PlanRoom
