module
public import Proofs.Query.WideSetup

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions query.machine PlanRoom

variable {c : Ctx} {es : List Entry} {memo : outcome.Memo} {W : query.world.World}
  {h : heap.Heap} {ms : Requireds} {ps : List Place} {root : outcome.Place} {π : Place}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {stride word slot flag : Usize} {bound : Nat}

abbrev checkedRefine (host : storage.Storage M) (W : query.world.World) (h : heap.Heap)
    (memo : outcome.Memo) (target : Usize) (out : Closed) (ms : Requireds) (state : M) :=
  query.machine.refine (RequiredBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
    (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
    W h memo target (out,some ms) state

abbrev checkedFilter (host : storage.Storage M) (ctx : context.Ctx) (h : heap.Heap)
    (memo : outcome.Memo) (target : Usize) (out : Closed) (state : M)
    (ids : Indices) (bits : alloc.vec.Vec Bool) :=
  query.conditions.filter (cells.FrameBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
    (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
    (table.IndexBuffer.Blanket host) ctx h ⟨memo,target,ids.deref⟩ bits.deref out.givens state

set_option maxHeartbeats 850000 in
theorem WideRows.checked_setup (rows : WideRows c W.ctx.program.exprs.nodes.val W h ms ps)
    (input : QueryInputs W.ctx h c memo es root π) (target : Usize) (out : Closed)
    (cost : Budget host m live word slot bound) (space : es.length ≤ bound)
    (slots : SlotsAt KeySet host m live stride) (flags : FreshHost Bool host m live flag)
    (sets : (ms.sets.val.length + 1) * stride.val < 2 ^ (m.bits - 1))
    (marks : es.length * flag.val < 2 ^ (m.bits - 1))
    (here : live state prior) (paid : Passed m prior) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        WideSetup W ms rows.region es h out next (checkedRefine host W h memo target out ms state)
          (checkedFilter host W.ctx h memo target out next)) ∨
      (checkedRefine host W h memo target out ms state = ok (.Err .Refused,h,next) ∧
        GrowthStop m (prior ++ writes) .Refused) := by
  unfold checkedRefine query.machine.refine
  dsimp only [uncurry]
  rcases rows.start out with ⟨empty,none⟩ | ⟨someGivens,b,test,plain⟩
  · refine ⟨[],by simp [Addressable],state,.inl ⟨by simpa using here,by simpa using paid,.inl ⟨by simp [shouldFilter,empty],.inl none,?_⟩⟩⟩
    simp only [empty,bind_ok,↓reduceIte]
  simp only [someGivens,test,bind_ok,↓reduceIte,Bool.false_eq_true]
  cases b
  · exact ⟨[],by simp [Addressable],state,.inl ⟨by simpa using here,by simpa using paid,.inl ⟨by simp [shouldFilter,test],.inr (plain rfl),rfl⟩⟩⟩
  have slice : ms.finished.deref = ms.finished.slice := Slice.ext _ _ (deref_val _)
  have room := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right word.val space) cost.bytes
  obtain ⟨⟨r,s⟩,run,writes,fit,result⟩ := spec_imp_exists
    (rows.checked_widening input slots cost.merge.slots flags cost.width sets room marks here paid)
  simp only [↓reduceIte,slice]
  erw [run]
  dsimp only at result
  rcases result with ⟨active,pass,_,a,bits,rfl,built⟩ | ⟨rfl,denied⟩
  case inr =>
    refine ⟨_,fit,s,.inr ⟨?_,denied⟩⟩
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨⟨answer,g,t⟩,pick,eq,more,bytes,selected⟩ := spec_imp_exists
    (guard_storage_rows input built.mapped built.current cost space room active pass)
  dsimp only at eq selected
  subst g
  erw [pick]
  refine ⟨_,fit.append bytes,t,?_⟩
  rw [← List.append_assoc]
  rcases selected with ⟨alive,grants,ids,rfl,good⟩ | ⟨rfl,denied⟩
  · refine .inl ⟨alive,grants,.inr ⟨⟨someGivens,test⟩,a,bits,ids,built,good,?_⟩⟩
    simp only [uncurry,bind_ok,afterFilter,checkedFilter]
    congr 1
    funext ⟨r,g,t⟩
    cases r <;> simp only [uncurry,bind_ok,WorldId.from_err]
  · refine .inr ⟨?_,denied⟩
    simp only [uncurry,bind_ok,WorldId.from_err]

end Lemma.Ir.Execution.Conditions
