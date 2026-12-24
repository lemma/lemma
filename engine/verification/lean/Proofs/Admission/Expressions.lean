module
public import Proofs.Admission.Index
public import Proofs.Admission.Validation
public import Proofs.ExecutionRoots
public import Proofs.Plan.SlotStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.Admission
open Encode HeapSpec

variable {M : Type} {host : eval.storage.Storage M}

/-- The size and slot reservations may use spare capacity. On return the
rebuilt slots cover the original table, with no duplicate nodes. -/
theorem expressions_indexed (law : KeepsCells host)
    {start finish : M} {before after : ir.program.Exprs} {sizes : alloc.vec.Vec U64}
    (room : 4 * before.nodes.val.length ≤ Usize.max)
    (numbers : ∀ (s t : M) n, n ∈ before.nodes.val →
      plan.admission.unique_representation host s n = ok (.Ok true,t) → NodeValid n)
    (checked : plan.admission.expressions host start before = ok (.Ok (.Ok sizes), finish, after)) :
    Indexed before.nodes.val after.slots.val sizes.val before.nodes.val.length := by
  unfold plan.admission.expressions at checked
  obtain ⟨count,slotsCall,reserve⟩ := (bind_eq_ok ..).mp checked
  have bound := Execution.root_slots_spec 16#usize (alloc.vec.Vec.len before.nodes)
    (by decide) (by simpa using room)
  rw [slotsCall,spec_ok] at bound
  have space : before.nodes.val.length < count.val := by
    have facts := Machine.root_slots_bounds (16#usize : Usize).val before.nodes.val.length (by decide)
    simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length] at bound
    have positive : 0 < (16#usize : Usize).val := by decide
    omega
  obtain ⟨⟨first,_,init⟩,a,remaining⟩ := (bind_eq_ok ..).mp reserve
  cases first with
  | Err =>
    simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_ok,ok.injEq] at remaining
  | Ok u =>
    cases u
    obtain rfl := reserve_keeps law a
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at remaining
    obtain ⟨⟨second,_,sl⟩,b,clear⟩ := (bind_eq_ok ..).mp remaining
    cases second with
    | Err =>
      simp [uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,bind_ok,ok.injEq] at clear
    | Ok u =>
      cases u
      obtain rfl := reserve_keeps law b
      simp only [uncurry,bind_ok] at clear
      obtain ⟨zeroed,clearCall,loopCall⟩ := (bind_eq_ok ..).mp clear
      have empty := PlanRoom.clear_slots count
      rw [clearCall,spec_ok] at empty
      obtain ⟨⟨_,_,_⟩,scan,done⟩ := (bind_eq_ok ..).mp loopCall
      simp only [uncurry] at done
      cases ok_injective done
      apply indexed_loop numbers _ (by simp) scan
      have zero : ∀ (k : Nat) x, zeroed.val[k]? = some x → x = 0#usize := by
        intro k x h
        rw [empty.2,List.getElem?_replicate] at h
        split at h <;> simp_all
      refine ⟨by simpa [empty.2] using space, rfl, ⟨?_,?_,by simp⟩,
        by simp, by simp, by simp, by simp⟩
      · intro k x hx
        rw [zero k x hx]
      · intro k j x hx _ nz
        exact (nz (by rw [zero k x hx]; rfl)).elim

end Lemma.Link.Admission
