module
public import Specification.Ir.Preparation
public import Proofs.ExecutionGrowth

/-! Growth of a fresh vector, with the caller's allocation history. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Ir.Execution
open Lemma.eval.storage

variable {T M : Type} {host : Storage M} {m : Machine} {state : M}
  {prior : List Event} {live : M → List Event → Prop} {stride : Usize}

/-- For a type with nonzero size the new vector has zero capacity.
The physical allocator implements the machine's decision at the current history.
Only a granted request needs a successor state. -/
structure FreshHost (T : Type) (host : Storage M) (m : Machine)
    (live : M → List Event → Prop) (stride : Usize) : Prop where
  layout : ∀ {s events}, live s events →
    host.layout false s (alloc.vec.Vec.new T) = ok ((0#usize,stride),alloc.vec.Vec.new T)
  grow : ∀ {s events}, live s events → ∀ n : Usize, 0 < n.val →
    n.val * stride.val < 2 ^ (m.bits - 1) →
    ∃ next, host.grow s (alloc.vec.Vec.new T) n =
      ok (m.grants events (n.val * stride.val),next,alloc.vec.Vec.new T) ∧
      (m.grants events (n.val * stride.val) = true →
        live next (events ++ [.allocate (n.val * stride.val)]))

/-- A reservation on a live vector only extends the host history when the
requested length exceeds its actual capacity. -/
theorem reserve_live (cells : alloc.vec.Vec T) (count capacity : Usize)
    (layout : host.layout false state cells = ok ((capacity,stride),cells))
    (grow : capacity < count → ∃ next, host.grow state cells count =
      ok (m.grants prior (count.val * stride.val),next,cells) ∧
      (m.grants prior (count.val * stride.val) = true →
        live next (prior ++ [.allocate (count.val * stride.val)])))
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (fits : count.val * stride.val < 2 ^ (m.bits - 1)) :
    let history := prior ++ requested count.val stride (decide (capacity < count))
    Lemma.eval.storage.reserve host state cells count ⦃ r =>
      r.2.2 = cells ∧
      match r.1 with
      | .Ok _ => live r.2.1 history ∧ Passed m history ∧
          Backed host state r.2.1 cells count.val capacity
      | .Err reason => reason = .Refused ∧ ∀ rest, ResourceFailureAt m
          (history ++ rest) (.refused (count.val * stride.val)) ⦄ := by
  dsimp only
  by_cases positive : capacity < count
  case neg =>
    have small := le_of_not_gt positive
    unfold Lemma.eval.storage.reserve Lemma.eval.storage.reserve_for
    simp only [layout,bind_ok,uncurry,small,ite_true,spec_ok]
    simp [requested, positive, here, passed, Backed, show count.val ≤ capacity.val by scalar_tac]
  obtain ⟨later,call,advance⟩ := grow positive
  refine spec_mono (reserve_spec host state cells count capacity stride
    (prior := prior) width layout (fun _ _ => ⟨later,call⟩)) ?_
  rintro ⟨out,next,v⟩ ⟨same,back,res⟩
  refine ⟨same,?_⟩
  have result := reservation_spec passed width res
  cases out with
  | Ok =>
    have backed := back rfl
    refine ⟨?_,result,backed⟩
    rcases backed with ⟨size,_⟩ | ⟨n,eq,grown⟩
    · scalar_tac
    have sameCount : n = count := by scalar_tac
    subst n
    rw [grown,ok.injEq,Prod.mk.injEq,Prod.mk.injEq] at call
    have equal : next = later := call.2.1
    simpa [requested,positive,equal] using advance call.1.symm
  | Err reason =>
    have failed := result []
    simp only [List.append_nil] at failed
    have denied : ResourceFailureAt m (prior ++ requested count.val stride (decide (capacity < count)))
        (.refused (count.val * stride.val)) := by
      have before : Passed m ([] ++ prior) := by simpa using passed
      rw [← stopped_iff, checkFrom_append, before.resume, List.nil_append] at failed ⊢
      cases grant : m.grants prior (count.val * stride.val) <;>
        simp [requested, positive, checkFrom, Event.check, fits, grant] at failed ⊢
    have eq := failed.unique denied
    cases reason <;> first | exact ⟨rfl,result⟩ | cases eq

theorem fresh_reserve (physical : FreshHost T host m live stride) (count : Usize)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (fits : count.val * stride.val < 2 ^ (m.bits - 1)) :
    let history := prior ++ freshEvents count.val stride.val
    Lemma.eval.storage.reserve host state (alloc.vec.Vec.new T) count ⦃ r =>
      r.2.2 = alloc.vec.Vec.new T ∧
      match r.1 with
      | .Ok _ => live r.2.1 history ∧ Passed m history ∧
          Backed host state r.2.1 (alloc.vec.Vec.new T) count.val 0#usize
      | .Err reason => reason = .Refused ∧ ∀ rest, ResourceFailureAt m
          (history ++ rest) (.refused (count.val * stride.val)) ⦄ := by
  have events : requested count.val stride (decide (0#usize < count)) =
      freshEvents count.val stride.val := by
    by_cases zero : count.val = 0
    · simp [requested,freshEvents,zero,show ¬ 0#usize < count by scalar_tac]
    simp [requested,freshEvents,zero,show 0#usize < count by scalar_tac]
  dsimp only
  rw [← events]
  exact reserve_live (alloc.vec.Vec.new T) count 0#usize (physical.layout here)
    (fun positive => physical.grow here count (by scalar_tac) fits) here passed width fits

/-- A replacement index starts empty. If its layout cannot be represented,
reservation stops before calling the host. A refusal and a layout failure
both preserve the previous allocation history up to the failing event. -/
theorem fresh_reserve_checked (physical : FreshHost T host m live stride) (count : Usize)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits) :
    let history := prior ++ freshEvents count.val stride.val
    Lemma.eval.storage.reserve host state (alloc.vec.Vec.new T) count ⦃ r =>
      r.2.2 = alloc.vec.Vec.new T ∧
      match r.1 with
      | .Ok _ => live r.2.1 history ∧ Passed m history ∧
          Backed host state r.2.1 (alloc.vec.Vec.new T) count.val 0#usize
      | .Err reason => (reason = .Refused ∨ reason = .Layout) ∧ ∀ rest, ResourceFailureAt m
          (history ++ rest) (stopAt count.val stride reason) ⦄ := by
  dsimp only
  by_cases fits : count.val * stride.val < 2 ^ (m.bits - 1)
  · refine spec_mono (fresh_reserve physical count here passed width fits) ?_
    rintro ⟨out,next,v⟩ ⟨same,result⟩
    refine ⟨same,?_⟩
    cases out with
    | Ok => exact result
    | Err reason =>
      obtain ⟨rfl,failure⟩ := result
      exact ⟨.inl rfl,failure⟩
  have pos : count.val ≠ 0 := by
    intro zero
    exact fits (by simp [zero])
  have lt : 0#usize < count := by scalar_tac
  refine spec_mono (reserve_spec host state (alloc.vec.Vec.new T) count 0#usize stride
    (prior := prior) width (physical.layout here) (fun _ fit => (fits fit).elim)) ?_
  rintro ⟨out,next,v⟩ ⟨same,_,res⟩
  refine ⟨same,?_⟩
  have result := reservation_spec passed width res
  simp only [requested,decide_eq_true lt,ite_true] at result
  simp only [freshEvents,ite_eq_right pos]
  have fail : ResourceFailureAt m (prior ++ [.allocate (count.val * stride.val)])
      (.layout (count.val * stride.val)) :=
    ⟨prior,_,[],rfl,by simp [Event.check,fits],passed⟩
  cases out with
  | Ok =>
    have pass : Passed m (prior ++ [.allocate (count.val * stride.val)]) := result
    have fit := passed_iff.mp pass
    exact (no_failure fit.1 fit.2 _ fail).elim
  | Err reason =>
    have eq := ResourceFailureAt.unique (by simpa using result [] :
      ResourceFailureAt m (prior ++ [.allocate (count.val * stride.val)])
        (stopAt count.val stride reason)) fail
    refine ⟨?_,result⟩
    cases reason <;> first | exact .inl rfl | exact .inr rfl | cases eq

/-- For an append already proved to fit, the allocation trace needs only the
host calls. A spare slot keeps the same history. A denied growth preserves
the entire original vector and prevents the push. -/
theorem append_live (cells : alloc.vec.Vec T) (value : T) (capacity : Usize)
    (layout : host.layout false state cells = ok ((capacity,stride),cells))
    (grow : ∀ count : Usize, count.val = cells.val.length + 1 → capacity < count →
      ∃ next, host.grow state cells count =
        ok (m.grants prior (count.val * stride.val),next,cells) ∧
        (m.grants prior (count.val * stride.val) = true →
          live next (prior ++ [.allocate (count.val * stride.val)])))
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : cells.val.length < Usize.max)
    (fits : (cells.val.length + 1) * stride.val < 2 ^ (m.bits - 1)) :
    let n := cells.val.length + 1
    let history := prior ++ requested n stride (decide (capacity.val < n))
    Lemma.eval.storage.append host state cells value ⦃ r =>
      match r.1 with
      | .Ok k => k.val = cells.val.length ∧ cells.push value = ok r.2.2 ∧
          live r.2.1 history ∧ Passed m history ∧ Backed host state r.2.1 cells n capacity
      | .Err reason => reason = .Refused ∧ r.2.2 = cells ∧ ∀ rest, ResourceFailureAt m
          (history ++ rest) (.refused (n * stride.val)) ⦄ := by
  dsimp only
  have add := Usize.checked_add_bv_spec cells.len 1#usize
  cases eq : cells.len.checked_add 1#usize with
  | none =>
    rw [eq] at add
    change Usize.max < cells.val.length + 1 at add
    omega
  | some count =>
    rw [eq] at add
    have hc : count.val = cells.val.length + 1 := add.2.1
    obtain ⟨⟨out,next,v⟩,call,same,result⟩ := spec_imp_exists
      (reserve_live cells count capacity layout (grow count hc) here passed width (hc.symm ▸ fits))
    change v = cells at same
    subst v
    unfold Lemma.eval.storage.append Lemma.eval.storage.append_for Lemma.eval.storage.reserve_index_for
    simp only [← Lemma.eval.storage.reserve.eq_def]
    simp only [eq,lift,bind_ok,call,uncurry]
    have lt : (capacity < count) = (capacity.val < cells.val.length + 1) := by
      apply propext
      scalar_tac
    simp only [lt,hc] at result
    cases out with
    | Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,spec_ok]
      simpa using result
    | Ok =>
      obtain ⟨written,push,_⟩ := spec_imp_exists (alloc.vec.Vec.push_spec cells value small)
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,push,spec_ok]
      exact ⟨rfl,trivial,result⟩

end Lemma.Ir.Execution
