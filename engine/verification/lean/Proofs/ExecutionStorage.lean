module
public import Generated.Funs
public import Proofs.ExecutionWord
public import Proofs.Heap.Bind

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Lemma.Ir.Execution
open Lemma.eval.storage

def stopAt (n : Nat) (stride : Usize) : Stop → ResourceFailure
  | .Index => .index n
  | .Layout => .layout (n * stride.val)
  | .Refused => .refused (n * stride.val)

def reservation (m : Machine) (prior : List Event) (n : Nat) (stride : Usize)
    (grow : Bool) (out : core.result.Result Unit Stop) : Prop :=
  if grow then
    ∃ count : Usize, count.val = n ∧
      match out with
      | .Ok () => ∃ bytes, checkedAllocation m prior count stride = .returned bytes
      | .Err reason => checkedAllocation m prior count stride = .stopped (stopAt n stride reason)
  else out = .Ok ()

def requested (n : Nat) (stride : Usize) (grow : Bool) :=
  if grow then [Event.allocate (n * stride.val)] else []

theorem reservation_spec {m : Machine} {prior : List Event} {n : Nat} {stride : Usize}
    {grow : Bool} {out : core.result.Result Unit Stop}
    (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (response : reservation m prior n stride grow out) :
    match out with
    | .Ok _ => Passed m (prior ++ requested n stride grow)
    | .Err reason => ∀ rest, ResourceFailureAt m
        (prior ++ requested n stride grow ++ rest) (stopAt n stride reason) := by
  cases grow with
  | false =>
    change out = .Ok () at response
    subst out
    simpa [requested] using passed
  | true =>
    simp only [reservation,ite_true] at response
    obtain ⟨count,rfl,matchResult⟩ := response
    have result := passed.checked_allocation width count stride
    dsimp only at result
    cases out with
    | Ok =>
      obtain ⟨bytes,call⟩ := matchResult
      rw [call] at result
      exact result.2
    | Err reason =>
      change checkedAllocation m prior count stride = _ at matchResult
      rw [matchResult] at result
      intro rest
      simpa only [requested,ite_true,List.append_assoc,List.singleton_append] using result rest

/-- The append fits in the observed capacity or is preceded by a successful
host reservation of the required size, with the old contents intact. -/
def Backed {T M : Type} (host : Storage M) (state next : M)
    (cells : alloc.vec.Vec T) (n : Nat) (capacity : Usize) : Prop :=
  (n ≤ capacity.val ∧ next = state) ∨ ∃ count : Usize,
    count.val = n ∧ host.grow state cells count = ok (true,next,cells)

theorem reserve_spec {T M : Type} (host : Storage M) (state : M)
    (cells : alloc.vec.Vec T) (count capacity stride : Usize)
    {m : Machine} {prior : List Event} (width : m.bits = Usize.numBits)
    (layout : host.layout false state cells = ok ((capacity,stride),cells))
    (grant : capacity < count → count.val * stride.val < 2 ^ (m.bits - 1) →
      ∃ next, host.grow state cells count = ok (m.grants prior (count.val * stride.val),next,cells)) :
    Lemma.eval.storage.reserve host state cells count ⦃ r =>
      r.2.2 = cells ∧ (r.1 = .Ok () → Backed host state r.2.1 cells count.val capacity) ∧
        reservation m prior count.val stride (decide (capacity < count)) r.1 ⦄ := by
  unfold Lemma.eval.storage.reserve Lemma.eval.storage.reserve_for
  simp only [layout,bind_ok,uncurry]
  split
  next small =>
    simp only [spec_ok,true_and]
    exact ⟨fun _ => .inl ⟨small,rfl⟩,by simp [reservation,not_lt.mpr small]⟩
  next large =>
    have need := lt_of_not_ge large
    simp only [reservation,decide_eq_true need,ite_true,lift,bind_ok]
    cases prod : count.checked_mul stride with
    | none =>
      simp only [spec_ok,true_and]
      refine ⟨by simp,?_⟩
      exact ⟨count,rfl,by simp [checkedAllocation,prod,stopAt]⟩
    | some bytes =>
      have mul := Usize.checked_mul_bv_spec count stride
      rw [prod] at mul
      have value : bytes.val = count.val * stride.val := mul.2.1
      obtain ⟨half,hhalf,hhv⟩ := UScalar.div_spec core.num.Usize.MAX (y := 2#usize) (by simp)
      have limit : half.val + 1 = 2 ^ (m.bits - 1) := by
        have lim : Usize.max = 2 ^ m.bits - 1 := by simp [width,Usize.max,Usize.numBits]
        have step : 2 ^ m.bits = 2 ^ (m.bits - 1) * 2 := by
          conv => lhs; rw [← Nat.sub_add_cancel m.positive, pow_succ]
        have halfval : half.val = Usize.max / 2 := by rw [hhv]; simp [core.num.Usize.MAX]
        have pos := Nat.two_pow_pos (m.bits - 1)
        omega
      simp only [hhalf,bind_ok]
      split
      next over =>
        have big : ¬bytes.val < 2 ^ (m.bits - 1) := by scalar_tac
        simp only [spec_ok,true_and]
        refine ⟨by simp,?_⟩
        exact ⟨count,rfl,by simp [checkedAllocation,prod,big,stopAt,value.symm]⟩
      next fits =>
        have small : bytes.val < 2 ^ (m.bits - 1) := by scalar_tac
        obtain ⟨next,call⟩ := grant need (value ▸ small)
        rw [← value] at call
        simp only [call,bind_ok,uncurry]
        cases decision : m.grants prior bytes.val with
        | true =>
          simp only [ite_true,spec_ok,true_and]
          rw [decision] at call
          refine ⟨fun _ => .inr ⟨count,rfl,call⟩,?_⟩
          exact ⟨count,rfl,bytes,by simp [checkedAllocation,prod,small,decision]⟩
        | false =>
          simp only [Bool.false_eq_true,ite_false,spec_ok,true_and]
          refine ⟨by simp,?_⟩
          exact ⟨count,rfl,by simp [checkedAllocation,prod,small,decision,stopAt,value.symm]⟩

theorem reserve_index_spec {T M : Type} (host : Storage M) (state : M)
    (cells : alloc.vec.Vec T) (index : Usize) (capacity stride : Usize)
    {m : Machine} {prior : List Event}
    (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (layout : host.layout false state cells = ok ((capacity,stride),cells))
    (grant : ∀ count : Usize, count.val = index.val+1 → capacity.val < index.val+1 →
      (index.val+1) * stride.val < 2 ^ (m.bits - 1) →
      ∃ next, host.grow state cells count = ok
        (m.grants (prior ++ [.index (index.val+1)]) ((index.val+1)*stride.val),next,cells)) :
    let n := index.val + 1
    let history := prior ++ .index n :: requested n stride (decide (capacity.val < n))
    Lemma.eval.storage.reserve_index host state cells index ⦃ r =>
      r.2.2 = cells ∧ match r.1 with
      | .Ok _ => n ≤ Usize.max ∧ Passed m history ∧ Backed host state r.2.1 cells n capacity
      | .Err reason => ∀ rest, ResourceFailureAt m (history ++ rest) (stopAt n stride reason) ⦄ := by
  dsimp only
  have add := passed.checked_add width index 1#usize
  unfold Lemma.eval.storage.reserve_index Lemma.eval.storage.reserve_index_for
  simp only [← Lemma.eval.storage.reserve.eq_def]
  cases eq : index.checked_add 1#usize with
  | none =>
    rw [eq] at add
    simp only [lift,bind_ok,spec_ok,true_and]
    intro rest
    simpa [stopAt] using add (requested (index.val+1) stride (decide (capacity.val < index.val+1)) ++ rest)
  | some count =>
    rw [eq] at add
    change count.val = index.val + 1 ∧ Passed m _ at add
    have cap : index.val < Usize.max := by
      have hu : count.val ≤ Usize.max := by scalar_tac
      omega
    have reserve := reserve_spec host state cells count capacity stride
      (prior := prior ++ [.index (index.val+1)]) width layout (by
        intro need
        rw [add.1]
        apply grant count add.1
        rw [← add.1]
        exact need)
    obtain ⟨⟨out,state',v⟩,call,same,room,response⟩ := Lemma.Proofs.spec_imp_exists reserve
    change v = cells at same
    subst v
    have grow_eq : decide (capacity < count) = decide (capacity.val < index.val+1) := by
      rw [← add.1]
      rfl
    rw [grow_eq,add.1] at response
    have got := reservation_spec add.2 width response
    simp only [lift,bind_ok,call,spec_ok,true_and]
    cases out with
    | Err reason => simpa using got
    | Ok => exact ⟨cap,by simpa using got,by rw [← add.1]; exact room rfl⟩

theorem append_spec {T M : Type} (host : Storage M) (state : M)
    (cells : alloc.vec.Vec T) (value : T) (capacity stride : Usize)
    {m : Machine} {prior : List Event}
    (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (layout : host.layout false state cells = ok ((capacity,stride),cells))
    (grant : ∀ count : Usize, count.val = cells.val.length+1 → capacity.val < cells.val.length+1 →
      (cells.val.length+1) * stride.val < 2 ^ (m.bits - 1) →
      ∃ next, host.grow state cells count = ok
        (m.grants (prior ++ [.index (cells.val.length+1)]) ((cells.val.length+1)*stride.val),next,cells)) :
    let grow := decide (capacity.val < cells.val.length + 1)
    let n := cells.val.length + 1
    let history := prior ++ .index n :: requested n stride grow
    Lemma.eval.storage.append host state cells value ⦃ r =>
      match r.1 with
      | .Ok k => k.val = cells.val.length ∧ r.2.2.val = cells.val ++ [value] ∧ Passed m history ∧
          Backed host state r.2.1 cells n capacity
      | .Err reason => r.2.2 = cells ∧ ∀ rest, ResourceFailureAt m (history ++ rest)
          (stopAt n stride reason) ⦄ := by
  dsimp only
  have res := reserve_index_spec host state cells cells.len capacity stride passed width layout grant
  obtain ⟨⟨out,next,v⟩,call,same,got⟩ := Lemma.Proofs.spec_imp_exists res
  change v = cells at same
  subst v
  unfold Lemma.eval.storage.append Lemma.eval.storage.append_for
  simp only [← Lemma.eval.storage.reserve_index.eq_def]
  simp only [call,bind_ok,uncurry]
  cases out with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,spec_ok]
    simpa using got
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    step with alloc.vec.Vec.push_spec cells value got.1 as ⟨v,hv⟩
    exact ⟨rfl,hv,by simpa using got.2⟩

end Lemma.Ir.Execution
