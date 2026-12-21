module
public import Proofs.ExecutionStorage

/-! Indexed writes to a request after checked reservation. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Bytes

/-- Unallocated slots and explicit padding both represent an absent key. -/
def firstAt (slots : alloc.vec.Vec Usize) (i : Nat) : Nat :=
  (slots.val[i]?.getD 0#usize).val

theorem firstAt_pad (slots next : alloc.vec.Vec Usize)
    (pad : next.val = slots.val ++ [0#usize]) : firstAt next = firstAt slots := by
  funext i
  unfold firstAt
  rw [pad]
  by_cases lt : i < slots.val.length
  · rw [List.getElem?_append_left lt]
  rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega : slots.val.length ≤ i)]
  cases i - slots.val.length <;> simp

/-- Padding keeps every existing lookup and stops at the requested key. -/
theorem supply_loop_spec (self : eval.request.Request) (key : Usize)
    (hkey : key.val < Usize.max) :
    eval.request.Request.supply_loop self key ⦃ r =>
      r.1 = self.values ∧ r.2.1 = self.entries ∧ key.val < r.2.2.val.length ∧
        r.2.2.val.length ≤ max self.first.val.length (key.val + 1) ∧ firstAt r.2.2 = firstAt self.first ⦄ := by
  unfold eval.request.Request.supply_loop
  apply loop.spec_decr_nat
    (measure := fun (s : eval.request.Request) => key.val + 1 - s.first.val.length)
    (inv := fun s => s.values = self.values ∧ s.entries = self.entries ∧
      s.first.val.length ≤ max self.first.val.length (key.val + 1) ∧ firstAt s.first = firstAt self.first)
  · rintro s ⟨hv, he, hl, same⟩
    unfold eval.request.Request.supply_loop.body
    by_cases hlt : alloc.vec.Vec.len s.first ≤ key
    · simp only [hlt, ↓reduceIte]
      have hlt' : s.first.val.length ≤ key.val := by simpa using hlt
      step with alloc.vec.Vec.push_spec s.first 0#usize (by scalar_tac) as ⟨v, hv'⟩
      refine ⟨hv, he, ?_, (firstAt_pad _ _ hv').trans same, ?_⟩ <;> simp only [hv', List.length_append, List.length_singleton]
        <;> omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : key.val < s.first.val.length := by simp at hlt; scalar_tac
      exact ⟨hv, he, this, hl, same⟩
  · exact ⟨rfl, rfl, le_max_left _ _, rfl⟩

theorem firstAt_set (slots : alloc.vec.Vec Usize) (key value : Usize)
    (lt : key.val < slots.val.length) (i : Nat) :
    firstAt (slots.set key value) i = if i = key.val then value.val else firstAt slots i := by
  unfold firstAt
  rw [alloc.vec.Vec.set_val_eq]
  by_cases eq : i = key.val
  · subst i; simp [List.getElem?_set_self lt]
  · rw [List.getElem?_set_ne (Ne.symm eq), ite_eq_right eq]

def Supplied (self : eval.request.Request) (key value : Usize) (out : eval.request.Request) :=
  out.values = self.values ∧ out.entries.val = self.entries.val ++ [(key,value)] ∧
  out.first.val.length ≤ max self.first.val.length (key.val + 1) ∧
  ∀ i, firstAt out.first i =
    if i = key.val ∧ firstAt self.first i = 0 then self.entries.val.length + 1
    else firstAt self.first i

theorem supply_spec (self : eval.request.Request) (key value : Usize)
    (entry : self.entries.val.length < Usize.max) (index : key.val < Usize.max) :
    eval.request.Request.supply self key value ⦃ Supplied self key value ⦄ := by
  unfold eval.request.Request.supply
  step with supply_loop_spec self key index as ⟨values,entries,slots,hv,he,lt,bound,same⟩
  subst values entries
  step with alloc.vec.Vec.index_usize_spec slots key lt as ⟨x,hx⟩
  have lookup : firstAt self.first key.val = x.val := by
    rw [← same,firstAt,List.getElem?_eq_getElem lt,hx]
    rfl
  split
  next zero =>
    step with UScalar.add_spec (x := self.entries.len) (y := 1#usize) (by scalar_tac) as ⟨n,hn⟩
    step with alloc.vec.Vec.index_mut_usize_spec slots key lt as ⟨pair,hold,hback⟩
    obtain ⟨old,back⟩ := pair
    simp only [uncurry,bind_ok] at *
    step with alloc.vec.Vec.push_spec self.entries (key,value) entry as ⟨result,hr⟩
    refine ⟨rfl,hr,?_,?_⟩
    · simpa [hback,alloc.vec.Vec.set_val_eq] using bound
    · intro i
      rw [hback,firstAt_set _ _ _ lt,same]
      by_cases eq : i = key.val
      · subst i; simp [lookup,zero,hn]
      · simp [eq]
  next nonzero =>
    step with alloc.vec.Vec.push_spec self.entries (key,value) entry as ⟨result,hr⟩
    refine ⟨rfl,hr,bound,?_⟩
    intro i
    rw [same]
    by_cases eq : i = key.val
    · have ne : x.val ≠ 0 := by scalar_tac
      subst i; simp [lookup,ne]
    · simp [eq]

end Lemma.Bytes

namespace Lemma.Ir.Execution
open Lemma.eval Lemma.eval.storage Lemma.Bytes

/-- Capacity belongs to the individual vector. The grant belongs to the
allocation history up to this call, including the preceding index check. -/
structure Buffer where
  capacity : Usize
  stride : Usize

def Buffer.events (b : Buffer) (i : Usize) : List Event :=
  .index (i.val+1) :: requested (i.val+1) b.stride (decide (b.capacity.val < i.val+1))

structure Buffer.At {T M : Type} (b : Buffer) (host : Storage M) (state : M)
    (cells : alloc.vec.Vec T) (index : Usize) (m : Machine) (prior : List Event) : Prop where
  layout : host.layout false state cells = ok ((b.capacity,b.stride),cells)
  grant : ∀ count : Usize, count.val = index.val+1 → b.capacity.val < index.val+1 →
    (index.val+1) * b.stride.val < 2 ^ (m.bits - 1) →
    ∃ next, host.grow state cells count = ok
      (m.grants (prior ++ [.index (index.val+1)]) ((index.val+1)*b.stride.val),next,cells)

/-- Either both vectors have space before supply, or the request is intact and
the first failing operation belongs to the entry vector or the key index. -/
theorem try_supply_spec {M : Type} (host : Storage M) (state : M)
    (self : request.Request) (key value : Usize) (entries slots : Buffer)
    {m : Machine} {prior : List Event}
    (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (entry : entries.At host state self.entries self.entries.len m prior)
    (slot : ∀ middle, Backed host state middle self.entries (self.entries.val.length+1) entries.capacity →
      slots.At host middle self.first key m (prior ++ entries.events self.entries.len)) :
    let n := self.entries.val.length + 1
    let history := prior ++ entries.events self.entries.len ++ slots.events key
    request.Request.try_supply host self state key value ⦃ r =>
      match r.1 with
      | .Ok _ => Lemma.Bytes.Supplied self key value r.2.1 ∧ Passed m history ∧
        ∃ middle, Backed host state middle self.entries n entries.capacity ∧
          Backed host middle r.2.2 self.first (key.val+1) slots.capacity
      | .Err reason => r.2.1 = self ∧ ∀ rest,
        ResourceFailureAt m (history ++ rest) (stopAt n entries.stride reason) ∨
        ResourceFailureAt m (history ++ rest) (stopAt (key.val+1) slots.stride reason) ⦄ := by
  dsimp only
  unfold request.Request.try_supply
  have first := reserve_index_spec host state self.entries self.entries.len
    entries.capacity entries.stride passed width entry.layout entry.grant
  obtain ⟨⟨out,middle,v⟩,call,same,response⟩ := Lemma.Proofs.spec_imp_exists first
  change v = self.entries at same
  subst v
  simp only [call,bind_ok,uncurry]
  cases out with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    intro rest
    left
    simpa [Buffer.events] using response (slots.events key ++ rest)
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    have index := slot middle response.2.2
    have second := reserve_index_spec host middle self.first key slots.capacity slots.stride
      response.2.1 width index.layout index.grant
    obtain ⟨⟨out,next,w⟩,write,same,done⟩ := Lemma.Proofs.spec_imp_exists second
    change w = self.first at same
    subst w
    simp only [write,bind_ok,uncurry]
    cases out with
    | Err reason =>
      simp [
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      intro rest
      right
      simpa [Buffer.events] using done rest
    | Ok =>
      simp only [bind_ok]
      step with supply_spec self key value response.1 done.1 as ⟨result,updated⟩
      exact ⟨updated,done.2.1,middle,response.2.2,done.2.2⟩

theorem try_supply_completes {M : Type} (host : Storage M) (state : M)
    (self : request.Request) (key value : Usize) (entries slots : Buffer)
    {m : Machine} {prior : List Event}
    (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (entry : entries.At host state self.entries self.entries.len m prior)
    (slot : ∀ middle, Backed host state middle self.entries (self.entries.val.length+1) entries.capacity →
      slots.At host middle self.first key m (prior ++ entries.events self.entries.len))
    (input : InputFits m (prior ++ entries.events self.entries.len ++ slots.events key))
    (enough : Sufficient m (prior ++ entries.events self.entries.len ++ slots.events key)) :
    ∃ result next, request.Request.try_supply host self state key value = ok (.Ok (),result,next) ∧
      Lemma.Bytes.Supplied self key value result := by
  obtain ⟨⟨out,result,next⟩,call,post⟩ := Lemma.Proofs.spec_imp_exists
    (try_supply_spec host state self key value entries slots passed width entry slot)
  cases out with
  | Ok => exact ⟨result,next,call,post.1⟩
  | Err reason =>
    have fail := post.2 []
    simp only [List.append_nil] at fail
    exact (fail.elim (no_failure input enough _) (no_failure input enough _)).elim

end Lemma.Ir.Execution
