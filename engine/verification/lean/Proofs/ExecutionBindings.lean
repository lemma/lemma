module
public import Proofs.ExecutionCells
public import Proofs.ExecutionSupply
public import Proofs.Steps.GivenRequest
public import Specification.Ir.InputStorage

/-! Insertions in the request preserve the host state of the path walk.
In particular, growing the first-entry index is decided after checking
the entry vector. Both checks precede publication. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open Lemma.eval Lemma.Bytes PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {entry word : Usize} {req : request.Request}

/-- A granted reservation depends on the exact capacity observed for
this vector, even if an earlier vector had the same logical contents. -/
structure BindingHost (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (entry word : Usize) : Prop where
  width : m.bits = Usize.numBits
  entrySize : entry.val ≤ 16
  wordSize : word.val ≤ 8
  entries : ∀ {s events} (r : request.Request), live s events → Passed m events →
    ∃ available, AtCapacity available host m live entry s events r.entries
  slots : ∀ {s events} (r : request.Request) (k : Usize), live s events → Passed m events →
    ∃ available, AtCapacity available host m live word s events r.first k.val

inductive BindingTrail (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (entry word : Usize)
    (initial : M) (start : List Event) (base : request.Request) :
    M → List Event → request.Request → Prop where
  | startAt : BindingTrail host m live entry word initial start base initial start base
  | insert {s events r next out} (key value : Usize) (a b : Nat) (middle : M) :
    BindingTrail host m live entry word initial start base s events r →
    AtCapacity a host m live entry s events r.entries →
    (∃ cap : Usize, cap.val = a ∧ Backed host s middle r.entries (r.entries.val.length+1) cap) →
    AtCapacity b host m live word middle (events ++ appendEvents a entry.val r.entries.val.length)
      r.first key.val →
    (∃ cap : Usize, cap.val = b ∧ Backed host middle next r.first (key.val+1) cap) →
    r.try_supply host s key value = ok (.Ok (),out,next) →
    BindingTrail host m live entry word initial start base next
      (events ++ appendEvents a entry.val r.entries.val.length ++ appendEvents b word.val key.val) out

variable {base : request.Request} {initial : M} {start : List Event}

theorem BindingTrail.prefix (trail : BindingTrail host m live entry word initial start base state prior req) :
    start <+: prior := by
  induction trail with
  | startAt => exact List.prefix_refl _
  | insert _ _ _ _ _ _ _ _ _ _ _ ih => exact (ih.trans (List.prefix_append _ _)).trans (List.prefix_append _ _)

/-- The failed vector needed one additional slot at the indicated index. -/
def BindingStop (m : Machine) (start : List Event) (entries slots : Nat) (reason : storage.Stop) : Prop :=
  ∃ events available stride index, start <+: events ∧ Passed m events ∧
    ((index < entries ∧ stride ≤ 16) ∨ (index < slots ∧ stride ≤ 8)) ∧
    GrowthStop m (events ++ appendEvents available stride index) reason

theorem BindingStop.denied {n k : Nat} {reason : storage.Stop}
    (failure : BindingStop m start n k reason) (entries : n * 16 < 2 ^ (m.bits - 1))
    (slots : k * 8 < 2 ^ (m.bits - 1)) :
    reason = .Refused ∧ ∃ before bytes, start <+: before ∧ m.grants before bytes = false := by
  obtain ⟨events,available,stride,index,pre,pass,size,fail⟩ := failure
  have bound : (index + 1) * stride < 2 ^ (m.bits - 1) := by
    rcases size with ⟨count,le⟩ | ⟨count,le⟩
    · exact lt_of_le_of_lt (Nat.mul_le_mul count le) entries
    · exact lt_of_le_of_lt (Nat.mul_le_mul count le) slots
  have room : Addressable m.bits (appendEvents available stride index) := by
    unfold appendEvents
    split <;> simp [Addressable,bound]
  obtain ⟨eq,a,n,-,-,deny⟩ := fail.denied pass room
  exact ⟨eq,_,n,pre.trans (List.prefix_append _ _),deny⟩

/-- The request that the stop names is the first event that the machine does not meet: the
machine met every event of the history before it, and a layout holds its size. -/
theorem BindingStop.first {n k : Nat} {reason : storage.Stop}
    (failure : BindingStop m start n k reason) (entries : n * 16 < 2 ^ (m.bits - 1))
    (slots : k * 8 < 2 ^ (m.bits - 1)) :
    reason = .Refused ∧ ∃ before bytes, start <+: before ∧ Passed m before ∧
      bytes < 2 ^ (m.bits - 1) ∧ m.grants before bytes = false := by
  obtain ⟨events,available,stride,index,pre,pass,size,fail⟩ := failure
  have bound : (index + 1) * stride < 2 ^ (m.bits - 1) := by
    rcases size with ⟨count,le⟩ | ⟨count,le⟩
    · exact lt_of_le_of_lt (Nat.mul_le_mul count le) entries
    · exact lt_of_le_of_lt (Nat.mul_le_mul count le) slots
  have room : Addressable m.bits (appendEvents available stride index) := by
    unfold appendEvents
    split <;> simp [Addressable,bound]
  obtain ⟨eq,a,n,-,-,met,size,deny⟩ := fail.first pass room
  exact ⟨eq,_,n,pre.trans (List.prefix_append _ _),met,size,deny⟩

theorem BindingTrail.supply (access : BindingHost host m live entry word)
    (trail : BindingTrail host m live entry word initial start base state prior req)
    (alive : live state prior) (paid : Passed m prior)
    (key value : Usize) {n k : Nat} (count : req.entries.val.length < n)
    (keys : key.val < k) (ns : n ≤ Usize.max) (ks : k ≤ Usize.max) :
    req.try_supply host state key value ⦃ r => match r.1 with
      | .Err reason => r.2.1 = req ∧ BindingStop m start n k reason
      | .Ok _ => Lemma.Bytes.Supplied req key value r.2.1 ∧ ∃ events,
          BindingTrail host m live entry word initial start base r.2.2 events r.2.1 ∧
          live r.2.2 events ∧ Passed m events ⦄ := by
  obtain ⟨a,entries⟩ := access.entries req alive paid
  obtain ⟨⟨decision,middle,v⟩,reserve,same,status⟩ :=
    spec_imp_exists (entries.reserve_next alive paid access.width (count.trans_le ns))
  change v = req.entries at same
  subst v
  unfold request.Request.try_supply
  simp only [reserve,bind_ok,uncurry]
  cases decision with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    have stop := status.2 []
    rw [List.append_nil] at stop
    exact ⟨prior,a,entry.val,_,trail.prefix,paid,.inl ⟨count,access.entrySize⟩,
      growthStop_of status.1 stop⟩
  | Ok =>
    obtain ⟨current,passed,back⟩ := status
    obtain ⟨b,slots⟩ := access.slots req key current passed
    obtain ⟨⟨decision,next,row⟩,write,same,done⟩ := spec_imp_exists
      (slots.reserve_at (index := key) current passed access.width (keys.trans_le ks))
    change row = req.first at same
    subst row
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,write,uncurry]
    cases decision with
    | Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      have stop := done.2 []
      rw [List.append_nil] at stop
      exact ⟨_,b,word.val,_,trail.prefix.trans (List.prefix_append _ _),passed,
        .inr ⟨keys,access.wordSize⟩,growthStop_of done.1 stop⟩
    | Ok =>
      obtain ⟨ready,pass,index⟩ := done
      obtain ⟨out,supply,updated⟩ := spec_imp_exists
        (supply_spec req key value (count.trans_le ns) (keys.trans_le ks))
      have call : req.try_supply host state key value = ok (.Ok (),out,next) := by
        simp [request.Request.try_supply,reserve,write,supply,core.result.Result.Insts.CoreOpsTry.branch]
      simp only [supply,bind_ok,spec_ok]
      exact ⟨updated,_,.insert key value a b middle trail entries back slots index call,ready,pass⟩

end Lemma.Ir.Execution
