module
public import Specification.Ir.VectorGrowth
public import Proofs.ExecutionFresh

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Ir.Execution

theorem Addressable.append {bits : Nat} {xs ys : List Event}
    (a : Addressable bits xs) (b : Addressable bits ys) : Addressable bits (xs ++ ys) := by
  constructor
  · intro n h
    exact (List.mem_append.mp h).elim (a.1 n) (b.1 n)
  · intro n h
    exact (List.mem_append.mp h).elim (a.2 n) (b.2 n)

theorem Growth.push_layout {bits stride n : Nat} (g : Growth)
    (room : (n + 1) * stride < 2 ^ (bits - 1)) :
    Addressable bits (g.push stride n) := by
  unfold Growth.push appendEvents
  split <;> simp [Addressable,room]

theorem Growth.writes_layout {bits stride start n : Nat} (g : Growth)
    (room : (start + n) * stride < 2 ^ (bits - 1)) :
    Addressable bits (g.writes stride start n) := by
  induction n generalizing start with
  | zero => simp [Growth.writes,Addressable]
  | succ n ih =>
    rw [Growth.writes]
    exact (g.push_layout (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) room)).append
      (ih (by rwa [show start + 1 + n = start + (n + 1) by omega]))

theorem Growth.writes_add (g : Growth) (stride start left right : Nat) :
    g.writes stride start (left + right) =
      g.writes stride start left ++ g.writes stride (start + left) right := by
  induction left generalizing start with
  | zero => simp [writes]
  | succ n ih =>
    rw [Nat.succ_add, writes, writes, ih, List.append_assoc]
    rw [show start + 1 + n = start + (n + 1) by omega]

theorem Growth.push_reuse (g : Growth) {n : Nat} (spare : n < g.capacity n) (stride : Nat) :
    g.push stride n = [] ∧ g.capacity (n + 1) = g.capacity n :=
  ⟨by simp [push,appendEvents,show ¬ g.capacity n < n + 1 by omega],g.reuse n spare⟩

open Lemma.eval.storage

variable {T M : Type} {host : Storage M} {m : Machine} {state : M}
  {prior : List Event} {live : M → List Event → Prop} {stride : Usize} {g : Growth}

/-- The physical layout is observed at the particular push. The allocator
may leave different amounts of spare capacity in different vectors. -/
structure AtCapacity (available : Nat) (host : Storage M) (m : Machine)
    (live : M → List Event → Prop) (stride : Usize) (state : M) (prior : List Event)
    (cells : alloc.vec.Vec T) (index : Nat := cells.val.length) : Prop where
  observed : ∃ capacity : Usize, capacity.val = available ∧
    host.layout false state cells = ok ((capacity,stride),cells)
  grow : ∀ count : Usize, count.val = index + 1 →
    available < count.val →
    count.val * stride.val < 2 ^ (m.bits - 1) →
    ∃ next, host.grow state cells count =
      ok (m.grants prior (count.val * stride.val),next,cells) ∧
      (m.grants prior (count.val * stride.val) = true →
        live next (prior ++ [.allocate (count.val * stride.val)]))

abbrev Growth.At (g : Growth) (host : Storage M) (m : Machine)
    (live : M → List Event → Prop) (stride : Usize) (state : M) (prior : List Event)
    (cells : alloc.vec.Vec T) :=
  AtCapacity (g.capacity cells.val.length) host m live stride state prior cells

theorem Growth.append {cells : alloc.vec.Vec T}
    (physical : g.At host m live stride state prior cells) (value : T)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : cells.val.length < Usize.max)
    (fits : (cells.val.length + 1) * stride.val < 2 ^ (m.bits - 1)) :
    let n := cells.val.length + 1
    let history := prior ++ g.push stride.val cells.val.length
    Lemma.eval.storage.append host state cells value ⦃ r =>
      match r.1 with
      | .Ok k => k.val = cells.val.length ∧ cells.push value = ok r.2.2 ∧
          live r.2.1 history ∧ Passed m history ∧
          ∃ cap : Usize, cap.val = g.capacity cells.val.length ∧ Backed host state r.2.1 cells n cap
      | .Err reason => reason = .Refused ∧ r.2.2 = cells ∧ ∀ rest, ResourceFailureAt m
          (history ++ rest) (.refused (n * stride.val)) ⦄ := by
  obtain ⟨cap,eq,layout⟩ := physical.observed
  obtain ⟨⟨out,next,v⟩,call,result⟩ := spec_imp_exists
    (append_live cells value cap layout (fun count len less =>
      physical.grow count len (by rw [← eq]; exact less) (by rwa [len]))
      here passed width small fits)
  dsimp only at result ⊢
  simp only [call,spec_ok]
  simp only [requested,eq,decide_eq_true_eq, Growth.push,appendEvents] at result ⊢
  cases out with
  | Err => exact result
  | Ok =>
    obtain ⟨idx,push,alive,pass,backed⟩ := result
    exact ⟨idx,push,alive,pass,cap,eq,backed⟩

/-- Splitting a push loop at a stack cursor charges only slots beyond
the high water mark, including when a whole batch overwrites old values. -/
theorem Growth.stack_split (g : Growth) (stride high top first last : Nat) :
    g.writes stride high (top + first + last - high) =
      g.writes stride high (top + first - high) ++
      g.writes stride (max high (top + first)) (top + first + last - max high (top + first)) := by
  let k := top + first
  rw [show top + first + last - high =
      (k - high) + (k + last - max high k) by unfold k; omega, writes_add]
  rw [show high + (k - high) = max high (top + first) by unfold k; omega]

theorem Growth.stack_push (g : Growth) (stride high top : Nat) (active : top ≤ high) :
    g.writes stride high (top + 1 - high) =
      if top < high then [] else g.push stride high := by
  split
  · rw [Nat.sub_eq_zero_of_le (by omega), writes]
  · rw [show top + 1 - high = 1 by omega, writes, writes, List.append_nil]

/-- For an existing vector, an index that fits in a word can still need more
bytes than one allocation can hold. A layout failure occurs before asking
the allocator and leaves the vector untouched. -/
theorem AtCapacity.reserve_count {available : Nat} {cells : alloc.vec.Vec T}
    {count : Usize} (physical : AtCapacity available host m live stride state prior cells (count.val - 1))
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits) :
    let n := count.val
    let history := prior ++ bufferEvents available stride.val count.val
    Lemma.eval.storage.reserve host state cells count ⦃ r =>
      r.2.2 = cells ∧
      match r.1 with
      | .Ok _ =>
          live r.2.1 history ∧ Passed m history ∧
          ∃ cap : Usize, cap.val = available ∧ Backed host state r.2.1 cells n cap
      | .Err reason => (reason = .Refused ∨ reason = .Layout) ∧ ∀ rest,
          ResourceFailureAt m (history ++ rest) (stopAt n stride reason) ⦄ := by
  dsimp only
  obtain ⟨cap,eq,layout⟩ := physical.observed
  by_cases fits : count.val * stride.val < 2 ^ (m.bits - 1)
  · refine spec_mono (reserve_live cells count cap layout (fun lt =>
      physical.grow count (by change cap.val < count.val at lt; omega)
        (by rw [← eq]; exact lt) fits) here passed width fits) ?_
    rintro ⟨out,next,v⟩ ⟨same,result⟩
    refine ⟨same,?_⟩
    have lt : (cap < count) = (available < count.val) := by
      change (cap.val < count.val) = _
      rw [eq]
    simp only [requested,lt,decide_eq_true_eq] at result
    cases out with
    | Ok => exact ⟨result.1,result.2.1,cap,eq,result.2.2⟩
    | Err reason =>
      obtain ⟨rfl,failure⟩ := result
      exact ⟨.inl rfl,failure⟩
  by_cases need : available < count.val
  case neg =>
    have spare : count ≤ cap := by scalar_tac
    unfold Lemma.eval.storage.reserve Lemma.eval.storage.reserve_for
    simp only [layout,uncurry,bind_ok,spare,ite_true,spec_ok,bufferEvents,need,
      ite_false,List.append_nil]
    exact ⟨trivial,here,passed,cap,eq,.inl ⟨by omega,rfl⟩⟩
  have lt : cap < count := by scalar_tac
  obtain ⟨⟨out,next,v⟩,call,same,_,res⟩ := spec_imp_exists
    (reserve_spec host state cells count cap stride (prior := prior) width layout
      (fun _ fit => False.elim (fits fit)))
  have result := reservation_spec passed width res
  simp only [requested,decide_eq_true lt,ite_true] at result
  rw [call,spec_ok]
  refine ⟨same,?_⟩
  cases out with
  | Ok =>
    have pass : Passed m (prior ++ [.allocate (count.val * stride.val)]) := result
    have := pass prior _ [] rfl
    simp [Event.check, fits] at this
  | Err reason =>
    have stop : stopAt count.val stride reason =
        .layout (count.val * stride.val) := by
      have fail : ResourceFailureAt m (prior ++ [.allocate (count.val * stride.val)])
          (.layout (count.val * stride.val)) :=
        ⟨prior,_,[],rfl,by simp [Event.check,fits],passed⟩
      exact ResourceFailureAt.unique (by simpa using result []) fail
    cases reason <;> simp only [stopAt] at stop <;> try contradiction
    simp only [bufferEvents,need,ite_true]
    exact ⟨.inr trivial,result⟩

theorem AtCapacity.reserve_at {available : Nat} {cells : alloc.vec.Vec T}
    {index : Usize} (physical : AtCapacity available host m live stride state prior cells index.val)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : index.val < Usize.max) :
    let n := index.val + 1
    let history := prior ++ appendEvents available stride.val index.val
    Lemma.eval.storage.reserve_index host state cells index ⦃ r =>
      r.2.2 = cells ∧
      match r.1 with
      | .Ok _ =>
          live r.2.1 history ∧ Passed m history ∧
          ∃ cap : Usize, cap.val = available ∧ Backed host state r.2.1 cells n cap
      | .Err reason => (reason = .Refused ∨ reason = .Layout) ∧ ∀ rest,
          ResourceFailureAt m (history ++ rest) (stopAt n stride reason) ⦄ := by
  dsimp only
  have add := Usize.checked_add_bv_spec index 1#usize
  cases inc : index.checked_add 1#usize <;> rw [inc] at add
  · change Usize.max < index.val + 1 at add
    omega
  rename_i count
  have hc : count.val = index.val + 1 := add.2.1
  unfold Lemma.eval.storage.reserve_index Lemma.eval.storage.reserve_index_for
  simp only [← Lemma.eval.storage.reserve.eq_def]
  simp only [inc,lift,bind_ok]
  have phys : AtCapacity available host m live stride state prior cells (count.val - 1) := by
    rwa [hc, Nat.add_sub_cancel]
  simpa only [hc, bufferEvents, appendEvents] using
    (AtCapacity.reserve_count (count := count) phys here passed width)

theorem AtCapacity.reserve_next {available : Nat} {cells : alloc.vec.Vec T}
    (physical : AtCapacity available host m live stride state prior cells)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : cells.val.length < Usize.max) :
    let n := cells.val.length + 1
    let history := prior ++ appendEvents available stride.val cells.val.length
    Lemma.eval.storage.reserve_index host state cells cells.len ⦃ r =>
      r.2.2 = cells ∧
      match r.1 with
      | .Ok _ =>
          live r.2.1 history ∧ Passed m history ∧
          ∃ cap : Usize, cap.val = available ∧ Backed host state r.2.1 cells n cap
      | .Err reason => (reason = .Refused ∨ reason = .Layout) ∧ ∀ rest,
          ResourceFailureAt m (history ++ rest) (stopAt n stride reason) ⦄ :=
  AtCapacity.reserve_at (index := cells.len) physical here passed width small

theorem AtCapacity.append_checked {available : Nat} {cells : alloc.vec.Vec T}
    (physical : AtCapacity available host m live stride state prior cells) (value : T)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : cells.val.length < Usize.max) :
    let n := cells.val.length + 1
    let history := prior ++ appendEvents available stride.val cells.val.length
    Lemma.eval.storage.append host state cells value ⦃ r =>
      match r.1 with
      | .Ok k => k.val = cells.val.length ∧ cells.push value = ok r.2.2 ∧
          live r.2.1 history ∧ Passed m history ∧
          ∃ cap : Usize, cap.val = available ∧ Backed host state r.2.1 cells n cap
      | .Err reason => (reason = .Refused ∨ reason = .Layout) ∧ r.2.2 = cells ∧ ∀ rest,
          ResourceFailureAt m (history ++ rest) (stopAt n stride reason) ⦄ := by
  dsimp only
  unfold Lemma.eval.storage.append Lemma.eval.storage.append_for
  simp only [← Lemma.eval.storage.reserve_index.eq_def]
  obtain ⟨⟨out,next,v⟩,call,same,result⟩ := spec_imp_exists
    (AtCapacity.reserve_next physical here passed width small)
  change v = cells at same
  subst v
  simp only [call,uncurry,bind_ok]
  cases out with
  | Ok =>
    obtain ⟨v,push,_⟩ := spec_imp_exists (alloc.vec.Vec.push_spec cells value small)
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,push,spec_ok]
    exact ⟨rfl,trivial,result⟩
  | Err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simpa using result

theorem Growth.reserve_next {cells : alloc.vec.Vec T}
    (physical : g.At host m live stride state prior cells)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : cells.val.length < Usize.max) :
    let n := cells.val.length + 1
    let history := prior ++ g.push stride.val cells.val.length
    Lemma.eval.storage.reserve_index host state cells cells.len ⦃ r =>
      r.2.2 = cells ∧
      match r.1 with
      | .Ok _ =>
          live r.2.1 history ∧ Passed m history ∧
          ∃ cap : Usize, cap.val = g.capacity cells.val.length ∧ Backed host state r.2.1 cells n cap
      | .Err reason => (reason = .Refused ∨ reason = .Layout) ∧ ∀ rest,
          ResourceFailureAt m (history ++ rest) (stopAt n stride reason) ⦄ :=
  AtCapacity.reserve_next physical here passed width small

theorem Growth.append_checked {cells : alloc.vec.Vec T}
    (physical : g.At host m live stride state prior cells) (value : T)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : cells.val.length < Usize.max) :
    let n := cells.val.length + 1
    let history := prior ++ g.push stride.val cells.val.length
    Lemma.eval.storage.append host state cells value ⦃ r =>
      match r.1 with
      | .Ok k => k.val = cells.val.length ∧ cells.push value = ok r.2.2 ∧
          live r.2.1 history ∧ Passed m history ∧
          ∃ cap : Usize, cap.val = g.capacity cells.val.length ∧ Backed host state r.2.1 cells n cap
      | .Err reason => (reason = .Refused ∨ reason = .Layout) ∧ r.2.2 = cells ∧ ∀ rest,
          ResourceFailureAt m (history ++ rest) (stopAt n stride reason) ⦄ :=
  AtCapacity.append_checked physical value here passed width small

end Lemma.Ir.Execution
