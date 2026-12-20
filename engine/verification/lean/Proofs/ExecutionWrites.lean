module
public import Specification.Ir.VectorGrowth
public import Proofs.ExecutionFresh

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Ir.Execution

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
  ⟨by simp [push,show ¬ g.capacity n < n + 1 by omega],g.reuse n spare⟩

open Lemma.eval.storage

variable {T M : Type} {host : Storage M} {m : Machine} {state : M}
  {prior : List Event} {live : M → List Event → Prop} {stride : Usize} {g : Growth}

/-- The physical layout is observed at the particular push. The allocator
may leave different amounts of spare capacity in different vectors. -/
structure Growth.At (g : Growth) (host : Storage M) (m : Machine)
    (live : M → List Event → Prop) (stride : Usize) (state : M) (prior : List Event)
    (cells : alloc.vec.Vec T) : Prop where
  observed : ∃ capacity : Usize, capacity.val = g.capacity cells.val.length ∧
    host.layout state cells = ok ((capacity,stride),cells)
  grow : ∀ count : Usize, count.val = cells.val.length + 1 →
    g.capacity cells.val.length < count.val →
    count.val * stride.val < 2 ^ (m.bits - 1) →
    ∃ next, host.grow state cells count =
      ok (m.grants prior (count.val * stride.val),next,cells) ∧
      (m.grants prior (count.val * stride.val) = true →
        live next (prior ++ [.allocate (count.val * stride.val)]))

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
  simp only [requested,eq,decide_eq_true_eq, Growth.push] at result ⊢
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
theorem Growth.append_checked {cells : alloc.vec.Vec T}
    (physical : g.At host m live stride state prior cells) (value : T)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : cells.val.length < Usize.max)
    (current : g.capacity cells.val.length * stride.val < 2 ^ (m.bits - 1)) :
    let n := cells.val.length + 1
    let history := prior ++ g.push stride.val cells.val.length
    Lemma.eval.storage.append host state cells value ⦃ r =>
      match r.1 with
      | .Ok k => k.val = cells.val.length ∧ cells.push value = ok r.2.2 ∧
          live r.2.1 history ∧ Passed m history ∧
          ∃ cap : Usize, cap.val = g.capacity cells.val.length ∧ Backed host state r.2.1 cells n cap
      | .Err reason => (reason = .Refused ∨ reason = .Layout) ∧ r.2.2 = cells ∧ ∀ rest,
          ResourceFailureAt m (history ++ rest) (stopAt n stride reason) ⦄ := by
  dsimp only
  by_cases fits : (cells.val.length + 1) * stride.val < 2 ^ (m.bits - 1)
  · refine spec_mono (Growth.append physical value here passed width small fits) ?_
    rintro ⟨out,next,v⟩ result
    cases out with
    | Ok => exact result
    | Err reason =>
      obtain ⟨rfl,same,failure⟩ := result
      exact ⟨.inl rfl,same,failure⟩
  have need : g.capacity cells.val.length < cells.val.length + 1 := by
    by_contra! h
    exact fits (lt_of_le_of_lt (Nat.mul_le_mul_right _ h) current)
  obtain ⟨cap,eq,layout⟩ := physical.observed
  have add := Usize.checked_add_bv_spec cells.len 1#usize
  cases inc : cells.len.checked_add 1#usize <;> rw [inc] at add
  · change Usize.max < cells.val.length + 1 at add
    omega
  rename_i count
  have hc : count.val = cells.val.length + 1 := add.2.1
  have lt : cap < count := by scalar_tac
  obtain ⟨⟨out,next,v⟩,call,same,_,res⟩ := spec_imp_exists
    (reserve_spec host state cells count cap stride (prior := prior) width layout
      (fun _ fit => False.elim (fits (by rwa [← hc]))))
  have result := reservation_spec passed width res
  simp only [requested,decide_eq_true lt,ite_true,hc] at result
  unfold Lemma.eval.storage.append Lemma.eval.storage.reserve_index
  simp only [inc,lift,bind_ok,call,uncurry]
  cases out with
  | Ok =>
    have pass : Passed m (prior ++ [.allocate ((cells.val.length + 1) * stride.val)]) := result
    have := pass prior _ [] rfl
    simp [Event.check, fits] at this
  | Err reason =>
    have stop : stopAt (cells.val.length + 1) stride reason =
        .layout ((cells.val.length + 1) * stride.val) := by
      have fail : ResourceFailureAt m (prior ++ [.allocate ((cells.val.length + 1) * stride.val)])
          (.layout ((cells.val.length + 1) * stride.val)) :=
        ⟨prior,_,[],rfl,by simp [Event.check,fits],passed⟩
      exact ResourceFailureAt.unique (by simpa using result []) fail
    cases reason <;> simp only [stopAt] at stop <;> try contradiction
    simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,spec_ok,Growth.push,need]
    refine ⟨same,fun rest => ?_⟩
    simpa using result rest

end Lemma.Ir.Execution
