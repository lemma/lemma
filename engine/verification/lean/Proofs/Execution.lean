module
public import Specification.Ir.Execution

@[expose] public section

namespace Lemma.Ir.Execution

variable {α : Type} {events : List Event} {law : α → Prop}
    {execute : Machine → Run α} {m : Machine}

/-- A workload representable at a fixed width can run at that width with
an allocator which grants each request. -/
theorem sufficient_at_width {bits : Nat} (hb : 0 < bits)
    (hi : ∀ n, Event.input n ∈ events → n < 2 ^ bits)
    (ha : Addressable bits events) :
    ∃ m : Machine, m.bits = bits ∧ InputFits m events ∧ Sufficient m events :=
  ⟨⟨bits, hb, fun _ _ => true⟩, rfl, hi, ha, fun _ _ _ _ => rfl⟩

private def size : Event → Nat
  | .input n | .index n | .allocate n | .release n => n

/-- Each finite execution admits a machine. The witness is a proof of
existence only and is never used to reject a program or a request. -/
theorem sufficient_exists (events : List Event) :
    ∃ m, InputFits m events ∧ Sufficient m events := by
  let amount := (events.map size).sum
  have bound (e : Event) (he : e ∈ events) : size e ≤ amount :=
    List.le_sum_of_mem (List.mem_map_of_mem he)
  have room (e : Event) (he : e ∈ events) : size e < 2 ^ (amount + 1) :=
    lt_trans (Nat.lt_succ_of_le (bound e he)) Nat.lt_two_pow_self
  obtain ⟨m, _, h⟩ := sufficient_at_width (events := events) (bits := amount + 1)
    (Nat.succ_pos _) (fun n hn => room (.input n) hn)
    ⟨fun n hn => room (.index n) hn,
     fun n hn => lt_of_le_of_lt (bound (.allocate n) hn) Nat.lt_two_pow_self⟩
  exact ⟨m, h⟩

theorem no_failure (hi : InputFits m events) (hs : Sufficient m events)
    (cause : ResourceFailure) : ¬ ResourceFailureAt m events cause := by
  rintro ⟨pre, e, post, h, hc, _⟩
  have he : e ∈ events := by rw [h]; simp
  cases e with
  | input n => simp [Event.check, hi n he] at hc
  | index n => simp [Event.check, hs.1.1 n he] at hc
  | allocate n => simp [Event.check, hs.1.2 n he, hs.2 pre n post h] at hc
  | release => contradiction

/-- Completion follows from safety and a concrete witness for every stop. -/
theorem correct_of_witnesses
    (safe : ∀ m, execute m ≠ .broken)
    (sound : ∀ m a, execute m = .returned a → law a)
    (stop : ∀ m r, execute m = .stopped r → ResourceFailureAt m events r) :
    Correct events law execute := by
  refine ⟨safe, sound, stop, ?_⟩
  intro host hi hs
  cases h : execute host with
  | returned a => exact ⟨a, rfl⟩
  | stopped r => exact (no_failure hi hs r (stop host r h)).elim
  | broken => exact (safe host h).elim

theorem Correct.returns (h : Correct events law execute) :
    ∃ host a, execute host = .returned a ∧ law a := by
  obtain ⟨host, hi, hs⟩ := sufficient_exists events
  obtain ⟨a, ha⟩ := h.completes host hi hs
  exact ⟨host, a, ha, h.sound host a ha⟩

theorem always_stopped_impossible (reason : Machine → ResourceFailure) :
    ¬ Correct events law (fun host => .stopped (reason host)) := by
  intro h
  obtain ⟨_, _, he, _⟩ := h.returns
  contradiction

/-- A prefix can be extended by one successful event. The allocator sees the
same history when the computation resumes after that event. -/
def Passed (m : Machine) (history : List Event) : Prop :=
  ∀ pre a post, history = pre ++ a :: post → a.check m pre = none

theorem Passed.push {history : List Event} {e : Event}
    (h : Passed m history) (ok : e.check m history = none) : Passed m (history ++ [e]) := by
  intro pre a post he
  cases post using List.reverseRecOn with
  | nil =>
    obtain ⟨rfl, hlast⟩ := List.append_inj he (by simpa using congrArg List.length he)
    cases hlast
    exact ok
  | append_singleton tail last =>
    rw [← List.cons_append, ← List.append_assoc] at he
    have same := List.append_inj_left he (by simpa [← Nat.add_assoc] using congrArg List.length he)
    exact h pre a tail same

/-- Resource checks in execution order, stopping at the first refusal. -/
def checkFrom (m : Machine) (history : List Event) : List Event → Option ResourceFailure
  | [] => none
  | e :: tail => match e.check m history with
    | some cause => some cause
    | none => checkFrom m (history ++ [e]) tail

theorem checkFrom_spec {history : List Event} (hp : Passed m history) (tail : List Event) :
    match checkFrom m history tail with
    | none => Passed m (history ++ tail)
    | some cause => ResourceFailureAt m (history ++ tail) cause := by
  induction tail generalizing history with
  | nil => simpa [checkFrom] using hp
  | cons e tail ih =>
    rw [checkFrom]
    cases he : e.check m history with
    | none => simpa using ih (hp.push he)
    | some r => exact ⟨history, e, tail, rfl, he, hp⟩

theorem checkFrom_correct {answer : α} (ha : law answer) (trace : List Event) :
    Correct trace law (fun host => match checkFrom host [] trace with
      | none => .returned answer
      | some cause => .stopped cause) := by
  apply correct_of_witnesses
  · intro host
    cases checkFrom host [] trace <;> simp
  · intro host a he
    cases h : checkFrom host [] trace <;> simp [h] at he
    exact he ▸ ha
  · intro host cause he
    have checked := checkFrom_spec (m := host) (history := []) (by simp [Passed]) trace
    cases h : checkFrom host [] trace with
    | none => simp [h] at he
    | some r =>
      simp [h] at he
      subst r
      simpa [h] using checked

/-- A helper sees the allocator history of its caller. A failure in the
caller prevents all checks in the helper. -/
theorem checkFrom_append (m : Machine) (history prefixEvents rest : List Event) :
    checkFrom m history (prefixEvents ++ rest) =
      match checkFrom m history prefixEvents with
      | none => checkFrom m (history ++ prefixEvents) rest
      | some r => some r := by
  induction prefixEvents generalizing history with
  | nil => simp [checkFrom]
  | cons e es ih =>
    simp only [List.cons_append,checkFrom]
    cases e.check m history <;> simp [ih]

theorem Passed.resume {prior : List Event} (hp : Passed m (prior ++ events)) :
    checkFrom m prior events = none := by
  induction events generalizing prior with
  | nil => rfl
  | cons e es ih =>
    rw [checkFrom,hp prior e es rfl]
    exact ih (by simpa using hp)

theorem stopped_iff {cause : ResourceFailure} :
    checkFrom m [] events = some cause ↔ ResourceFailureAt m events cause := by
  constructor
  · intro run
    have result := checkFrom_spec (m := m) (history := []) (by simp [Passed]) events
    simpa [run] using result
  · rintro ⟨prior,e,rest,rfl,stop,passed⟩
    have before : Passed m ([] ++ prior) := by simpa using (show Passed m prior from passed)
    rw [checkFrom_append,before.resume,List.nil_append]
    simp [checkFrom,stop]

theorem ResourceFailureAt.unique {a b : ResourceFailure}
    (ha : ResourceFailureAt m events a) (hb : ResourceFailureAt m events b) : a = b :=
  Option.some.inj ((stopped_iff.mpr ha).symm.trans (stopped_iff.mpr hb))

theorem passed_iff : Passed m events ↔ InputFits m events ∧ Sufficient m events := by
  constructor
  · intro hp
    refine ⟨?_,⟨?_,?_⟩,?_⟩
    · intro n hn
      obtain ⟨before,after,eq⟩ := List.append_of_mem hn
      simpa [Event.check] using hp before _ after eq
    · intro n hn
      obtain ⟨before,after,eq⟩ := List.append_of_mem hn
      simpa [Event.check] using hp before _ after eq
    · intro n hn
      obtain ⟨before,after,eq⟩ := List.append_of_mem hn
      have check := hp before _ after eq
      by_contra tooLarge
      simp [Event.check,tooLarge] at check
    · intro before n after eq
      have check := hp before _ after eq
      cases h : m.grants before n
      · simp [Event.check,h] at check
        split at check <;> contradiction
      · rfl
  · rintro ⟨hi,hs⟩
    intro before e after eq
    have mem : e ∈ events := by rw [eq]; simp
    cases e with
    | input n => simp [Event.check,hi n mem]
    | index n => simp [Event.check,hs.1.1 n mem]
    | allocate n => simp [Event.check,hs.1.2 n mem,hs.2 before n after eq]
    | release => rfl

end Lemma.Ir.Execution
