module
public import Proofs.Machine.TotalRoom

/-! The allocator of the review of the theorems: it grants every request of at least one byte and
refuses a request of zero bytes at every history. The review shows that the earlier statement of a
refusal (`TotalRefused`) holds on it for every history.

What a stop for a refusal says on this allocator now:

- `TotalRefused` holds exactly when the machine met every event of the history of the caller
  (`phantom_total_refused_iff`). The only size that this allocator refuses is zero bytes
  (`phantom_refuses_iff`). The statement names a history and a size of the machine, not a call of
  the run, so it holds here without a request of the run.
- The stop condition of `query` and `must` names an event of zero bytes of the list `writes`, after
  events that the machine all met (`phantom_query_refused`). It holds for every list with such an
  event (`phantom_query_stop`): the list is not tied to the calls of the run.
- Where the statement names the call of the host (`Buffer.At`, in `StackStop` and so in `RootStop`
  for `evaluate_reserved`), the host reports elements of zero bytes for that vector and answers
  the call of `grow` at the observed state with a refusal (`phantom_growth_refused`): there a
  request of zero bytes is made and refused. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir.Execution Lemma.Link.PlanRoom

namespace Lemma.Review

/-- The allocator of the review: 64 bits, every request of at least one byte is granted, a request
of zero bytes is refused at every history. -/
def phantom : Machine := ⟨64, by decide, fun _ bytes => decide (bytes ≠ 0)⟩

/-- The allocator of the review refuses exactly the requests of zero bytes. -/
theorem phantom_refuses_iff (history : List Event) (bytes : Nat) :
    phantom.grants history bytes = false ↔ bytes = 0 := by
  constructor
  · intro refused
    by_contra positive
    have granted : phantom.grants history bytes = true := by simp [phantom, positive]
    exact absurd (granted.symm.trans refused) (by decide)
  · rintro rfl
    rfl

/-- On the allocator of the review the statement of a refusal holds exactly when the reason is a
refusal and the machine met every event of the history of the caller. The earlier statement held
for every history. The statement still holds here without a request of the run: it names a
history and a size of the machine, not a call. -/
theorem phantom_total_refused_iff (prior : List Event) (reason : eval.storage.Stop) :
    Lemma.Machine.TotalRefused phantom prior reason ↔ reason = .Refused ∧ Passed phantom prior := by
  constructor
  · rintro ⟨kind,_,_,⟨tail,rfl⟩,met,_,_⟩
    refine ⟨kind,?_⟩
    intro pre a post eq
    exact met pre a (post ++ tail) (by simp [eq])
  · rintro ⟨kind,met⟩
    exact ⟨kind,prior,0,List.prefix_refl _,met,Nat.two_pow_pos _,
      (phantom_refuses_iff prior 0).mpr rfl⟩

/-- The stop condition of `query` and `must` on the allocator of the review: the request that it
names is an event of zero bytes of the list `writes`, and the machine met every event before
it. -/
theorem phantom_query_refused {prior writes : List Event} (paid : Passed phantom prior)
    (fits : Addressable phantom.bits writes)
    (stop : GrowthStop phantom (prior ++ writes) .Refused) :
    ∃ before after, writes = before ++ Event.allocate 0 :: after ∧
      Passed phantom (prior ++ before) := by
  obtain ⟨_,before,bytes,after,split,met,_,deny⟩ := stop.first paid fits
  obtain rfl := (phantom_refuses_iff _ _).mp deny
  exact ⟨before,after,split,met⟩

/-- The stop condition of `query` and `must` holds on the allocator of the review for every list
that has a request of zero bytes after events that the machine met. The list need not be the
requests of a call. -/
theorem phantom_query_stop {prior before after : List Event}
    (met : Passed phantom (prior ++ before)) :
    GrowthStop phantom (prior ++ (before ++ Event.allocate 0 :: after)) .Refused :=
  ⟨0,prior ++ before,Event.allocate 0,after,(List.append_assoc _ _ _).symm,
    by simp [Event.check,phantom],met⟩

/-- A refused growth that the statement names by the call of the host, on the allocator of the
review: the host reports elements of zero bytes for the vector, and it answers the call of `grow`
for one more element, at the observed state, with a refusal. The three premises are what
`StackStop.refused` gives for a stop of a push, at a state that `StackHistory` reaches. -/
theorem phantom_growth_refused {T M : Type} {host : eval.storage.Storage M} {state : M}
    {cells : alloc.vec.Vec T} {index : Usize} {events : List Event} {b : Buffer}
    (seen : b.At host state cells index phantom events)
    (full : b.capacity.val < index.val+1)
    (denied : phantom.grants (events ++ [.index (index.val+1)])
      ((index.val+1) * b.stride.val) = false) :
    b.stride.val = 0 ∧ ∀ count : Usize, count.val = index.val+1 →
      ∃ next, host.grow state cells count = ok (false,next,cells) := by
  have zero : (index.val+1) * b.stride.val = 0 := (phantom_refuses_iff _ _).mp denied
  have stride : b.stride.val = 0 := by
    rcases Nat.mul_eq_zero.mp zero with h | h
    · omega
    · exact h
  refine ⟨stride,fun count eq => ?_⟩
  obtain ⟨next,call⟩ := seen.grant count eq full (by rw [zero]; exact Nat.two_pow_pos _)
  rw [denied] at call
  exact ⟨next,call⟩

end Lemma.Review
