module
public import Proofs.Query.HostSpaceStrict

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval

variable {M T : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {s : M} {prior : List Event} {stride : Usize}

/-- Bounds checks leave the storage state unchanged. This law makes
    their logical events available when the allocator is next consulted. -/
def IndexLive (m : Machine) (live : M → List Event → Prop) : Prop :=
  ∀ {s xs n}, live s xs → n < 2 ^ m.bits → live s (xs ++ [.index n])

theorem QueryVector.indexed (v : QueryVector T host m live stride) (width : m.bits = Usize.numBits)
    (indices : IndexLive m live) (here : live s prior) (paid : Passed m prior)
    (dst : alloc.vec.Vec T) (i : Usize) :
    ∃ b : Buffer, b.stride = stride ∧ b.At host s dst i m prior ∧
      (Passed m (prior ++ b.events i) → i.val < Usize.max ∧
        live s (prior ++ [.index (i.val + 1)]) ∧ Passed m (prior ++ [.index (i.val + 1)]) ∧
        AtCapacity b.capacity.val host m live stride s (prior ++ [.index (i.val + 1)]) dst i.val) := by
  obtain ⟨n,initial⟩ := v.batch here dst i.val
  obtain ⟨cap,eq,call⟩ := initial.observed
  have move (small : i.val + 1 < 2 ^ m.bits) :
      AtCapacity cap.val host m live stride s (prior ++ [.index (i.val + 1)]) dst i.val := by
    obtain ⟨k,shifted⟩ := v.batch (indices here small) dst i.val
    obtain ⟨actual,size,run⟩ := shifted.observed
    rw [call] at run
    have same : cap = actual := by simpa using run
    rwa [same,size]
  have lim : Usize.max = 2 ^ m.bits - 1 := by simp [width,Usize.max,Usize.numBits]
  refine ⟨⟨cap,stride⟩,rfl,⟨call,?_⟩,?_⟩
  · intro count hcount large bytes
    have small : i.val + 1 < 2 ^ m.bits := by
      have size : count.val ≤ Usize.max := by scalar_tac
      have := m.positive
      have pos : 0 < 2 ^ m.bits := Nat.two_pow_pos _
      omega
    obtain ⟨next,run,ok⟩ := (move small).grow count hcount (by rwa [hcount]) (by rwa [hcount])
    exact ⟨next,by rwa [hcount] at run⟩
  · intro pass
    have check := pass prior (.index (i.val + 1)) _ rfl
    have small : i.val + 1 < 2 ^ m.bits := by
      by_contra bad
      simp [Event.check,bad] at check
    exact ⟨by omega,indices here small,paid.push check,move small⟩

theorem Buffer.history (b : Buffer) (i : Usize) :
    prior ++ b.events i =
      (prior ++ [.index (i.val + 1)]) ++ appendEvents b.capacity.val b.stride.val i.val := by
  simp [Buffer.events,requested,appendEvents]

theorem QueryVector.push (v : QueryVector stacks.Pending host m live stride)
    (width : m.bits = Usize.numBits) (indices : IndexLive m live)
    (here : live s prior) (paid : Passed m prior) (stack : stacks.PlaceStack) :
    ∃ b : Buffer, b.At host s stack.items stack.top m prior ∧
      ∀ {p t next}, stacks.PlaceStack.try_push host stack s p = ok (.Ok (),t,next) →
        Passed m (prior ++ b.events stack.top) → live next (prior ++ b.events stack.top) := by
  obtain ⟨b,rfl,observed,resume⟩ := v.indexed width indices here paid stack.items stack.top
  refine ⟨b,observed,?_⟩
  intro p t next call pass
  obtain ⟨room,active,grants,physical⟩ := resume pass
  obtain ⟨⟨r,later,row⟩,reserve,eq,post⟩ := spec_imp_exists (physical.reserve_at active grants width room)
  simp only [stacks.PlaceStack.try_push,reserve,bind_ok,uncurry] at call
  cases r with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at call
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at call
    obtain ⟨dst,pushed,result⟩ := (bind_eq_ok ..).mp call
    cases ok_injective result
    rw [Buffer.history]
    exact post.1

theorem QueryVector.retain (v : QueryVector T host m live stride) (size : stride.val ≤ 24)
    (width : m.bits = Usize.numBits) (indices : IndexLive m live)
    (here : live s prior) (paid : Passed m prior) (row : alloc.vec.Vec T) :
    ∃ b : Buffer, b.At host s row row.len m prior ∧ b.stride.val ≤ 24 ∧
      ∀ {x k next out}, storage.append host s row x = ok (.Ok k,next,out) →
        Passed m (prior ++ b.events row.len) → live next (prior ++ b.events row.len) := by
  obtain ⟨b,rfl,observed,resume⟩ := v.indexed width indices here paid row row.len
  refine ⟨b,observed,size,?_⟩
  intro x k next out call pass
  obtain ⟨room,active,grants,physical⟩ := resume pass
  have len : row.len.val = row.val.length := by simp
  rw [Buffer.history]
  rw [len] at physical room active grants ⊢
  obtain ⟨r,run,post⟩ := spec_imp_exists (physical.append_checked x active grants width room)
  rw [call] at run
  cases ok_injective run
  exact post.2.2.1

end Lemma.Ir.Execution
