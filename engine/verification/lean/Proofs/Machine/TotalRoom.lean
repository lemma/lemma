module
public import Proofs.Machine.TotalStart
public import Proofs.Machine.VisitRoom
public import Proofs.Memo.Denial

/-! Sufficient space for the whole traversal, including writes that precede
a failed visit. The work allowance is shared across all visits. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.Execution Lemma.Link.PlanRoom

variable {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}
    {initial : M} {prior : List Event} {c : Ctx} {E : List Entry} {W : Nat}
    {reason : eval.storage.Stop}

structure TotalRoom (host : eval.storage.Storage M) (m : Execution.Machine)
    (c : Ctx) (E : List Entry) (W : Nat) : Prop where
  bound : machineWork c E ≤ W
  fits : 64 * W < 2 ^ m.bits
  buffers : (3 * W + 2) * 96 < 2 ^ (m.bits - 1)
  steps : StepLayout m.bits E W
  frame : ∀ {s prior state stack events} {b : Buffer},
    StackHistory host (m.after prior) s true state stack events →
    b.At host state stack.items stack.top (m.after prior) events → b.stride.val ≤ 24

def TotalRefused (m : Execution.Machine) (prior : List Event) (reason : eval.storage.Stop) : Prop :=
  reason = .Refused ∧ ∃ before bytes, prior <+: before ∧ m.grants before bytes = false

theorem TotalRefused.earlier {before : List Event} (failed : TotalRefused m before reason)
    (pre : prior <+: before) : TotalRefused m prior reason := by
  obtain ⟨rfl,xs,n,h,deny⟩ := failed
  exact ⟨rfl,xs,n,pre.trans h,deny⟩

theorem TotalRefused.growth {writes : List Event}
    (failure : GrowthStop m (prior ++ writes) reason) (paid : Passed m prior)
    (fits : Addressable m.bits writes) : TotalRefused m prior reason := by
  obtain ⟨rfl,before,n,after,split,denied⟩ := failure.denied paid fits
  exact ⟨rfl,_,n,List.prefix_append _ _,denied⟩

theorem total_chunk_room (width : m.bits = Usize.numBits) :
    65536 * 16 < 2 ^ (m.bits - 1) := by
  have large : 32 ≤ Usize.numBits := by
    rw [Usize.numBits, UScalarTy.Usize_numBits_eq]
    have := System.Platform.numBits_eq
    omega
  apply lt_of_lt_of_le (b := 2 ^ 31)
  · decide
  · exact Nat.pow_le_pow_right (by decide) (by omega)

theorem TotalRoom.index (room : TotalRoom host m c E W) (width : m.bits = Usize.numBits)
    (stop : Stopped W reason) : False := by
  have fits := room.fits
  rw [width] at fits
  exact (stopFor_of_stopped stop).2 fits

theorem TotalStop.refused (stop : TotalStop host m initial prior E W reason)
    (width : m.bits = Usize.numBits) (room : TotalRoom host m c E W) :
    TotalRefused m prior reason := by
  cases stop with
  | limit stopped => exact (room.index width stopped).elim
  | write history paid log fail =>
    obtain ⟨tail,rfl⟩ := history.extends_prefix
    have layout := log.layout ((machineWork_for c E).len.trans room.bound) room.buffers
      (lt_of_le_of_lt (by decide : 65536*8 ≤ 65536*16) (total_chunk_room width))
    apply TotalRefused.earlier _ (List.prefix_append prior tail)
    apply TotalRefused.growth _ paid layout
    obtain ⟨n,⟨rfl,failed⟩ | ⟨rfl,failed⟩⟩ := fail
    · exact ⟨n,failed⟩
    · exact ⟨n,failed⟩
  | @visit s before reason history paid fail =>
    obtain ⟨tail,rfl⟩ := history.extends_prefix
    have enough : VisitRoom host (m.after (prior ++ tail)) s c E W :=
      ⟨room.bound,room.fits,room.steps,room.frame⟩
    obtain ⟨rfl,before,n,denied⟩ := fail.refused width enough
    exact ⟨rfl,_,n,(List.prefix_append prior tail).trans (List.prefix_append _ before),denied⟩

end Lemma.Machine
