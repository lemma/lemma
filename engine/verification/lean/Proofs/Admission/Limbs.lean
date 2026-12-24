module
public import Proofs.Admission.Numbers
public import Proofs.Reasons.BinderHost
public import Proofs.ExecutionInputPath

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.Admission
open HeapSpec

variable {M : Type} {host : eval.storage.Storage M} {start finish : M}

/-- The fresh limb buffers used by the gcd have four-byte elements. The
allocator can refuse at any point in its current allocation history. -/
def LimbHost (host : eval.storage.Storage M) : Prop :=
  ∀ s : M, ∃ m live prior, FreshHost U32 host m live 4#usize ∧
    m.bits = Usize.numBits ∧ live s prior ∧ Passed m prior

theorem copied_room (law : LimbHost host) {a x : math.naturals.Natural}
    (call : math.naturals.try_copy (plan.premises.TableBuffer.Blanket U32 host) start
      (alloc.vec.Vec.deref a.limbs) = ok (.Ok x,finish)) :
    a.limbs.val.length + 1 < Usize.max := by
  obtain ⟨m,live,prior,physical,width,here,passed⟩ := law start
  let count := Slice.len (alloc.vec.Vec.deref a.limbs)
  have size : count.val = a.limbs.val.length := by simp [count]
  obtain ⟨t,yes | no⟩ := CopyTrace.checked_fresh physical width ⟨here,passed⟩ count
  · obtain ⟨_,_,later⟩ := yes
    by_cases zero : count.val = 0
    · scalar_tac
    have fits := Passed.layout later (n := count.val * (4#usize : Usize).val)
      (by simp [freshEvents,zero])
    have lim : Usize.max = 2 ^ m.bits - 1 := by simp [width,Usize.max,Usize.numBits]
    have bits : m.bits = 32 ∨ m.bits = 64 := by
      rw [width,Usize.numBits,UScalarTy.Usize_numBits_eq]
      exact System.Platform.numBits_eq
    change count.val * 4 < 2 ^ (m.bits - 1) at fits
    rcases bits with eq | eq <;> rw [eq] at fits lim <;> omega
  · obtain ⟨reason,denied,_⟩ := no
    simp only [math.naturals.try_copy] at call
    unfold count at denied
    change plan.premises.TableBuffer.Blanket.fresh U32 host start (Slice.len (alloc.vec.Vec.deref a.limbs)) = _ at denied
    rw [denied] at call
    simp [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,ok.injEq] at call

theorem gcd_coprime (law : LimbHost host) {a b r : math.naturals.Natural}
    (ha : Natural.Wf a) (hb : Natural.Wf b)
    (call : math.naturals.try_gcd (plan.premises.TableBuffer.Blanket U32 host) start a b =
      ok (.Ok r,finish)) (test : math.naturals.is_one r = ok true) :
    Nat.Coprime (Natural.value a) (Natural.value b) := by
  have copies := call
  unfold math.naturals.try_gcd at copies
  obtain ⟨⟨x,mid⟩,first,rest⟩ := (bind_eq_ok ..).mp copies
  cases x with
  | Err =>
    simp [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,ok.injEq] at rest
  | Ok x =>
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at rest
    obtain ⟨⟨y,next⟩,second,last⟩ := (bind_eq_ok ..).mp rest
    cases y with
    | Err =>
      simp [uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,ok.injEq] at last
    | Ok y =>
      obtain ⟨g,events,wf,value,_,run⟩ :=
        gcd_checked ha hb (copied_room law first) (copied_room law second)
      obtain ⟨m,live,prior,physical,width,here,passed⟩ := law start
      have fresh : (CopyTrace.checked m live).Fresh (plan.premises.TableBuffer.Blanket U32 host) 4 := CopyTrace.checked_fresh physical width
      obtain ⟨state,ok | stop⟩ := run fresh (show (CopyTrace.checked m live).live start prior from ⟨here,passed⟩)
      · have result := ok.1
        cases ok_injective (call.symm.trans result)
        have one := is_one_spec wf
        rw [test,spec_ok,value] at one
        exact one.mp rfl
      · obtain ⟨reason,denied,_⟩ := stop
        cases ok_injective (call.symm.trans denied)

end Lemma.Link.Admission
