module
public import Proofs.Machine.BytesExactPower

/-! The dropped prefix need not be shorter than the input. The cursor starts
at the requested offset and the fresh output grows by one for each read. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.math.naturals

namespace Lemma.Machine.GlobalBytes

abbrev withoutBody (a : Natural) (z : RawCursor U32) := without_loop.body a z.1 z.2

def SuffixState (a : Natural) (n : Usize) (z : RawCursor U32) :=
  n.val ≤ z.2.val ∧ z.1.val.length = z.2.val - n.val ∧
    z.1.val ++ a.limbs.val.drop z.2.val = a.limbs.val.drop n.val

def WithoutPath (a : Natural) (n : Usize) (r : Natural) :=
  without a n = ok r ∧ LimbBytes.Space a.limbs ∧ ∃ raw,
    History (withoutBody a) (fun z _ => SuffixState a n z ∧ LimbBytes.Space z.1)
      (alloc.vec.Vec.new _,n) raw ∧ raw.val = a.limbs.val.drop n.val ∧
    raw.val.length = a.limbs.val.length - n.val ∧ LimbBytes.NormalSpace raw r

theorem withoutPath {a n r} (size : (a : Natural).limbs.val.length ≤ 65536)
    (call : without a n = ok r) : WithoutPath a n r := by
  have cap := size.trans (by decide : 65536 ≤ graphLimit)
  refine ⟨call,graphRoomOf cap (by decide),?_⟩
  unfold without at call
  obtain ⟨raw,run,norm⟩ := (bind_eq_ok ..).mp call
  have walk : History (withoutBody a) (fun z _ => SuffixState a n z ∧ LimbBytes.Space z.1)
      (alloc.vec.Vec.new _,n) raw ∧ raw.val = a.limbs.val.drop n.val := by
    refine historyOfCall (SuffixState a n) (fun v => v.val = a.limbs.val.drop n.val)
      run (by simp [SuffixState]) ?_
    rintro ⟨v,i⟩ state edge body
    obtain ⟨lo,len,eq⟩ := state
    dsimp only at lo len eq
    have le := congrArg List.length eq
    simp only [List.length_append,List.length_drop] at le
    refine ⟨⟨⟨lo,len,eq⟩,graphRoomOf (by dsimp only; omega) (by decide)⟩,?_⟩
    dsimp only [withoutBody,without_loop.body] at body
    split at body
    · have lt : i.val < a.limbs.val.length := by scalar_tac
      obtain ⟨x,get,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨y,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have step : j.val = i.val + 1 := by simpa using (usize_add_eq_ok.mp inc).2
      have read := QueryCanon.vec_index_eq_ok get
      rw [List.getElem?_eq_getElem lt,Option.some.injEq] at read
      dsimp only [SuffixState]
      rw [Replay.vec_push_ok_val push,step,List.length_append,List.length_singleton]
      refine ⟨by omega,by omega,?_⟩
      rw [← eq,List.append_assoc,List.drop_eq_getElem_cons lt,read]
      rfl
    · cases Result.ok_injective body
      have ge : a.limbs.val.length ≤ i.val := by scalar_tac
      simpa only [List.drop_eq_nil_of_le ge,List.append_nil] using eq
  have len : raw.val.length = a.limbs.val.length - n.val := by rw [walk.2,List.length_drop]
  exact ⟨raw,walk.1,walk.2,len,LimbBytes.normalSpace (by omega) norm⟩

end Lemma.Machine.GlobalBytes
