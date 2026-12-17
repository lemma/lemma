module
public import Proofs.Machine.BytesRawGather

/-! A true condition is pushed before its body is looked up. A miss there
discards one more read than is visible at the head of the iteration. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs

namespace Lemma.Machine.GlobalBytes

abbrev rawChoiceBody (h : eval.heap.Heap) (m : eval.outcome.Memo) (p : eval.outcome.Place)
    (d : Usize) (bs : Slice ir.program.Branch) (z : RawCursor eval.outcome.Place) :=
  eval.steps.step_choose_loop.body h m p d bs true z.1 z.2

def ChoiceWrites (m : eval.outcome.Memo) (p : eval.outcome.Place) (d : Usize)
    (bs : Slice ir.program.Branch) (z : RawCursor eval.outcome.Place)
    (r : ControlFlow (RawCursor eval.outcome.Place) eval.outcome.Stepped) :=
  z.1.val.length + z.2.val = bs.val.length ∧ GraphRoom z.1.val.length placeBytes ∧
  match r with
  | .cont y => ∃ b, bs.val[y.2.val]? = some b ∧ z.1.push {p with expr := b.condition} = ok y.1
  | .done (.Done reads _) => reads.val.length ≤ bs.val.length + 1 ∧ GraphRoom reads.val.length placeBytes
  | .done (.Need q _) => eval.reads.get m q = ok none ∧
    ((z.2.val = 0 ∧ q = {p with expr := d}) ∨
      ∃ b, bs.val[z.2.val-1]? = some b ∧
        (q = {p with expr := b.condition} ∨ ∃ v, q = {p with expr := b.value} ∧
          z.1.push {p with expr := b.condition} = ok v ∧ GraphRoom v.val.length placeBytes))

def ChooseRaw (h : eval.heap.Heap) (m : eval.outcome.Memo) (p : eval.outcome.Place)
    (d : Usize) (bs : Slice ir.program.Branch) (s : eval.outcome.Stepped) :=
  History (rawChoiceBody h m p d bs) (ChoiceWrites m p d bs) (alloc.vec.Vec.new _,bs.len) s

theorem chooseRaw {h m p d bs s} (size : (bs : Slice ir.program.Branch).val.length ≤ 2^28)
    (call : eval.steps.step_choose h m p d bs true = ok s) : ChooseRaw h m p d bs s := by
  refine (historyOfCall (fun z : RawCursor eval.outcome.Place =>
    z.1.val.length + z.2.val = bs.val.length) (fun _ => True) (work := ChoiceWrites m p d bs)
    call (by simp) ?_).1
  rintro ⟨v,i⟩ len r body
  dsimp only at len
  refine ⟨⟨len,rawRoom (by dsimp only; omega) (by decide),?_⟩,?_⟩
    <;> simp only [eval.steps.step_choose_loop.body, ite_true] at body
  all_goals
    split at body
    · obtain ⟨j,sub,body⟩ := (bind_eq_ok ..).mp body
      have dec : j.val = i.val - 1 := by simpa using (usize_sub_eq_ok.mp sub).2
      have pos : 0 < i.val := by scalar_tac
      obtain ⟨b,slot,body⟩ := (bind_eq_ok ..).mp body
      have pick := QueryCanon.slice_index_eq_ok slot
      obtain ⟨o,get,body⟩ := (bind_eq_ok ..).mp body
      cases o with
      | none =>
        cases Result.ok_injective body
        first | trivial | exact ⟨get,.inr ⟨b,dec ▸ pick,.inl rfl⟩⟩
      | some o =>
        obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
        have firstLen : w.val.length = v.val.length + 1 := by simp [Replay.vec_push_ok_val push]
        obtain ⟨yes,-,body⟩ := (bind_eq_ok ..).mp body
        split at body
        · obtain ⟨val,read,body⟩ := (bind_eq_ok ..).mp body
          cases val with
          | none =>
            cases Result.ok_injective body
            first | trivial | exact ⟨read,.inr ⟨b,dec ▸ pick,.inr
              ⟨w,rfl,push,rawRoom (by omega) (by decide)⟩⟩⟩
          | some val =>
            obtain ⟨y,put,body⟩ := (bind_eq_ok ..).mp body
            cases Result.ok_injective body
            have lastLen : y.val.length = w.val.length + 1 := by simp [Replay.vec_push_ok_val put]
            first | trivial | exact ⟨by omega,rawRoom (by omega) (by decide)⟩
        · obtain ⟨no,-,body⟩ := (bind_eq_ok ..).mp body
          split at body
          · cases Result.ok_injective body
            first | exact ⟨b,pick,push⟩ | dsimp only; omega
          · cases o with
            | Val => exact (fail_not_ok body).elim
            | Violation =>
              cases Result.ok_injective body
              first | trivial | exact ⟨by omega,rawRoom (by omega) (by decide)⟩
    · have zero : i.val = 0 := by scalar_tac
      obtain ⟨o,get,body⟩ := (bind_eq_ok ..).mp body
      cases o with
      | none =>
        cases Result.ok_injective body
        first | trivial | exact ⟨get,.inl ⟨zero,rfl⟩⟩
      | some o =>
        obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
        cases Result.ok_injective body
        have lastLen : w.val.length = v.val.length + 1 := by simp [Replay.vec_push_ok_val push]
        first | trivial | exact ⟨by omega,rawRoom (by omega) (by decide)⟩

end Lemma.Machine.GlobalBytes
