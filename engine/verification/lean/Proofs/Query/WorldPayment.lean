module
public import Proofs.Query.PlaceWrites
public import Proofs.Memo.Denial

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval

variable {M α β E : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}

/-- The output includes the state consumed by the ordinary operation.
    A denied write may leave a partially updated world, which is discarded. -/
def WorldEnded (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (failure : storage.Stop → E) (direct : Result (core.result.Result α E × β))
    (result : core.result.Result α E × β × M) : Prop :=
  ∃ writes, Addressable m.bits writes ∧
    ((live result.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
      direct = ok (result.1,result.2.1)) ∨
    ∃ reason, result.1 = .Err (failure reason) ∧ GrowthStop m (prior ++ writes) reason ∧
      reason = .Refused ∧ ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
        m.grants (prior ++ before) bytes = false)

variable {failure : storage.Stop → E} {direct : Result (core.result.Result α E × β)}
    {r : core.result.Result α E × β × M} {writes : List Event}

theorem WorldEnded.granted (fits : Addressable m.bits writes)
    (active : live r.2.2 (prior ++ writes)) (pass : Passed m (prior ++ writes))
    (same : direct = ok (r.1,r.2.1)) :
    WorldEnded m live prior failure direct r :=
  ⟨_,fits,.inl ⟨active,pass,same⟩⟩

theorem WorldEnded.stopped (paid : Passed m prior) (fits : Addressable m.bits writes)
    {reason : storage.Stop} (stop : GrowthStop m (prior ++ writes) reason)
    (result : r.1 = .Err (failure reason)) :
    WorldEnded m live prior failure direct r :=
  ⟨_,fits,.inr ⟨reason,result,stop,stop.denied paid fits⟩⟩

theorem WorldEnded.prepend (run : WorldEnded m live (prior ++ writes) failure direct r)
    (fits : Addressable m.bits writes) (paid : Passed m prior) :
    WorldEnded m live prior failure direct r := by
  obtain ⟨more,space,answer⟩ := run
  rw [List.append_assoc] at answer
  rcases answer with ⟨here,pass,same⟩ | ⟨reason,result,stop,_⟩
  · exact .granted (fits.append space) here pass same
  · exact .stopped paid (fits.append space) stop result

/-- Each slot family may have a different capacity, even when the lengths agree. -/
structure RecordHost (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (word entry place flag record row : Usize) where
  width : m.bits = Usize.numBits
  merge : MergeHost host m live word entry
  places : SlotsAt outcome.Place host m live place
  flags : SlotsAt Bool host m live flag
  records : SlotsAt query.table.Record host m live record
  asked : SlotsAt (alloc.vec.Vec outcome.Place) host m live row

structure RecordLayout (m : Machine) (place flag record row : Usize) (bound : Nat) : Prop where
  room : bound + 2 ≤ Usize.max
  cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)
  start : 16 * 8 < 2 ^ (m.bits - 1)
  places : bound * place.val < 2 ^ (m.bits - 1)
  flags : bound * flag.val < 2 ^ (m.bits - 1)
  records : bound * record.val < 2 ^ (m.bits - 1)
  asked : bound * row.val < 2 ^ (m.bits - 1)

/-- A vector shorter than its slot budget either appends or stops before
    changing the vector. The actual capacity determines the request. -/
theorem SlotsAt.write_bounded {T : Type} {stride : Usize} (slots : SlotsAt T host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {v : alloc.vec.Vec T} (x : T) (small : v.val.length < bound)
    (room : bound + 2 ≤ Usize.max) (bytes : bound * stride.val < 2 ^ (m.bits - 1)) :
    ∃ xs, Addressable m.bits xs ∧ ∃ next,
      (∃ dst, plan.typing.Slot.Blanket.store host state v x = ok (.Ok (),next,dst) ∧
        v.push x = ok dst ∧ live next (prior ++ xs) ∧ Passed m (prior ++ xs)) ∨
      ∃ reason, plan.typing.Slot.Blanket.store host state v x = ok (.Err reason,next,v) ∧
        GrowthStop m (prior ++ xs) reason := by
  obtain ⟨g,next,outcome⟩ := slots.write width here paid (v := v) x (by omega)
  exact ⟨_,g.push_layout (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ small) bytes),next,outcome⟩

end Lemma.Ir.Execution
