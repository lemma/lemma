module
public import Proofs.Query.RequiredAfterTotal
public import Proofs.Query.HostSpaceRounds

@[expose] public section

open Aeneas Aeneas.Std WP Lemma.Link Lemma.Proofs

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval Lemma.Size QueryContract RoomUnit Lemma.Link.HeapSpec
open QueryDepthW QueryDepthW.Rank QueryDepthW.Family WorldEnsure RequiredLoop
open Lemma.Machine (maxOf le_maxOf)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {b : DependencyMachine host m live} {a : DependencyAbi}
    {state : M} {prior : List Event} {c : Ctx} {π : Place} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {memo : outcome.Memo} {es : List Entry} {pi : outcome.Place}
    {retained : Nat}

/-- A bound on the largest individual mandatory-key buffer, including retries. -/
noncomputable def requiredStorageBytes (a : DependencyAbi) (c : Ctx) (π : Place)
    (retained : Nat := 0) : Nat :=
  let w := c.possible c.ann
  let S := π.frame.start
  dependencyBytes a w c.ann S (dependencySlots w c.ann S (requiredSlots c π retained))

set_option maxHeartbeats 1500000 in
theorem DependencyVectors.required_after_total (v : DependencyVectors b a)
    (headers : FreshHost (alloc.vec.Vec Usize) host m live b.strict.header)
    (hin : QueryInputs ctx heap c memo es pi π)
    (cells : heap.cells.val.length ≤ totalWork c + retained)
    (space : requiredStorageBytes a c π retained < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    eval.query.try_required host ctx heap memo pi state ⦃ r =>
      ∃ writes, Addressable m.bits writes ∧
        ((live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        ∃ keys, r.1 = .Ok keys ∧ RequiredGood c π r.2.1 keys) ∨
       (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused ∧
        ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
          m.grants (prior ++ before) bytes = false)) ⦄ := by
  let w₀ := c.possible c.ann
  let S := π.frame.start
  let bound := dependencySlots w₀ c.ann S (requiredSlots c π retained)
  change dependencyBytes a w₀ c.ann S bound < 2 ^ (m.bits - 1) at space
  have room := dependency_room b.width space
  have budget : requiredSlots c π retained ≤ bound := le_max_left ..
  have work : 64 * (totalWork c + retained + requiredCost c π) < 2 ^ Usize.numBits := by
    have := room.index.1
    unfold requiredSlots at budget
    omega
  have count : Countable w₀ c.ann S := by
    apply countable_possible hin.setup (Φ₀ := π.frame)
    obtain ⟨e,mem,pos⟩ := hin.entry
    rw [← pos]
    exact Works.entries_hold hin.setup hin.total e mem
  have buffers : AcceptingStorage host m live c S b.strict.word b.strict.entry b.strict.place
      1#usize a.record a.row a.rep bound := by
    intro w stage seen
    exact v.rounds (c := RequiredLoop.bare c) (w₀ := w₀) (root := requiredSlots c π retained)
      rfl seen count le_rfl space
  exact (v.requiredHost room).required_after_total b.strict (walkLayout b room).items b.strict.places
    v.ways.slots (room.one (le_maxOf (by simp [DependencyAbi.strides]))) v.entries.fresh hin buffers
    v.links.slots (room.fit (by omega) (le_maxOf (by simp [DependencyAbi.strides])))
    v.flags.fresh headers cells work budget active paid

end Lemma.Ir.Execution
