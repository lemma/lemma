module
public import Proofs.Query.HostSpaceRounds
public import Proofs.Query.HostSpaceMeasure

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

    {g : GraphAbi} {s : InferenceLayout}

/-- Largest buffer allowance over both the search and graph production.
    The number of writes does not multiply this per-allocation bound. -/
noncomputable def queryStorageBytes (a : DependencyAbi) (g : GraphAbi) (c : Ctx) (π : Place)
    (retained : Nat := 0) : Nat :=
  let w := c.widening c.ann
  let S := π.frame.start
  let bound := dependencySlots w c.ann S (querySlots c π retained)
  max (dependencyBytes a w c.ann S bound) (graphBytes g bound)

set_option maxHeartbeats 1500000 in
theorem DependencyVectors.query_after_total (v : DependencyVectors b a)
    (h : GraphVectors b g) (p : MeasureVectors b g s) (native : s.Native)
    (hin : QueryInputs ctx heap c memo es pi π)
    (cells : heap.cells.val.length ≤ totalWork c + retained)
    (space : queryStorageBytes a g c π retained < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    eval.query.try_query host ctx heap memo pi state ⦃ r =>
      ∃ writes, Addressable m.bits writes ∧
        ((live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        ∃ keys, r.1 = .Ok keys ∧ QueryGood c π keys) ∨
       (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused ∧
        ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
          m.grants (prior ++ before) bytes = false)) ⦄ := by
  let w₀ := c.widening c.ann
  let S := π.frame.start
  let bound := dependencySlots w₀ c.ann S (querySlots c π retained)
  change max (dependencyBytes a w₀ c.ann S bound) (graphBytes g bound) < 2 ^ (m.bits - 1) at space
  obtain ⟨steps,graph⟩ := max_lt_iff.mp space
  have room := dependency_room b.width steps
  have arrays := GraphVectors.room b graph
  have budget : querySlots c π retained ≤ bound := le_max_left ..
  have work : 64 * (totalWork c + retained + queryCost c π) < 2 ^ Usize.numBits := by
    have := room.index.1
    simp only [querySlots,max_le_iff] at budget
    omega
  let buffers : WideningStorage host m live c S b.strict.word b.strict.entry b.strict.place
      1#usize a.record a.row a.rep bound :=
    v.rounds (c := c) (w₀ := w₀) (root := querySlots c π retained)
      rfl (seen_wide wide_table) (countable_wide hin.setup π.frame) le_rfl steps
  obtain ⟨i,hi,coeff⟩ := p.coefficients
  obtain ⟨u,hu,pivots⟩ := p.pivots
  have fits : ∀ k ∈ a.strides, bound * k < 2 ^ (m.bits - 1) :=
    fun _ h => room.fit (by omega) (le_maxOf h)
  have writes : ∀ k ∈ g.strides, bound * k < 2 ^ (m.bits - 1) :=
    fun _ h => arrays.fit (by omega) (le_maxOf h)
  exact (h.closure v arrays room).query_after_total (h.buffers v arrays)
    v.ways.slots (room.one (le_maxOf (by simp [DependencyAbi.strides]))) v.entries.fresh
    v.keys.slots (fits _ (by simp [DependencyAbi.strides])) b.strict.places hin buffers
    v.links.slots (fits _ (by simp [DependencyAbi.strides])) v.walk (walkLayout b room)
    h.sets.slots h.edges.slots (writes _ (by simp [GraphAbi.strides]))
    (writes _ (by simp [GraphAbi.strides])) (h.sites v) (GraphVectors.candidates v arrays)
    (p.observed h) native p.terms.fresh b.columns (p.row.symm ▸ p.headers.fresh)
    coeff.fresh hi b.strict.magnitudes.fresh pivots.fresh hu cells work budget active paid

end Lemma.Ir.Execution
