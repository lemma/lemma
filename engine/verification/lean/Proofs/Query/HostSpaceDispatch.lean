module
public import Proofs.Query.HostSpaceSteps

@[expose] public section

open Aeneas Aeneas.Std Lemma.Link Lemma.Proofs

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval Lemma.Size QueryDepthW TS Family
open Lemma.Machine (maxOf le_maxOf)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {b : DependencyMachine host m live} {a : DependencyAbi}
    {bound P N L U : Nat} {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}

/-- The maximum is taken once over the original world's places. Later
    tables can reduce that set, even when a place changes its answer. -/
noncomputable def dependencyUnits (w₀ : World) (A : Annotations) (S : Start)
    (bound N L : Nat) : Nat :=
  max (planWork w₀.ctx.prog w₀.ctx.ann) (max w₀.ctx.requestIndex
    (max (L * (w₀.ctx.prog.maxKey + 1))
      (bound / 6 + N + sSup (suppliedCost w₀.ctx '' {π | MadeP w₀ A S π}))))

def dependencyScratch (bound U : Nat) := 12 * U + 6 * bound + 18

theorem dependency_units (seen : Seen w w₀ A S)
    (finite : {ρ | MadeP w₀ A S ρ}.Finite) :
    searchUnits w A S (bound / 6) N L ≤ dependencyUnits w₀ A S bound N L := by
  unfold searchUnits dependencyUnits
  rw [← seen.ctx]
  refine max_le_max le_rfl (max_le_max le_rfl (max_le_max le_rfl (Nat.add_le_add_left ?_ _)))
  refine csSup_le' ?_
  rintro _ ⟨π,made,rfl⟩
  exact le_csSup (finite.image _).bddAbove (Set.mem_image_of_mem _ (seen.made made))

theorem dependency_local (v : DependencyVectors b a)
    (room : ArraySpace m (dependencyScratch bound U) (maxOf a.strides))
    (width : dependencyWidth w.ctx.prog ≤ U)
    (space : programStepBytes w.ctx.prog U < 2 ^ (m.bits - 1)) :
    sSup ((fun π : Place =>
      max (byteLimit (exprPayload π.expr) (max (shapeCost π) π.expr.parts.length) U)
        (2 * U * (v.dispatch π).strict.place.val)) '' {π | Late.MadeP w A S π}) <
      2 ^ (m.bits - 1) := by
  have large := room.cells
  unfold dependencyScratch at large
  have size := b.strict.placeSize
  refine lt_of_le_of_lt (b := max (programStepBytes w.ctx.prog U) (2 * U * 16))
    (csSup_le' ?_) (max_lt space (by omega))
  rintro _ ⟨π,made,rfl⟩
  exact max_le_max (dependency_step made.1 width) (Nat.mul_le_mul_left _ size)

set_option maxHeartbeats 800000 in
theorem DependencyVectors.dispatch_space (v : DependencyVectors b a)
    (room : ArraySpace m (dependencyScratch bound U) (maxOf a.strides))
    (width : dependencyWidth w.ctx.prog ≤ U)
    (space : programStepBytes w.ctx.prog U < 2 ^ (m.bits - 1))
    (count : P ≤ bound) (key : w.ctx.prog.maxKey ≤ bound)
    (runs : N ≤ U) (rows : L ≤ U) :
    dispatchBytes v.lists v.dispatch w A S (bound / 6) (P + 1 + bound / 6) N L U
      (dependencyScratch bound U) < 2 ^ (m.bits - 1) := by
  let scratch := dependencyScratch bound U
  have big : scratch = 12 * U + 6 * bound + 18 := rfl
  have cell : (scratch + 4) * 96 < 2 ^ (m.bits - 1) := room.cells
  have items : max 65536 (scratch + 1) * 16 < 2 ^ (m.bits - 1) := room.items
  have slot : ∀ {n k}, n ≤ scratch + 4 → k ≤ 96 → n * k < 2 ^ (m.bits - 1) :=
    fun h hk => lt_of_le_of_lt (Nat.mul_le_mul h hk) cell
  have native : ∀ {n k}, n ≤ scratch + 4 → k ∈ a.strides → n * k < 2 ^ (m.bits - 1) :=
    fun h hk => room.fit h (le_maxOf hk)
  simp only [dispatchBytes,max_lt_iff]
  refine ⟨dependency_local v room width space,cell,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (max_le_max le_rfl (Nat.le_succ scratch))) items
  · exact slot (by change scratch ≤ scratch + 4; omega) (b.strict.placeSize.trans (by decide))
  · exact slot (by omega) (b.strict.valueSize.trans (by decide))
  · exact native (by omega) (by simp [DependencyAbi.strides])
  · exact slot (by omega) (b.strict.merge.wordSize.trans (by decide))
  · exact native (by change max scratch _ ≤ scratch + 4; omega) (by simp [lists,DependencyAbi.strides])
  · exact slot (by omega) (b.strict.collect.itemSize.trans (by decide))
  · exact slot (by omega) (by simp [lists])
  · exact native (by omega) (by simp [lists,DependencyAbi.strides])

end Lemma.Ir.Execution
