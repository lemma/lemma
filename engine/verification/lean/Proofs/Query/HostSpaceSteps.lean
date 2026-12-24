module
public import Proofs.Query.HostSpaceArrays
public import Proofs.Bounds.ProgramSpace
public import Proofs.Apply.Depth

@[expose] public section

open Aeneas Aeneas.Std Lemma.Link Lemma.Proofs

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval Lemma.Size QueryDepthW TS Family
open Lemma.Machine (maxOf le_maxOf)

variable {w : Late.World} {A : Annotations} {π : Place}

/-- An application can write one path component per enclosing binder.
    Each such binder comes from a distinct enclosing expression. -/
noncomputable def dependencyWidth (P : Program) :=
  P.mostParts + {x | P.HasExpr x}.ncard

theorem dependency_width (good : Late.GoodP w A π) :
    max (shapeCost π) π.expr.parts.length ≤ dependencyWidth w.ctx.prog := by
  obtain ⟨d,Γ,a,occ,frame⟩ := good_placeTyW good
  obtain ⟨scope,enclosing,depth⟩ := (occ_depth occ).1
  have count : scope.card ≤ {x | w.ctx.prog.HasExpr x}.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun x hx => (enclosing x hx).1) (Works.exprs_finite _)
  have length := (frameW_inv frame).2.2.2
  have positions : π.frame.positions.length = π.frame.bound.length := by simp [Frame.positions]
  have parts := Program.parts_le (Works.good_hasExpr good.1)
  unfold dependencyWidth
  refine max_le ?_ (parts.trans (Nat.le_add_right ..))
  unfold shapeCost
  split
  · rename_i eq
    rw [eq] at parts
    simp only [Expr.parts,List.length_map] at parts
    omega
  · rename_i eq
    rw [eq] at parts
    simp only [Expr.parts,List.length_map] at parts
    omega
  · exact Nat.zero_le _

theorem dependency_step {work : Nat} (good : Late.GoodP w A π)
    (wide : dependencyWidth w.ctx.prog ≤ work) :
    byteLimit (exprPayload π.expr) (max (shapeCost π) π.expr.parts.length) work ≤
      programStepBytes w.ctx.prog work := by
  have payload : exprPayload π.expr ≤ programPayload w.ctx.prog :=
    le_max_of_le_right (le_csSup ((Works.exprs_finite w.ctx.prog).image _).bddAbove
      (Set.mem_image_of_mem _ (Works.good_hasExpr good.1)))
  have width := (dependency_width good).trans wide
  unfold programStepBytes byteLimit
  omega

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {b : DependencyMachine host m live} {a : DependencyAbi}
    {bound P : Nat} {c : Ctx}

open DependencyVectors

def DependencyVectors.paths (v : DependencyVectors b a) (room : Room m a bound)
    (index : c.requestIndex ≤ bound) (plan : planWork c.prog c.ann ≤ bound)
    (width : dependencyWidth c.prog ≤ bound) (places : P ≤ bound)
    (space : programStepBytes c.prog bound < 2 ^ (m.bits - 1)) :
    PathStorage host m live (wide c) c.ann bound P := by
  refine ⟨b.width,b.strict,b.steps,room.cells,room.items,index,plan,?_,?_⟩
  · intro π o _ _ good _
    refine stepBytes_sufficient ?_
    simpa [stepBytes,entryWidth,entryPayload,maxOf] using
      lt_of_le_of_lt (dependency_step good width) space
  · have size := b.strict.merge.wordSize
    have large := room.cells
    refine ⟨a.dense,b.strict.word,v.entries.slots,b.strict.merge.slots,v.entries.fresh,
      lt_of_le_of_lt (Nat.mul_le_mul_left _ size) room.start,
      room.fit (by omega) (le_maxOf (by simp [DependencyAbi.strides])),?_⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ size) (by omega)

end Lemma.Ir.Execution
