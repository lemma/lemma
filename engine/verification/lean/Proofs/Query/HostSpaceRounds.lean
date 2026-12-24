module
public import Proofs.Query.HostSpaceDispatch

@[expose] public section

open Aeneas Aeneas.Std Lemma.Link Lemma.Proofs

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval Lemma.Size QueryDepthW TS Family
open Lemma.Machine (maxOf le_maxOf)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {b : DependencyMachine host m live} {a : DependencyAbi}
    {bound width P N L U : Nat} {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}
    {c : Ctx}

noncomputable def dependencySlots (w₀ : World) (A : Annotations) (S : Start) (root : Nat) :=
  let c := w₀.ctx
  max root (max (w₀.places A S) (max (planWork c.prog c.ann)
    (max c.requestIndex (max (dependencyWidth c.prog)
      (max c.prog.maxKey (w₀.width A S * (c.prog.maxKey + 1)))))))

noncomputable def dispatchUnits (w₀ : World) (A : Annotations) (S : Start) (bound : Nat) :=
  max (dependencyWidth w₀.ctx.prog)
    (dependencyUnits w₀ A S bound (w₀.runs A S) (w₀.listLen A S))

/-- The path cache and the search use different temporary storage.
    All rounds can reuse the same bound on an individual allocation. -/
noncomputable def dependencyBytes (a : DependencyAbi) (w₀ : World) (A : Annotations)
    (S : Start) (bound : Nat) :=
  let U := dispatchUnits w₀ A S bound
  max ((dependencyScratch bound U + 4) * maxOf a.strides)
    (max (programStepBytes w₀.ctx.prog bound) (programStepBytes w₀.ctx.prog U))

theorem dependency_room (bits : m.bits = Usize.numBits)
    (fit : dependencyBytes a w₀ A S bound < 2 ^ (m.bits - 1)) :
    DependencyVectors.Room m a bound := by
  refine ⟨bits,le_maxOf (by simp [DependencyAbi.strides]),?_⟩
  apply lt_of_le_of_lt _ (max_lt_iff.mp fit).1
  exact Nat.mul_le_mul_right _ (by unfold dependencyScratch; omega)

namespace DependencyVectors

def buffers (v : DependencyVectors b a) (r : Room m a bound)
    (index : c.requestIndex ≤ bound) (plan : planWork c.prog c.ann ≤ bound)
    (maxWidth : dependencyWidth c.prog ≤ bound) (places : P ≤ bound)
    (space : programStepBytes c.prog bound < 2 ^ (m.bits - 1))
    (weight : width * (c.prog.maxKey + 1) ≤ bound) :
    RoundBuffers host m live w c b.strict.word b.strict.entry b.strict.place 1#usize
      a.record a.row a.rep P width bound :=
  ⟨a.reach,a.pair,a.way,a.lane,a.factor,b.strict.cell,b.strict.word,b.strict.header,b.strict.stride,
    b.strict.value,a.dense,b.strict.value,bound,
    v.walk,walkLayout b r,v.walks.slots,a.laneSize,v.factors.slots,a.factorSize,
    r.fit (by omega) r.base,(fun _ => v.paths r index plan maxWidth places space),
    (fun _ => weight),b.strict.collect,v.retry,v.lists,v.dispatch,(fun _ => b.strict.places),
    r.fit (by omega) (le_maxOf (by simp [DependencyAbi.strides])),b.strict.outcomes,
    r.supply,plan,r.fit (by omega) (le_maxOf (by simp [DependencyAbi.strides]))⟩

set_option maxHeartbeats 900000 in
noncomputable def rounds (v : DependencyVectors b a)
    (ctx : w₀.ctx = c) (seen : Seen w w₀ c.ann S)
    (count : Countable w₀ c.ann S)
    {root : Nat} (slots : dependencySlots w₀ c.ann S root ≤ bound)
    (fit : dependencyBytes a w₀ c.ann S bound < 2 ^ (m.bits - 1)) :
    RoundStorage host m live w c S b.strict.word b.strict.entry b.strict.place 1#usize
      a.record a.row a.rep (w₀.places c.ann S) (w₀.runs c.ann S) (w₀.width c.ann S)
      (w₀.listLen c.ann S) bound := by
  have room := dependency_room b.width fit
  simp only [dependencySlots,ctx,max_le_iff] at slots
  obtain ⟨_,places,plan,index,wide,key,weight⟩ := slots
  let U := dispatchUnits w₀ c.ann S bound
  let scratch := dependencyScratch bound U
  have charge : (scratch + 4) * maxOf a.strides < 2 ^ (m.bits - 1) := (max_lt_iff.mp fit).1
  have tmp : ArraySpace m scratch (maxOf a.strides) := ⟨b.width,room.base,charge⟩
  have path := (max_lt_iff.mp (max_lt_iff.mp fit).2).1
  have search : programStepBytes w₀.ctx.prog U < 2 ^ (m.bits - 1) :=
    (max_lt_iff.mp (max_lt_iff.mp fit).2).2
  rw [ctx] at path
  rw [seen.ctx] at search
  refine ⟨v.buffers room index plan wide places path weight,U,scratch,?_,le_rfl⟩
  intro π made
  have finite := (bounds count).places.1
  have cap : dependencyWidth w.ctx.prog ≤ U := by rw [← seen.ctx]; exact le_max_left ..
  have limits : w₀.runs c.ann S ≤ U ∧ w₀.listLen c.ann S ≤ U := by
    have mul := Nat.le_mul_of_pos_right (w₀.listLen c.ann S)
      (show 0 < w₀.ctx.prog.maxKey + 1 by omega)
    unfold U dispatchUnits dependencyUnits
    omega
  have hkey : w.ctx.prog.maxKey ≤ bound := by rwa [← seen.ctx,ctx]
  exact dispatchBytes_sufficient (finite.subset fun _ h => seen.made h)
    ((dependency_units seen finite).trans (le_max_right ..))
    (v.dispatch_space tmp cap search places hkey limits.1 limits.2)
    (by unfold scratch dependencyScratch; omega) (by have := tmp.index.2.2.2; omega) made

end DependencyVectors
end Lemma.Ir.Execution
