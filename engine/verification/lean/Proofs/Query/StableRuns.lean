module
public import Proofs.Query.SizeRun
public import Proofs.Query.StableStep

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Classical

variable {w₀ : World} {A : Annotations} {S : Start}
    {P I N W L K : Nat} {C : Caps}

/-- Cost of rerunning each rule for its additional operands. The same
per-rule allowance applies on every restart, including after suspension. -/
noncomputable def retryCost (w₀ : World) (A : Annotations) (S : Start)
    (C : Caps) (e P N : Nat) : Nat :=
  ∑ᶠ π ∈ {π | MadeP w₀ A S π}, (w₀.asked A S π).ncard *
    runLen { C with insts := askedInstances w₀ A S π } e P N

/-- Compared with the uniform retry term of roundAdds, every unused instance
saves one pending place and the excess in the abstract step allowance. -/
theorem retryCost_excess (B : Bounds w₀ A S P I N W L K)
    (caps : CapsOf C P I (w₀.forms A S) L (w₀.elems A S)) (e : Nat) :
    w₀.asks A S * runLen C e P N = retryCost w₀ A S C e P N +
      ∑ᶠ π ∈ {π | MadeP w₀ A S π}, (w₀.asked A S π).ncard *
        ((C.insts - askedInstances w₀ A S π) * (2 + 7 * C.len * C.keys)) := by
  unfold World.asks retryCost
  rw [finsum_mem_eq_finite_toFinset_sum _ B.places.1,
    finsum_mem_eq_finite_toFinset_sum _ B.places.1,
    finsum_mem_eq_finite_toFinset_sum _ B.places.1,
    Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hi := (askedInstances_le B π).trans caps.insts.le
  rw [← Nat.mul_add]
  congr 1
  unfold runLen
  rw [astepLen_excess C e P N _ hi]
  dsimp only
  generalize askedInstances w₀ A S π = i at *
  generalize C.insts = j at *
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left]
  ring

/-- A distribution of actual restarts over rules is bounded by the sum of
their individual costs. Zero visits to a rule incur zero charge. -/
theorem retryCost_bound (B : Bounds w₀ A S P I N W L K)
    (C : Caps) (e : Nat) (visits : Place → Nat)
    (counts : ∀ π, MadeP w₀ A S π → visits π ≤ (w₀.asked A S π).ncard) :
    (∑ᶠ π ∈ {π | MadeP w₀ A S π}, visits π *
      runLen { C with insts := askedInstances w₀ A S π } e P N) ≤ retryCost w₀ A S C e P N := by
  unfold retryCost
  rw [finsum_mem_eq_finite_toFinset_sum _ B.places.1,
    finsum_mem_eq_finite_toFinset_sum _ B.places.1]
  exact Finset.sum_le_sum fun π hπ =>
    Nat.mul_le_mul_right _ (counts π (B.places.1.mem_toFinset.mp hπ))

/-- For the result of run_astep_size or astep_size the additional storage
after the first run fits the unpaid share of this rule. Prior asks remain
paid, even if a later call suspends or reports an index limit. -/
theorem Ran.retry_storage {ctx : eval.context.Ctx} {wd wd' : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {π : Place} {id k e : Nat} {T : Type}
    {r : core.result.Result T eval.query.table.Halt}
    (run : Ran C ctx (w₀.asked A S π).ncard
      (runLen { C with insts := askedInstances w₀ A S π } e P N) id wd heap k r wd' heap') :
    Adds C ctx wd heap (k + ((w₀.asked A S π).ncard - askedAt wd id) *
      runLen { C with insts := askedInstances w₀ A S π } e P N) r wd' heap' := by
  obtain ⟨d,count,⟨stop,fit⟩,-⟩ := run
  have le : d ≤ (w₀.asked A S π).ncard - askedAt wd id := by omega
  have cost := Nat.mul_le_mul_right (runLen { C with insts := askedInstances w₀ A S π } e P N) le
  exact ⟨stop.mono (fun full => full.mono (by omega)),fit.mono (by omega)⟩

end Lemma.Size
