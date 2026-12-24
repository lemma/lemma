module

public import Proofs.Bounds.Step
public import Proofs.Query.SizeEnsure

/-! The round pays for each met path once and for each newly asked operand
at the rate of its consumer. The former uniform ceiling is retained as a corollary. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Lemma.Link.WorldEnsure Classical
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Ir.Record Lemma.Ir.RecordJoin

variable {C : Caps} {ctx : eval.context.Ctx} {w : Late.World} {w₀ : World} {S : Start}
    {P I N W L K e q t k M g d id : Nat} {nodes : List ir.program.Node}
    {A : Annotations} {c : Ctx} {D : Place → Prop} {π : Place}
    {wd wd' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} {rest st st' : List Nat}

/-- The table and stack conditions established by a successful round step
are enough to pay for all of its retries. -/
theorem Sized.weighted_step
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    (Z : Sized C ctx nodes c w w₀ S D wd heap ps (id :: rest))
    (Z' : Sized C ctx nodes c w w₀ S D wd' heap' ps' st')
    (atId : ps[id]? = some π) (extend : ps <+: ps')
    (further : Further c w wd wd' id ps' st' π)
    (paths : g ≤ P - wd.met.entries.val.length)
    (met : wd.met.entries.val.length + g ≤ wd'.met.entries.val.length)
    (asks : askedAt wd id + d ≤ (w₀.asked c.ann S π).ncard)
    (gains : Gains d id wd wd') :
    k + g * M + d * retryLen w₀ c.ann S C e P N π +
      weightedSpare w₀ c.ann S C e P N k M wd' ps' st' ≤
      weightedSpare w₀ c.ann S C e P N k M wd ps (id :: rest) := by
  obtain ⟨ρ,hρ,-,unfinished⟩ := Z.rep.todo _ List.mem_cons_self
  cases hρ.symm.trans atId
  have openId : wd.finished.val[id]? ≠ some true := by simp [unfinished]
  rw [← askCap_at (A := c.ann) atId] at asks
  exact weightedSpare_step (stepsLeft_lt (Z.free hs B) (Z'.free hs B) further) paths met
    (paidBy_gain extend atId openId asks gains)
    (paidBy_top Z'.rep.core.table.2.1 B.places.1 (Z'.paid hs))

/-- A stop needs no post-state table invariant or credit for future work. -/
theorem Sized.weighted_stop
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    (Z : Sized C ctx nodes c w w₀ S D wd heap ps (id :: rest))
    (atId : ps[id]? = some π)
    (paths : g ≤ P - wd.met.entries.val.length)
    (asks : askedAt wd id + d ≤ (w₀.asked c.ann S π).ncard) :
    k + g * M + d * retryLen w₀ c.ann S C e P N π ≤
      weightedSpare w₀ c.ann S C e P N k M wd ps (id :: rest) := by
  obtain ⟨ρ,hρ,-,unfinished⟩ := Z.rep.todo _ List.mem_cons_self
  cases hρ.symm.trans atId
  obtain ⟨τ,hτ,hm⟩ := Z.stack _ List.mem_cons_self
  cases hρ.symm.trans hτ
  have openId : wd.finished.val[id]? ≠ some true := by simp [unfinished]
  have room := Z.made.room hs B Z.rep.core hρ hm unfinished
  have free := Z.free hs B
  rw [← askCap_at (A := c.ann) hρ] at asks
  exact weightedSpare_stop (by unfold stepsLeft; omega) paths
    (paidBy_stop Z.rep.core.table.2.1 B.places.1 (Z.paid hs) hρ (hs.made hm) openId asks)

/-- The complete retry term replaces the product of all asks by the largest
rule price. Nothing is subtracted from path, stack or scheduling allowances. -/
noncomputable abbrev weightedRoundAdds := RetryMode.perPlace.round

theorem weightedSpare_le (wd : eval.query.world.World) (ps : List Place) :
    weightedSpare w₀ A S C e P N (stepAdds C e q t P N W K) (metLen W K) wd ps [] ≤
      weightedRoundAdds w₀ A S C e q t P N W K :=
  RetryMode.perPlace.left_le wd ps

theorem weightedRound_excess (B : Bounds w₀ A S P I N W L K)
    (caps : CapsOf C P I (w₀.forms A S) L (w₀.elems A S)) :
    roundAdds C e q t P N W K (w₀.asks A S) =
      weightedRoundAdds w₀ A S C e q t P N W K +
      ∑ᶠ ρ ∈ {ρ | MadeP w₀ A S ρ}, (w₀.asked A S ρ).ncard *
        ((C.insts - askedInstances w₀ A S ρ) * (2 + 7 * C.len * C.keys)) := by
  unfold roundAdds weightedRoundAdds RetryMode.round RetryMode.total
  rw [retryCost_excess B caps, ← Nat.add_assoc]

/-- The same improvement on every restart of the solver. -/
noncomputable abbrev weightedEnsureLen := RetryMode.perPlace.ensure

theorem weightedEnsure_le (B : Bounds w₀ A S P I N W L K)
    (caps : CapsOf C P I (w₀.forms A S) L (w₀.elems A S)) :
    weightedEnsureLen w₀ A S C e q t P N W K ≤ ensureLen C e q t P N W K (w₀.asks A S) := by
  unfold weightedEnsureLen RetryMode.ensure ensureLen
  rw [weightedRound_excess B caps]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _

/-- A single rule with fewer possible instances than the global cap already
reduces the bound by this much, even when every other rule needs the full cap.
Use `askedInstances_lookup` for a rule reading a keyed table. -/
theorem weightedRound_saving {n : Nat} (B : Bounds w₀ A S P I N W L K)
    (caps : CapsOf C P I (w₀.forms A S) L (w₀.elems A S))
    (made : MadeP w₀ A S π) (cap : askedInstances w₀ A S π ≤ n) :
    weightedRoundAdds w₀ A S C e q t P N W K +
      (w₀.asked A S π).ncard * ((C.insts - n) * (2 + 7 * C.len * C.keys)) ≤
      roundAdds C e q t P N W K (w₀.asks A S) := by
  rw [weightedRound_excess B caps, finsum_mem_eq_finite_toFinset_sum _ B.places.1]
  refine Nat.add_le_add_left ?_ _
  refine le_trans ?_ (Finset.single_le_sum (fun ρ _ => Nat.zero_le _)
    (B.places.1.mem_toFinset.mpr made))
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left cap _))

theorem weightedEnsure_saving {n : Nat} (B : Bounds w₀ A S P I N W L K)
    (caps : CapsOf C P I (w₀.forms A S) L (w₀.elems A S))
    (made : MadeP w₀ A S π) (cap : askedInstances w₀ A S π ≤ n) :
    weightedEnsureLen w₀ A S C e q t P N W K +
      (1 + P * (4 * (C.insts + C.lists) + 5 + C.elems)) *
        ((w₀.asked A S π).ncard * ((C.insts - n) * (2 + 7 * C.len * C.keys))) ≤
      ensureLen C e q t P N W K (w₀.asks A S) := by
  unfold weightedEnsureLen RetryMode.ensure ensureLen
  rw [Nat.add_assoc 1 (_ * weightedRoundAdds ..) _, ← Nat.mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (weightedRound_saving B caps made cap)) _

/-- The actual Rust ensure call, including an early halt, fits the sum of
local retry costs. With an uncut world, unused credit survives the call. -/
theorem ensure_weighted {n : Nat} {pi : eval.outcome.Place} (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    (hseen : ∀ w' D, Stage c w' → Next w w' → Calm c n w' D → Late.MadeTable w' c.ann S →
      Seen w' w₀ c.ann S)
    (R : Rested C ctx nodes c w w₀ S wd heap ps) (hcalm : Calm c n w (Done wd ps))
    (hp : PlaceRep nodes heap pi π) (hm : Late.MadeP w c.ann S π) :
    Post (eval.query.world.World.ensure wd heap pi) fun r =>
      (OnErr r.1 (Full (held wd heap + weightedEnsureLen w₀ c.ann S C e c.requestPaths t P N W K)) ∧
        Fit C ctx wd heap (weightedEnsureLen w₀ c.ann S C e c.requestPaths t P N W K) r.2.1 r.2.2) ∧
        (¬ w.cut → OnErr r.1 (Full (weightedDue w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
          wd heap ps [] + 1))) ∧
        ∀ id, r.1 = .Ok id → ∃ w' ps', Stage c w' ∧ Next w w' ∧ Rested C ctx nodes c w' w₀ S r.2.1 r.2.2 ps' ∧
          Calm c n w' (Done r.2.1 ps') ∧ HStep nodes wd heap ps r.2.1 r.2.2 ps' ∧
          ps'[id.val]? = some π ∧ r.2.1.finished.val[id.val]? = some true ∧
          (∀ σ, Late.MadeP w c.ann S σ → Late.MadeP w' c.ann S σ) ∧
          (¬ w.cut → weightedDue w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
              r.2.1 r.2.2 ps' [] ≤
            weightedDue w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K) wd heap ps [] + 1) := by
  exact ensure_size_priced hS hrep hδ B hC he ht hseen R hcalm hp hm .perPlace

end Lemma.Size
