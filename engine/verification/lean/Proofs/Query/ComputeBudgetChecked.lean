module
public import Proofs.Query.ComputeHost
public import Proofs.Query.RuleStepChecked
public import Proofs.Query.DispatchAllowance
public import Proofs.Query.RuleInputs
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lemma.Machine Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {nodes : List ir.program.Node}
    {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
    {pi : outcome.Place} {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
open QueryTable Lemma.Link.WorldStorage eval.query.world QueryDepthW QueryDepthW.Rank

variable {word entry place flag record slot : Usize}

open Lemma.Size eval.query.table

open Record

open RecordJoin QueryDepthW.Family
variable {cell item header size stride : Usize}

open Lemma.Ir.AbsStep

open Lemma.Ir.QuerySimGiven


open PathsSpec Lemma.Link.QuerySearch Lemma.Link.QueryLists

set_option maxHeartbeats 3200000 in
theorem WalkHost.compute_priced (mode : RetryMode)
    {reach pair way lane factor : Usize}
    (walk : WalkHost host m live word entry place flag record slot reach pair way)
    (walkLayout : WalkLayout m place flag record slot reach pair way bound)
    (walkSlots : SlotsAt eval.query.world.Walk host m live lane)
    (laneSize : lane.val ≤ 96) (factors : SlotsAt NamedUnit host m live factor) (unit : factor.val ≤ 96)
    (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    (hrep : c.Fits) (hδ : c.δ = δRust)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (K0 : WorldEnsure.Known nodes c w R E id.val W h ps) (hπ : ps[id.val]? = some π)
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {w₀ : Lemma.Ir.World} {S : Start} {P I N width L K : Nat}
    (seen : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N width L K)
    (hm : Late.MadeP w c.ann S π)
    (paths : w = wide c → PathStorage host m live (wide c) c.ann bound P)
    (small : held W h ≤ bound)
    (space : w = wide c → held W h + 2 + 3 * c.requestPaths +
      (P + 1 - W.met.entries.val.length) * metLen width K + unitWays C ≤ bound)
    (weight : w = wide c → width * (c.prog.maxKey + 1) ≤ bound)
    (supply : ∀ k rv, c.req k = some rv → rv.cost ≤ bound)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (buffers : RetryHost host m live word entry place flag record slot stride)
    {dense witness : Usize} {U : Nat}
    (a : ListHost host m live word place dense witness)
    (b : DispatchHost host m live word place dense witness entry π)
    (fresh : FreshHost outcome.Place host m live b.strict.place)
    (pairBytes : bound * pair.val < 2 ^ (m.bits - 1))
    {value : Usize} (outcomes : SlotsAt outcome.Outcome host m live value)
    {limit : Nat} (bytesOf : SupplyLayout m bound limit value)
    (program : planWork c.prog c.ann ≤ limit)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (previous : w.cut → LateBudget W E (Near w c.ann π) bound)
    (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S))
    {e : Nat} (he : NodesWithin nodes c.prog junctionLen e)
    (made : MadeAll w c.ann S W ps)
    {t : Nat} (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    (allowance : ∀ g d, g ≤ P - W.met.entries.val.length →
      askedAt W id.val + d ≤ (w₀.asked c.ann S π).ncard →
      6 * (held W h + computeLen C e c.requestPaths t P N width K +
        g * metLen width K + d * mode.rate w₀ c.ann S C e P N π + L) ≤ bound)
    (project : w.cut → 6 * (3 * (held W h + namedLen C c.requestPaths t P width K +
      (P - W.met.entries.val.length) * metLen width K) + 2) ≤ bound)
    (keys : c.prog.maxKey = C.keys)
    {scratch : Nat}
    (limits : DispatchSpace a b w (bound / 6) (P + 1 + bound / 6) N L U scratch)
    (margin : 12 * U + 6 * bound + 18 ≤ scratch) :
    computeCall (RoundBuffer.Blanket host) W h id state ⦃ r =>
      WorldEnded m live prior Halt.Stop (directCompute W h id)
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  refine compute_checked walk walkLayout walkSlots laneSize factors unit cells hrep hδ here paid
    hS K0 hπ budget caps seen B hm paths small space weight supply ?_
  intro pi u k qs n followed ways A fit same move next room hk s xs active pass
  have spec := named_by_spec hS hrep hδ A fit
  rw [same,spec_ok] at spec
  have ask := post_askedAt spec (fun _ h => by cases h)
  obtain ⟨g,few,⟨-,cap⟩,-⟩ := (named_by_size hS hrep hδ seen B ht A fit caps).out same
  have cost := cap.size
  dsimp only at ask cost
  refine walk.records.step_and_record_priced mode walk.runtime rows buffers.reps walk.pairs buffers.fresh pairBytes outcomes bytesOf program supply
    hrep hδ pass hS next room walkLayout.arrays walkLayout.items bytes (budget.move K0.core move)
    (fun hc => (previous hc).move move) cap.caps seen B hC hm he (made.move K0.core move)
    hk ?_ ?_ ?_ ways
  · have hq := asked_le seen B K0.core K0.wf hπ hm fun v hv => (K0.asked v hv).1
    have big := allowance g 0 few (by omega)
    simp only [Nat.zero_mul] at big
    unfold computeLen stepOfLen at big
    have ordinary : held u k + 1 + P ≤ bound := by omega
    have projection : w.cut → 6 * (held u k + 2 + 2 * k.cells.val.length) ≤ bound := by
      intro hc
      have total := project hc
      have met := Nat.mul_le_mul_right (metLen width K) few
      unfold held at cost total ⊢
      omega
    have funds := made.move K0.core move
    refine spec_mono (checked_step_of (a := a) (b := b) (U := U) hS hrep hδ next room hk
      seen B hm funds buffers ⟨walkLayout.arrays,walkLayout.items,bytes,ordinary,projection,
      budget.move K0.core move,fun hc => (previous hc).move move⟩ cap.caps fresh ?_ active pass)
      fun _ answer => rule_route_ended answer
    intro start init i dst hp visited rr gv n mv atNext operand reached later current fit' reads len eq step
    obtain ⟨⟨-,growth⟩,-⟩ := (Link_WorldStorage_directOperand cap.caps pi).out operand
    have met := known_met hS seen B A.good hk
    obtain ⟨d,hd,top,work⟩ := reached.cost_priced mode hS hrep hδ seen B hC he atNext hm
      (funds.move next.known.core mv) hk met growth.caps
    have first := Move.askedAt (i := id.val) mv
    have total := allowance g d few (by omega)
    have one : held start k ≤ held u k + 1 := growth.size
    have size : held dst hp ≤ held start k + (P + d * mode.rate w₀ c.ann S C e P N π) := work.size
    unfold computeLen stepOfLen at total
    have heap := show hp.cells.val.length ≤ held dst hp by unfold held; omega
    have left : held dst hp + runLen C e P N ≤ bound / 6 := by omega
    have members : gv.length ≤ bound / 6 := by omega
    have full := limits.search.capacity
    have key : L * elementKeys (w₀.forms c.ann S) w.ctx.prog.maxKey =
        C.len * elementKeys C.insts C.keys := by rw [hC.insts,hC.len,hS.ctx,keys]
    unfold runLen astepLen keyedLen at left
    refine step.dispatch_space B limits key.le (by omega) (by omega)
      (by rw [eq]; exact met) (by omega) (by omega) ?_
    intro es junction
    have hg := hS.ctx ▸ Works.good_hasExpr current.good.1
    have expr := current.rep.2
    have cap : es.length ≤ e := by
      rcases junction with eq | eq <;> rw [eq] at expr hg
      · cases expr with
        | «and» node args =>
          have count := he _ _ _ node (.and node args) hg
          simpa only [junctionLen,← args.length_eq,ids,List.length_map] using count
      · cases expr with
        | «or» node args =>
          have count := he _ _ _ node (.or node args) hg
          simpa only [junctionLen,← args.length_eq,ids,List.length_map] using count
    omega
  all_goals
    intro d later
    have big := allowance g d few (by omega)
    unfold computeLen at big
    have minRule : ruleLen C = 7 * C.elems + keyRules C + 10 := rfl
    omega

theorem WalkHost.compute
    {reach pair way lane factor : Usize}
    (walk : WalkHost host m live word entry place flag record slot reach pair way)
    (walkLayout : WalkLayout m place flag record slot reach pair way bound)
    (walkSlots : SlotsAt eval.query.world.Walk host m live lane)
    (laneSize : lane.val ≤ 96) (factors : SlotsAt NamedUnit host m live factor) (unit : factor.val ≤ 96)
    (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    (hrep : c.Fits) (hδ : c.δ = δRust)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (K0 : WorldEnsure.Known nodes c w R E id.val W h ps) (hπ : ps[id.val]? = some π)
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {w₀ : Lemma.Ir.World} {S : Start} {P I N width L K : Nat}
    (seen : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N width L K)
    (hm : Late.MadeP w c.ann S π)
    (paths : w = wide c → PathStorage host m live (wide c) c.ann bound P)
    (small : held W h ≤ bound)
    (space : w = wide c → held W h + 2 + 3 * c.requestPaths +
      (P + 1 - W.met.entries.val.length) * metLen width K + unitWays C ≤ bound)
    (weight : w = wide c → width * (c.prog.maxKey + 1) ≤ bound)
    (supply : ∀ k rv, c.req k = some rv → rv.cost ≤ bound)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (buffers : RetryHost host m live word entry place flag record slot stride)
    {dense witness : Usize} {U : Nat}
    (a : ListHost host m live word place dense witness)
    (b : DispatchHost host m live word place dense witness entry π)
    (fresh : FreshHost outcome.Place host m live b.strict.place)
    (pairBytes : bound * pair.val < 2 ^ (m.bits - 1))
    {value : Usize} (outcomes : SlotsAt outcome.Outcome host m live value)
    {limit : Nat} (bytesOf : SupplyLayout m bound limit value)
    (program : planWork c.prog c.ann ≤ limit)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (previous : w.cut → LateBudget W E (Near w c.ann π) bound)
    (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S))
    {e : Nat} (he : NodesWithin nodes c.prog junctionLen e)
    (made : MadeAll w c.ann S W ps)
    {t : Nat} (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    (allowance : ∀ g d, g ≤ P - W.met.entries.val.length →
      askedAt W id.val + d ≤ (w₀.asked c.ann S π).ncard →
      6 * (held W h + computeLen C e c.requestPaths t P N width K +
        g * metLen width K + d * runLen C e P N + L) ≤ bound)
    (project : w.cut → 6 * (3 * (held W h + namedLen C c.requestPaths t P width K +
      (P - W.met.entries.val.length) * metLen width K) + 2) ≤ bound)
    (keys : c.prog.maxKey = C.keys)
    {scratch : Nat}
    (limits : DispatchSpace a b w (bound / 6) (P + 1 + bound / 6) N L U scratch)
    (margin : 12 * U + 6 * bound + 18 ≤ scratch) :
    computeCall (RoundBuffer.Blanket host) W h id state ⦃ r =>
      WorldEnded m live prior Halt.Stop (directCompute W h id)
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ :=
  WalkHost.compute_priced .uniform walk walkLayout walkSlots laneSize factors unit cells hrep hδ here paid
    hS K0 hπ budget caps seen B hm paths small space weight supply rows buffers a b fresh pairBytes
    outcomes bytesOf program bytes previous hC he made ht allowance project keys limits margin

end Lemma.Ir.Execution
