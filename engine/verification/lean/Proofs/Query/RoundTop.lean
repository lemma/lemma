module
public import Proofs.Query.RoundAllowance
public import Proofs.Bounds.DispatchBytes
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

/-- Shared allocation laws for all visits of a round. A step uses the
layout of its own place, including the copies retained by the caller. -/
structure RoundBuffers (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (w : Late.World) (c : Ctx)
    (word entry place flag record slot stride : Usize) (P width bound : Nat) where
  reach : Usize
  pair : Usize
  way : Usize
  lane : Usize
  factor : Usize
  cell : Usize
  item : Usize
  header : Usize
  size : Usize
  value : Usize
  dense : Usize
  witness : Usize
  limit : Nat
  walk : WalkHost host m live word entry place flag record slot reach pair way
  layout : WalkLayout m place flag record slot reach pair way bound
  walkSlots : SlotsAt eval.query.world.Walk host m live lane
  laneSize : lane.val ≤ 96
  factors : SlotsAt NamedUnit host m live factor
  unit : factor.val ≤ 96
  cells : (bound + 3) * 96 < 2 ^ (m.bits - 1)
  paths : w = wide c → PathStorage host m live (wide c) c.ann bound P
  weight : w = wide c → width * (c.prog.maxKey + 1) ≤ bound
  rows : Collector Usize host m live heap.Heap.ids cell item header size 8
  buffers : RetryHost host m live word entry place flag record slot stride
  lists : ListHost host m live word place dense witness
  dispatch : ∀ π, DispatchHost host m live word place dense witness entry π
  fresh : ∀ π, FreshHost outcome.Place host m live (dispatch π).strict.place
  pairBytes : bound * pair.val < 2 ^ (m.bits - 1)
  outcomes : SlotsAt outcome.Outcome host m live value
  bytesOf : SupplyLayout m bound limit value
  program : planWork c.prog c.ann ≤ limit
  bytes : bound * stride.val < 2 ^ (m.bits - 1)

structure RoundStorage (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (w : Late.World) (c : Ctx) (S : Start)
    (word entry place flag record slot stride : Usize) (P N width L bound : Nat)
    extends RoundBuffers host m live w c word entry place flag record slot stride P width bound where
  U : Nat
  scratch : Nat
  limits : ∀ π, Late.MadeP w c.ann S π →
    DispatchSpace lists (dispatch π) w (bound / 6) (P + 1 + bound / 6) N L U scratch
  margin : 12 * U + 6 * bound + 18 ≤ scratch

variable {w₀ : Lemma.Ir.World} {S : Start} {P I N width L K : Nat} {C : Caps} {ctx : context.Ctx}
    {D : Place → Prop} {e t : Nat}

def RoundBuffers.Fits
    (buf : RoundBuffers host m live w c word entry place flag record slot stride P width bound)
    (S : Start) (N L : Nat) : Prop :=
  let units := searchUnits w c.ann S (bound / 6) N L
  let scratch := 12 * units + 6 * bound + 18
  scratch + 2 ≤ Usize.max ∧
    dispatchBytes buf.lists buf.dispatch w c.ann S (bound / 6) (P + 1 + bound / 6)
      N L units scratch < 2 ^ (m.bits - 1)

/-- Convert the shared host contracts and a single byte check into
the space required by every dispatch of a round. A late table can use
only places counted by the original world. -/
noncomputable def RoundBuffers.withSpace
    (buf : RoundBuffers host m live w c word entry place flag record slot stride P width bound)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N width L K)
    (room : buf.Fits S N L) :
    RoundStorage host m live w c S word entry place flag record slot stride P N width L bound := by
  let units := searchUnits w c.ann S (bound / 6) N L
  let scratch := 12 * units + 6 * bound + 18
  refine ⟨buf,units,scratch,?_,le_rfl⟩
  have finite : {π | Late.MadeP w c.ann S π}.Finite :=
    B.places.1.subset (fun _ made => hs.made made)
  intro π made
  exact dispatchBytes_sufficient finite le_rfl room.2 (by dsimp [scratch]; omega) room.1 made

set_option maxHeartbeats 2300000 in
theorem RoundStorage.prefix_work_priced (mode : RetryMode)
    (buf : RoundStorage host m live w c S word entry place flag record slot stride P N width L bound)
    (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N width L K)
    (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) (keys : c.prog.maxKey = C.keys)
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    (start : ∀ ns, W.stack.try_push (Lemma_irPlanTypingSlot _) id () = ok (.Ok (),ns,()) →
      ∃ ps, Sized C ctx nodes c w w₀ S D {W with stack := ns} h ps [id.val] ∧
        18 * mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N width K) (metLen width K) {W with stack := ns} h ps [id.val] ≤ bound) :
    RoundWork host m live bound W h id := by
  intro ns pushed wd heap reached top atTop
  obtain ⟨init,Z0,paid⟩ := start ns pushed
  obtain ⟨places,stack,Z,le⟩ := Z0.prefix_priced mode hS hrep hδ hag hs B hC he ht reached
  have pos := NeedStackSpec.top_spec Z.rep.stack
  rw [atTop,spec_ok] at pos
  obtain ⟨rest,rfl⟩ : ∃ rest, stack = top.val :: rest := by
    cases stack with
    | nil => simp at pos
    | cons a l => simp at pos; subst pos; exact ⟨l,rfl⟩
  obtain ⟨τ,hτ,hm⟩ := Z.stack _ List.mem_cons_self
  obtain ⟨σ,hσ,-,hf⟩ := Z.rep.todo _ List.mem_cons_self
  cases hσ.symm.trans hτ
  let u := { wd with waiting := wd.waiting.set top true }
  have inv : WorldCore nodes c w u heap places :=
    { Z.rep.core with
      waitingLen := (congrArg List.length (alloc.vec.Vec.set_val_eq ..)).trans
        (List.length_set.trans Z.rep.core.waitingLen) }
  have ready : ∀ v : alloc.vec.Vec outcome.Place, u.asked.val[top.val]? = some v →
      v.val.Nodup ∧ ∀ p ∈ v.val, Finished nodes u heap places p := by
    intro v hv
    refine ⟨(Z.asked _ v hv).1,fun p hp => ?_⟩
    rcases (Z.asked _ v hv).2.2 p hp with h | h | ⟨-, j, -, -, h⟩
    · exact h
    · cases h
    · exact absurd h (above_head Z.rep.stack.1)
  obtain ⟨R,E,A,-⟩ := exists_known_none inv Z.wf Z.rep.wanted ready
  have hw : Held C ctx u heap := Z.held.carry rfl rfl rfl rfl List.prefix_rfl
  have free := Z.free hs B
  have count := Z.made.room hs B Z.rep.core hτ hm hf
  have left : ∀ g d, g ≤ P - u.met.entries.val.length →
      askedAt u top.val + d ≤ (w₀.asked c.ann S τ).ncard →
      18 * (held u heap + stepAdds C e c.requestPaths t P N width K +
        g * metLen width K + d * mode.rate w₀ c.ann S C e P N τ) ≤ bound := by
    intro g d hg hd
    have no : wd.finished.val[top.val]? ≠ some true := by rw [hf]; simp
    rw [← askCap_at (A := c.ann) hτ] at hd
    have charge := mode.stop (C := C) (e := e) (N := N) (k := stepAdds C e c.requestPaths t P N width K)
      (M := metLen width K) Z.rep.core.table.2.1 B.places.1 (Z.paid hs)
      (show 1 ≤ stepsLeft P wd (top.val :: rest) by unfold stepsLeft; omega) hg hτ (hs.made hm) no hd
    change 18 * (held wd heap + _ + _ + _) ≤ bound
    unfold RetryMode.due at le paid
    omega
  constructor
  · intro q y k run
    have post := advance_spec hS hrep hδ hag inv Z.wf Z.rep.wanted Z.rep.making.length hτ hm.1 hf ready
    rw [run,spec_ok] at post
    obtain ⟨qs,n,step,-,-,-,need,-,-⟩ := post
    obtain ⟨g,d,hg,hd,⟨-,advanced⟩,-,after⟩ :=
      (advance_size_priced hS hrep hδ hag hs B hC he ht inv Z.wf Z.rep.wanted hτ hm hf ready
        Z.made Z.elems hw ⟨mode.rate w₀ c.ann S C e P N τ,mode.floor hC B e τ⟩).out run
    obtain ⟨-,nd,-⟩ := after fun s h => by cases h
    have len := needs_length hs B hm (by rw [← inv.nodesEq]; exact inv.wfCtx.1.1)
      step.wf (nd q rfl) need
    rw [List.length_cons] at len
    dsimp only at len
    have total := left g d hg hd
    have cost := advanced.size
    dsimp only at cost
    unfold stepAdds held at total
    unfold held at cost
    omega
  · constructor
    · intro r y k run
      obtain ⟨g,d,hg,hd,⟨-,added⟩,-⟩ :=
        (compute_size_priced hS hrep hδ hs B hC he ht A hτ hm Z.made hw ⟨mode.rate w₀ c.ann S C e P N τ,mode.floor hC B e τ⟩).out run
      have total := left g d hg hd
      have cost := added.size
      dsimp only at cost
      unfold stepAdds advanceLen at total
      omega
    · intro s xs here pass
      have hq := asked_le hs B inv Z.wf hτ hm fun v hv => (A.asked v hv).1
      have peak := left (P - u.met.entries.val.length) 0 le_rfl (by omega)
      simp only [Nat.zero_mul] at peak
      unfold stepAdds advanceLen computeLen namedLen at peak
      have small : 4 * held u heap ≤ bound := by omega
      refine buf.walk.compute_priced mode (W := u) buf.layout buf.walkSlots buf.laneSize buf.factors buf.unit buf.cells
        hrep hδ here pass hS A hτ (known_reads A small) hw hs B hm buf.paths (by omega) ?_
        buf.weight (fun key value hv => (ht key value hv).trans (by omega))
        buf.rows buf.buffers buf.lists (buf.dispatch τ) (buf.fresh τ) buf.pairBytes buf.outcomes
        buf.bytesOf buf.program buf.bytes (fun cut => known_previous A small cut _) hC he Z.made ht
        ?_ ?_ keys (buf.limits τ hm) buf.margin
      · intro wide
        have extra := Nat.mul_le_mul_right (metLen width K)
          (show P + 1 - u.met.entries.val.length ≤ P - u.met.entries.val.length + 1 by omega)
        rw [Nat.add_mul,one_mul] at extra
        omega
      · intro g d hg hd
        have total := left g d hg hd
        unfold stepAdds advanceLen at total
        unfold computeLen stepOfLen runLen astepLen overLen at total ⊢
        rw [hC.len]
        omega
      · intro cut
        unfold namedLen
        omega

theorem RoundStorage.prefix_work
    (buf : RoundStorage host m live w c S word entry place flag record slot stride P N width L bound)
    (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N width L K)
    (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) (keys : c.prog.maxKey = C.keys)
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    (start : ∀ ns, W.stack.try_push (Lemma_irPlanTypingSlot _) id () = ok (.Ok (),ns,()) →
      ∃ ps, Sized C ctx nodes c w w₀ S D {W with stack := ns} h ps [id.val] ∧
        18 * due w₀ c.ann S P (stepAdds C e c.requestPaths t P N width K) (metLen width K)
          (runLen C e P N) {W with stack := ns} h ps [id.val] ≤ bound) :
    RoundWork host m live bound W h id :=
  RoundStorage.prefix_work_priced .uniform buf hS hrep hδ hag hs B hC keys he ht start

end Lemma.Ir.Execution
