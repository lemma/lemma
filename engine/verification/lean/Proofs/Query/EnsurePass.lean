module
public import Proofs.Query.RoundPass
public import Proofs.Query.EnsureChecked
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

variable {w₀ : Lemma.Ir.World} {S : Start} {P I N width L K : Nat} {C : Caps} {ctx : context.Ctx}
    {D : Place → Prop} {e t : Nat}

variable {n : Nat}
    (hrep : c.Fits) (hδ : c.δ = δRust)
    (B : Bounds w₀ c.ann S P I N width L K)
    (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S))
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    (seen : ∀ w' D, Stage c w' → Next w w' → Calm c n w' D → Late.MadeTable w' c.ann S →
      Seen w' w₀ c.ann S)

structure PassState (C : Caps) (ctx : context.Ctx) (nodes : List ir.program.Node) (c : Ctx)
    (w : Late.World) (w₀ : Lemma.Ir.World) (S : Start) (D : Place → Prop) (n : Nat)
    (u : eval.query.world.World) (g : heap.Heap) (qs : List Place) : Prop where
  stage : Stage c w
  rested : Rested C ctx nodes c w w₀ S u g qs
  calm : Calm c n w D
  kept : ∀ σ, D σ → σ ∈ qs
  flags : ∀ (i : Nat) σ, qs[i]? = some σ → (u.finished.val[i]? = some true ↔ D σ)
  later : ∀ i ∈ u.later.items.val.map (·.val), ∃ ρ, qs[i]? = some ρ ∧ Late.MadeP w c.ann S ρ

theorem PassState.start (T : PassState C ctx nodes c w w₀ S D n W h ps) :
    Sized C ctx nodes c w w₀ S D {W with changed := false, made := alloc.vec.Vec.new Usize} h ps [] := by
  obtain ⟨rep,asked⟩ := round_start T.rested.rep T.flags T.kept
  exact ⟨rep,asked,T.rested.wf,T.rested.made,T.rested.elems,
    T.rested.held.carry rfl rfl rfl rfl List.prefix_rfl,(fun _ h => by cases h),T.later⟩

/- Only changed accepting passes reach a new iteration. The number already
completed is bounded by the growth of the table, and the widening world
retains its starting allowance. -/
include hrep hδ B hC he ht seen in
theorem EnsurePrefix.cost_priced (mode : RetryMode) (init : PassState C ctx nodes c w w₀ S D n W h ps)
    {dst : eval.query.world.World} {hp : heap.Heap} (reached : EnsurePrefix W h dst hp) :
    ∃ w' qs, Next w w' ∧ PassState C ctx nodes c w' w₀ S D n dst hp qs ∧
      (¬ w.cut → dst = W ∧ hp = h ∧ qs = ps) ∧
      ∃ j, (w'.cut → j ≤ total (C.insts + C.lists) w' qs) ∧ (¬ w'.cut → j = 0) ∧
        held dst hp ≤ held W h + j * mode.round w₀ c.ann S C e c.requestPaths t P N width K := by
  induction reached with
  | start => exact ⟨_,_,.refl w,init,fun _ => ⟨rfl,rfl,rfl⟩,0,fun _ => Nat.zero_le _,
      fun _ => rfl,by simp⟩
  | @again u g v k prior changed ih =>
    obtain ⟨a,qs,next,T,-,j,count,-,used⟩ := ih
    have cur := T.rested
    have hs := seen a D T.stage next T.calm cur.table
    have post := ensure_round_spec T.stage hrep hδ cur.rep T.calm T.flags T.kept cur.wf
    rw [changed,spec_ok] at post
    obtain ⟨a',qs',stage,move,rep,step,-,-,inc⟩ := post
    obtain ⟨cut,calm,kept,flags,increase,grown⟩ := inc rfl
    obtain ⟨⟨-,cap⟩,left⟩ :=
      (ensure_round_size_priced T.stage hrep hδ T.calm.again hs B hC he ht T.start mode).out changed
    obtain ⟨ps',records,-⟩ := left true rfl
    dsimp only at rep records
    obtain rfl := places_unique rep.table records.places
    obtain ⟨rest,later⟩ := cur.next_pass T.stage cut move grown rep step.wf records cap.caps
    have more := increase _ _ (below_caps T.stage.fam T.calm.again cut (cur.outs cut)
      cur.rep.toWorldCore cur.held)
    refine ⟨_,_,next.trans move,⟨stage,rest,calm,kept,flags,later⟩,?_,j+1,?_,
      fun h => absurd (move.2.1 cut) h,?_⟩
    · intro wide
      cases next.1 wide
      exact absurd cut wide
    · intro _
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (count cut) more)
    · have extra := cap.mono (mode.left_le u qs)
      have spent := extra.size
      dsimp only at spent
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact spent.trans (Nat.add_le_add_right used _)

include hrep hδ B hC he ht seen in
theorem EnsurePrefix.cost (init : PassState C ctx nodes c w w₀ S D n W h ps)
    {dst : eval.query.world.World} {hp : heap.Heap} (reached : EnsurePrefix W h dst hp) :
    ∃ w' qs, Next w w' ∧ PassState C ctx nodes c w' w₀ S D n dst hp qs ∧
      (¬ w.cut → dst = W ∧ hp = h ∧ qs = ps) ∧
      ∃ j, (w'.cut → j ≤ total (C.insts + C.lists) w' qs) ∧ (¬ w'.cut → j = 0) ∧
        held dst hp ≤ held W h + j * roundAdds C e c.requestPaths t P N width K (w₀.asks c.ann S) :=
  EnsurePrefix.cost_priced hrep hδ B hC he ht seen .uniform init reached

end Lemma.Ir.Execution
