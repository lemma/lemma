module
public import Proofs.Query.RoundTop
public import Proofs.Query.SizeEnsure
public import Proofs.Query.EnsureRoundChecked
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

open NeedStackSpec
variable (buf : RoundStorage host m live w c S word entry place flag record slot stride P N width L bound)
    (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N width L K)
    (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) (keys : c.prog.maxKey = C.keys)
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)

include hS hrep hδ hag hs B hC he ht in
theorem LaterPrefix.cost_priced (mode : RetryMode) (Z : Sized C ctx nodes c w w₀ S D W h ps [])
    {u : eval.query.world.World} {g : heap.Heap} {k : Nat} (history : LaterPrefix W h u g k) :
    ∃ qs, Sized C ctx nodes c w w₀ S D u g qs [] ∧
      mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N width K) (metLen width K) u g qs [] ≤
      mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N width K) (metLen width K) W h ps [] := by
  induction history with
  | start => exact ⟨_,Z,le_rfl⟩
  | @visit t g k key u j earlier found call ih =>
    obtain ⟨qs,T,le⟩ := ih
    obtain ⟨ρ,pos,made⟩ := T.later key.val (List.mem_map_of_mem (List.mem_of_getElem? found))
    obtain ⟨-,post⟩ := (round_place_size_priced hS hrep hδ hag hs B hC he ht T pos made mode).out call
    obtain ⟨more,next,paid⟩ := post () rfl
    exact ⟨more,next,paid.trans le⟩

include hS hrep hδ hag hs B hC he ht in
theorem LaterPrefix.cost (Z : Sized C ctx nodes c w w₀ S D W h ps [])
    {u : eval.query.world.World} {g : heap.Heap} {k : Nat} (history : LaterPrefix W h u g k) :
    ∃ qs, Sized C ctx nodes c w w₀ S D u g qs [] ∧
      due w₀ c.ann S P (stepAdds C e c.requestPaths t P N width K) (metLen width K)
        (runLen C e P N) u g qs [] ≤
      due w₀ c.ann S P (stepAdds C e c.requestPaths t P N width K) (metLen width K)
        (runLen C e P N) W h ps [] :=
  LaterPrefix.cost_priced hS hrep hδ hag hs B hC he ht .uniform Z history

include buf hS hrep hδ hag hs B hC keys he ht in
theorem RoundStorage.later_priced (mode : RetryMode) (Z : Sized C ctx nodes c w w₀ S D W h ps [])
    (paid : 18 * mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N width K) (metLen width K) W h ps [] ≤ bound) :
    LaterWork host m live bound W h := by
  intro u g k history key found off
  obtain ⟨qs,T,le⟩ := history.cost_priced hS hrep hδ hag hs B hC he ht mode Z
  obtain ⟨ρ,pos,made⟩ := T.later key.val (List.mem_map_of_mem (List.mem_of_getElem? found))
  have small : key.val < bound := by
    have length := T.rep.core.table.1.length_eq
    have lt := (List.getElem?_eq_some_iff.mp pos).1
    unfold RetryMode.due held at le paid
    omega
  refine ⟨small,buf.prefix_work_priced mode (ctx := ctx) (D := D) hS hrep hδ hag hs B hC keys he ht ?_⟩
  intro ns pushed
  have room := T.rep.core.placesRoom
  have big := usize_big
  have lt := (List.getElem?_eq_some_iff.mp pos).1
  have push := push_spec T.rep.stack key (by omega)
  rw [pushed,spec_ok] at push
  obtain ⟨seed,-,same⟩ := T.seed_mode pos made off (ns := ns) (by simpa using push.2)
    P (stepAdds C e c.requestPaths t P N width K) (metLen width K) e N mode
  exact ⟨qs,seed,by rw [same]; omega⟩

include buf hS hrep hδ hag hs B hC keys he ht in
theorem RoundStorage.later (Z : Sized C ctx nodes c w w₀ S D W h ps [])
    (paid : 18 * due w₀ c.ann S P (stepAdds C e c.requestPaths t P N width K) (metLen width K)
      (runLen C e P N) W h ps [] ≤ bound) :
    LaterWork host m live bound W h :=
  RoundStorage.later_priced buf hS hrep hδ hag hs B hC keys he ht .uniform Z paid

include buf hS hrep hδ hag hs B hC keys he ht in
theorem RoundStorage.pass_priced (mode : RetryMode) (Z : Sized C ctx nodes c w w₀ S D
    {W with changed := false, made := alloc.vec.Vec.new Usize} h ps [])
    (paid : 18 * mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N width K) (metLen width K) W h ps [] + 1 ≤ bound) :
    PassWork host m live bound W h := by
  let u := {W with changed := false, made := alloc.vec.Vec.new Usize}
  have same : mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N width K) (metLen width K) u h ps [] =
      mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N width K) (metLen width K) W h ps [] := by cases mode <;> rfl
  refine ⟨buf.later_priced hS hrep hδ hag hs B hC keys he ht mode Z (le_trans (Nat.le_succ _) paid),?_⟩
  intro dst hp run changed
  obtain ⟨-,post⟩ := (round_places_size_priced hS hrep hδ hag hs B hC he ht (wd := u) Z mode).out run
  obtain ⟨more,next,le⟩ := post () rfl
  dsimp only at le
  rw [same] at le
  unfold RetryMode.due at le paid
  omega

include buf hS hrep hδ hag hs B hC keys he ht in
theorem RoundStorage.pass (Z : Sized C ctx nodes c w w₀ S D
    {W with changed := false, made := alloc.vec.Vec.new Usize} h ps [])
    (paid : 18 * due w₀ c.ann S P (stepAdds C e c.requestPaths t P N width K) (metLen width K)
      (runLen C e P N) W h ps [] + 1 ≤ bound) :
    PassWork host m live bound W h :=
  RoundStorage.pass_priced buf hS hrep hδ hag hs B hC keys he ht .uniform Z paid

end Lemma.Ir.Execution
