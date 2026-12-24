module
public import Proofs.Query.EnsurePass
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

/-- Widening spends the outstanding work of its single pass. An accepting
call can change its table and uses the separately proved pass count. -/
noncomputable def visitChargePriced (mode : RetryMode) (w : Late.World) (c : Ctx) (C : Caps)
    (w₀ : Lemma.Ir.World) (S : Start) (e t P N width K : Nat)
    (W : eval.query.world.World) (h : heap.Heap) (ps : List Place) : Nat := by
  classical
  exact if w.cut then held W h + mode.ensure w₀ c.ann S C e c.requestPaths t P N width K
    else mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N width K) (metLen width K) W h ps [] + 1

noncomputable def visitCharge (w : Late.World) (c : Ctx) (C : Caps)
    (w₀ : Lemma.Ir.World) (S : Start) (e t P N width K : Nat)
    (W : eval.query.world.World) (h : heap.Heap) (ps : List Place) : Nat := by
  classical
  exact if w.cut then held W h + ensureLen C e c.requestPaths t P N width K (w₀.asks c.ann S)
    else due w₀ c.ann S P (stepAdds C e c.requestPaths t P N width K) (metLen width K)
      (runLen C e P N) W h ps [] + 1

variable (keys : c.prog.maxKey = C.keys)
    (buffers : ∀ a, Stage c a → Next w a → Seen a w₀ c.ann S →
      RoundStorage host m live a c S word entry place flag record slot stride P N width L bound)

include hrep hδ B hC he ht seen keys buffers in
theorem pass_work_of_priced (mode : RetryMode) (init : PassState C ctx nodes c w w₀ S D n W h ps)
    (wide : ¬ w.cut →
      18 * mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N width K) (metLen width K) W h ps [] + 1 ≤ bound)
    (cut : w.cut → 18 * (held W h + (1 + P * (4 * (C.insts + C.lists) + 5 + C.elems)) *
      mode.round w₀ c.ann S C e c.requestPaths t P N width K) + 1 ≤ bound) :
    EnsureWork host m live bound W h := by
  intro u g reached
  obtain ⟨a,qs,next,T,same,j,count,plain,used⟩ := reached.cost_priced hrep hδ B hC he ht seen mode init
  have cur := T.rested
  have hs := seen a D T.stage next T.calm cur.table
  refine (buffers a T.stage next hs).pass_priced T.stage hrep hδ T.calm.again hs B hC keys he ht mode T.start ?_
  by_cases hc : w.cut
  · have size := total_made hs B cur.rep.table.2.1 (cur.outs (next.2.1 hc))
      (cur.rep.lateElem (next.2.1 hc)) (below_caps T.stage.fam T.calm.again (next.2.1 hc)
        (cur.outs (next.2.1 hc)) cur.rep.toWorldCore cur.held)
    have visits := (count (next.2.1 hc)).trans size
    have le := Nat.mul_le_mul_right (mode.round w₀ c.ann S C e c.requestPaths t P N width K)
      (Nat.add_le_add_right visits 1)
    rw [Nat.succ_mul,Nat.succ_mul] at le
    have spare : mode.left w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N width K)
        (metLen width K) u qs [] ≤
        mode.round w₀ c.ann S C e c.requestPaths t P N width K := mode.left_le u qs
    have full := cut hc
    rw [Nat.add_mul 1 (P * _),one_mul] at full
    unfold RetryMode.due
    omega
  · obtain ⟨rfl,rfl,rfl⟩ := same hc
    exact wide hc

include hrep hδ B hC he ht seen keys buffers in
theorem pass_work_of (init : PassState C ctx nodes c w w₀ S D n W h ps)
    (wide : ¬ w.cut →
      18 * due w₀ c.ann S P (stepAdds C e c.requestPaths t P N width K) (metLen width K)
        (runLen C e P N) W h ps [] + 1 ≤ bound)
    (cut : w.cut → 18 * (held W h + (1 + P * (4 * (C.insts + C.lists) + 5 + C.elems)) *
      roundAdds C e c.requestPaths t P N width K (w₀.asks c.ann S)) + 1 ≤ bound) :
    EnsureWork host m live bound W h :=
  pass_work_of_priced hrep hδ B hC he ht seen keys buffers .uniform init wide cut

include hrep hδ B hC he ht seen keys buffers in
theorem visit_work_of_priced (mode : RetryMode) (stage : Stage c w) (R : Rested C ctx nodes c w w₀ S W h ps)
    (calm : Calm c n w (WorldEnsure.Done W ps)) (hp : PlaceRep nodes h pi π) (hm : Late.MadeP w c.ann S π)
    (space : 18 * visitChargePriced mode w c C w₀ S e t P N width K W h ps + 1 ≤ bound) :
    VisitWork host m live bound W h pi := by
  intro i u entered off src added dst blank inserted
  have table : TableIn (ElemsOk nodes w₀ c.ann S h) W :=
    ⟨by rw [R.rep.table.2.2.1,R.rep.table.1.length_eq],R.elems⟩
  have rep := world_id_rep R.rep R.wf hp
  rw [entered,spec_ok] at rep
  obtain ⟨qs,inv,step,done,pos⟩ := rep
  dsimp only at inv done pos
  obtain ⟨-,cap⟩ := (eval_query_world_World_id R.held pi).out entered
  have records := (id_recs elemsOk_empty table pi).out entered
  have spare := (mode.id_left (C := C) (e := e) (N := N) (K0 := stepAdds C e c.requestPaths t P N width K)
    (M := metLen width K) (w₀ := w₀) (A := c.ann)
    (S := S) (P := P) R.rep.toWorldCore hp).out entered qs inv.table
  have ids := idSet_new_spec
  rw [blank,spec_ok] at ids
  have big := usize_big
  have sole := idSet_insert_spec ids i (by simp; omega)
  rw [inserted,spec_ok] at sole
  simp only [List.not_mem_nil,↓reduceIte,List.nil_append] at sole
  let v := {u with later := dst}
  have start : PassState C ctx nodes c w w₀ S (WorldEnsure.Done u qs) n v h qs := by
    have rep' : WorldRep nodes c w v h qs :=
      { inv with later := ⟨_,sole.2,fun j hj => ⟨π,by rw [List.mem_singleton.mp hj]; exact pos,hm.1⟩⟩ }
    have made : MadeAll w c.ann S v qs := by
      intro j ρ atRow yes
      have curr : WorldEnsure.Done u qs ρ := ⟨j,atRow,yes⟩
      rw [done] at curr
      obtain ⟨d,hd,ready⟩ := curr
      exact R.made d ρ hd ready
    refine ⟨stage,⟨rep',R.wf,made,records.2,cap.caps.carry rfl rfl rfl rfl List.prefix_rfl,
      R.outs,R.table⟩,by rw [done]; exact calm,fun _ ⟨j,hj,_⟩ => List.mem_of_getElem? hj,?_,?_⟩
    · intro j σ hj
      refine ⟨fun h => ⟨j,hj,h⟩,?_⟩
      rintro ⟨l,hl,yes⟩
      have eq := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hj).1 inv.table.2.1).mp
        (hj.trans hl.symm)
      exact eq ▸ yes
    · intro j hj
      change j ∈ dst.items.val.map (·.val) at hj
      rw [sole.2.1,List.mem_singleton] at hj
      exact ⟨π,by rw [hj]; exact pos,hm⟩
  have used := cap.size
  dsimp only at used spare
  refine pass_work_of_priced hrep hδ B hC he ht seen keys buffers mode start ?_ ?_
  · intro wide
    simp only [visitChargePriced,ite_eq_right wide] at space
    change 18 * mode.due _ _ _ _ _ _ _ _ _ u h qs [] + 1 ≤ bound
    unfold RetryMode.due at space ⊢
    omega
  · intro cut
    simp only [visitChargePriced,ite_eq_left cut,RetryMode.ensure] at space
    change 18 * (held u h + _) + 1 ≤ bound
    omega

include hrep hδ B hC he ht seen keys buffers in
theorem visit_work_of (stage : Stage c w) (R : Rested C ctx nodes c w w₀ S W h ps)
    (calm : Calm c n w (WorldEnsure.Done W ps)) (hp : PlaceRep nodes h pi π) (hm : Late.MadeP w c.ann S π)
    (space : 18 * visitCharge w c C w₀ S e t P N width K W h ps + 1 ≤ bound) :
    VisitWork host m live bound W h pi :=
  visit_work_of_priced hrep hδ B hC he ht seen keys buffers .uniform stage R calm hp hm space

include hrep hδ B hC he ht seen keys buffers in
/-- Interning, all scheduled passes and retries and a finished hit use the
same host. Only the public numerical charge and buffer laws are required. -/
theorem ensure_with_budget_priced (mode : RetryMode) {link : Usize}
    (links : SlotsAt (Option eval.query.ways.Link) host m live link)
    (bytes : bound * link.val < 2 ^ (m.bits - 1))
    (stage : Stage c w) (R : Rested C ctx nodes c w w₀ S W h ps)
    (calm : Calm c n w (WorldEnsure.Done W ps)) (hp : PlaceRep nodes h pi π) (hm : Late.MadeP w c.ann S π)
    (space : 18 * visitChargePriced mode w c C w₀ S e t P N width K W h ps + 1 ≤ bound)
    (here : live state prior) (paid : Passed m prior) :
    W.try_ensure (RoundBuffer.Blanket host) h pi state ⦃ r =>
      WorldEnded m live prior _root_.id (W.ensure h pi) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  have work := visit_work_of_priced hrep hδ B hC he ht seen keys buffers mode stage R calm hp hm space
  have buf := buffers w stage (.refl w) (seen w _ stage (.refl w) calm R.table)
  refine ensure_checked buf.buffers links buf.layout.arrays bytes stage hrep hδ R.rep calm
    R.wf hp hm.1 ?_ work here paid
  have length := R.rep.table.1.length_eq
  unfold visitChargePriced at space
  split at space
  · unfold held at space
    omega
  · unfold RetryMode.due held at space
    omega

include hrep hδ B hC he ht seen keys buffers in
theorem ensure_with_budget {link : Usize}
    (links : SlotsAt (Option eval.query.ways.Link) host m live link)
    (bytes : bound * link.val < 2 ^ (m.bits - 1))
    (stage : Stage c w) (R : Rested C ctx nodes c w w₀ S W h ps)
    (calm : Calm c n w (WorldEnsure.Done W ps)) (hp : PlaceRep nodes h pi π) (hm : Late.MadeP w c.ann S π)
    (space : 18 * visitCharge w c C w₀ S e t P N width K W h ps + 1 ≤ bound)
    (here : live state prior) (paid : Passed m prior) :
    W.try_ensure (RoundBuffer.Blanket host) h pi state ⦃ r =>
      WorldEnded m live prior _root_.id (W.ensure h pi) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ :=
  ensure_with_budget_priced hrep hδ B hC he ht seen keys buffers .uniform links bytes stage R calm hp hm space here paid

end Lemma.Ir.Execution
