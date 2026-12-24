module
public import Proofs.Query.ConsultHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph HeapSpec QueryTable
open query.graph plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge : Usize} {bound : Nat}


open Closure QueryWorld QueryHnf Lemma.Machine

/-- The path cache is populated even when every member ends a chain. -/
theorem StrictHost.own_end (cache : StrictHost host m live)
    (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {c : Ctx} {W : query.world.World}
    {heap : heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W heap ps)
    (hwf : WfHeap nodes heap) (hS : Setup c c.ann) (few : heap.cells.val.length ≤ bound)
    (g : query.machine.GivenAt) {k : Key} (hk : PathRep heap g.instance.val k)
    (ends : Ends) {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    try_own_end (paths.PathBuffer.Blanket host) W heap g ends state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,_) ← try_own_end Lemma_irEvalPathsPathBuffer W heap g ends ()
            ok (a,t)) r ⦄ := by
  have E := pEnv_of hwf (worldRep_ctx hW) hW.wfCtx hS
  obtain ⟨pps,I⟩ := worldRep_pathsInv hW
  obtain ⟨⟨z,t,u⟩,run,result⟩ := spec_imp_exists (read_path_spec
    (cachePaths cache prior bound) few (state := state)
    ⟨[],.empty,by simpa using here,by simpa using paid⟩ E I g.instance k hk)
  unfold try_own_end
  cases z with
  | Err reason =>
    obtain ⟨xs,charge,stop⟩ := result
    simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid (charge.layout le_rfl cells) stop rfl
  | Ok fact =>
    obtain ⟨⟨xs,charge,active,grants⟩,read,_⟩ := result
    simp only [run,read,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases fact.site with
    | none =>
      cases ends <;> simp only [ends_eq_all',isAllE,Bool.false_eq_true,↓reduceIte,
        bind_ok,uncurry,spec_ok] <;> exact .granted (charge.layout le_rfl cells) active grants rfl
    | some d =>
      obtain ⟨choice,test,_⟩ := spec_imp_exists
        (has_fallback_spec E.agree.prog E.agree.tables d g.label)
      cases ends <;> simp only [test,ends_eq_all',isAllE,Bool.false_eq_true,↓reduceIte,
        bind_ok,uncurry,spec_ok] <;> exact .granted (charge.layout le_rfl cells) active grants rfl

theorem GraphHost.given_visit (hosted : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 4) * 96 < 2 ^ (m.bits - 1))
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {c : Ctx} {W0 : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hkind : W0.kind = .Widening)
    (hwf : WfHeap nodes heap) (hS : Setup c c.ann) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hcells : heap.cells.val.length ≤ heapRoom) {G : List eval.query.machine.GivenAt}
    (g : eval.query.machine.GivenAt)
    (hg : GivenRep c W0.ctx.request.values.val heap ps (c.widening c.ann) g)
    (ends : eval.query.graph.Ends) {W : eval.query.world.World}
    {b : eval.query.graph.GraphBuilder} {met : eval.query.graph.Consulted}
    (I : RowsInv nodes c ps ends heap W0 G (fun _ => False) 0 W b met)
    (units : UnitDiscovery host m live W0.ctx c.prog)
    (space : 4 * heap.cells.val.length + 2 * G.length + 5 ≤ bound)
    (budget : ∀ k v, c.req k = some v → v.cost ≤ bound) :
    try_given_rows (graphOps host) (paths.PathBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) (context.SearchBuffer.Blanket host)
        (context.DimensionBuffer.Blanket host) (UnitBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket _ host) W heap b g met ends state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,o,i,_) ← try_given_rows Lemma_irEvalQueryGraphEdgeBuffer
              Lemma_irEvalPathsPathBuffer knownSlot Lemma_irEvalContextSearchBuffer
              Lemma_irEvalContextDimensionBuffer Lemma_irEvalQueryGraphUnitBuffer
              (Lemma_irPlanPremisesTableBuffer _) W heap b g met ends ()
            ok (a,t,o,i)) (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  obtain ⟨p, rfl, hW⟩ := I.world
  obtain ⟨ms, pairs, cnt, hix, hms, hseen, hb, hcnt, hL⟩ := I.trie
  obtain ⟨Φ, l, fb, hp, harg, hpath, hd, hl, hrest⟩ := hg
  have hmsl : ms.length ≤ heap.cells.val.length := held_room hix.nodup hms
  have small : (bound + 3) * 96 < 2 ^ (m.bits - 1) := by omega
  unfold try_given_rows
  refine spec_bind (cache.own_end small hW hwf hS (by omega) g hpath ends here paid) ?_
  rintro ⟨r,w,t⟩ ⟨xs,a,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped paid a stop rfl
  obtain ⟨⟨d,w1,⟨⟩⟩,plain,⟨b1,eq,hb1⟩,p1,hW1e,hW1⟩ := spec_imp_exists
    (own_end_spec hW hwf hS g hpath ends)
  dsimp only at hW1e eq
  subst w1
  subst d
  rw [plain,bind_ok] at same
  cases ok_injective same
  simp only [plain,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes a paid ?_
  have hown : ∀ k, OwnOf c ps ends g k ↔ b1 = true ∧
      Key.Matches (Φ.instance.path ++ [Segment.label g.label.val]) k := by
    intro k
    rw [ownOf_at hp harg k, hb1]
    unfold OwnAt Frame.keyOf
    rw [hl]
    exact and_comm
  have hg' : GivenRep c W0.ctx.request.values.val heap ps (c.widening c.ann) g :=
    ⟨Φ, l, fb, hp, harg, hpath, hd, hl, hrest⟩
  have hI : ∀ b2 m2 cnt2, TrieRep heap b2 m2 cnt2 → cnt2 ≤ 2 * G.length + 1 + ms.length →
      (∀ k, EndLang heap b2 m2 k ↔ (∃ g' ∈ G, GivenRows c ps ends g' k) ∨
        OwnOf c ps ends g k) →
      RowsInv nodes c ps ends heap W0 G (OwnOf c ps ends g) 1 {W0 with paths := p1} b2 met :=
    fun b2 m2 cnt2 hb2 hc2 hL2 =>
      ⟨⟨p1,rfl,hW1⟩,⟨ms,m2,cnt2,hix,hms,hseen,hb2,hc2,hL2⟩,I.members,I.targets⟩
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    refine hosted.consult cache cells active pass hkind hwf hS hrep hδ hcells g hg' ends
      (hI b pairs cnt hb (by omega) ?_) units space budget
    intro k
    rw [hL k,hown k]
    simp
  | true =>
    simp only [ite_true]
    have room := hosted.room
    have len := pathRep_length_le hwf hpath
    have index := hpath.lt
    refine spec_bind (hosted.chain_part cache small active pass hwf hb hpath
      (s := .Label g.label) (sp := .Label g.label) rfl (by omega)) ?_
    rintro ⟨r2,dst,t2⟩ ⟨ys,ay,result⟩
    dsimp only at result ⊢
    rcases result with ⟨alive,passed,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact .stopped pass ay stop rfl
    obtain ⟨b2,step,m2,_,hb2,hL2⟩ := spec_imp_exists (end_given_spec hwf hb g hpath (by omega))
    have run := direct_unit_result
      (call := eval.query.graph.GraphBuilder.try_chain_part directEdges
        Lemma_irEvalPathsPathBuffer b heap g.instance (.Label g.label) ()) step
    simp only [run,uncurry,bind_ok,plan.types.copied,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp only [run,uncurry,bind_ok]
    refine WorldEnded.after_writes ay pass ?_
    refine hosted.consult cache cells alive passed hkind hwf hS hrep hδ hcells g hg' ends
      (hI _ m2 (cnt + 1) hb2 (by omega) ?_) units space budget
    intro k
    rw [hL2 k,hL k,hown k]
    simp

end Lemma.Ir.Execution
