module
public import Proofs.Query.GivenTailChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lists QueryTable eval.query.table Lemma.Size
open Lemma.Ir.Record Lemma.Ir.QueryDepthW Lemma.Ir.AbsStep Lemma.Ir.QuerySimGiven

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {C : Caps} {ctx : context.Ctx} {w : Late.World} {w₀ : World} {S : Start}
    {P I N W L K : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : outcome.Place} {wd : query.world.World} {heap : heap.Heap}
    {ps : List Place}

open Lemma.Machine

set_option maxHeartbeats 2600000 in
/-- Each prefix uses the host returned by the preceding rule. An argument
binding bypasses the request entirely. Only an unsettled member can add
the possible shape rejection and wildcard row. -/
theorem RecordHost.given_rules (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live) (here : live state prior) (paid : Passed m prior)
    (layout : RecordLayout m place flag record row bound)
    {stride : Usize} (slots : SlotsAt outcome.Outcome host m live stride)
    {limit : Nat} (bytes : SupplyLayout m bound limit stride)
    (space : 3 * (held wd heap + 18 + L) ≤ bound) (budget : ReadBudget wd ps R bound)
    (program : planWork c.prog c.ann ≤ limit)
    (supply : ∀ k rv, c.req k = some rv → rv.cost ≤ bound)
    (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    (A : WorldEnsure.At nodes c w R E id.val π pi wd heap ps)
    (hmd : Late.MadeP w c.ann S π) (hfit : WorldEnsure.Fit heap 0)
    {step rep : Rep} {D0 B0 : ARep} {sr : List Place} (hD0 : RepRep nodes heap step D0)
    (hst : StepHyp w π D0 sr) (hB : RepOf nodes heap rep B0)
    {el : query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) (hw : Held C wd.ctx wd heap) :
    wd.given_rules (paths.PathBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
        (plan.typing.Slot.Blanket _ host) (context.SearchBuffer.Blanket host)
        (context.DimensionBuffer.Blanket host) (query.astep.SupplyBuffer.Blanket host)
        (eval.cells.RowBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (query.world.RecordBuffer.Blanket host) heap pi step rep el state ⦃ r =>
      WorldEnded m live prior Halt.Stop
        (do let (out,t,g,a,d,_) ← wd.given_rules Lemma_irEvalPathsPathBuffer knownSlot
              amountDirect Lemma_irEvalContextSearchBuffer Lemma_irEvalContextDimensionBuffer
              Lemma_irEvalQueryAstepSupplyBuffer Lemma_irEvalCellsRowBuffer directIds
              Lemma_irEvalQueryWorldRecordBuffer heap pi step rep el ()
            ok (out,t,g,a,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1),r.2.2.2.2.2) ⦄ := by
  have hcx := hS.ctx
  subst hcx
  have items := bytes.items
  have item : 65536 * 8 < 2 ^ (m.bits - 1) := by omega
  obtain ⟨Φ,x⟩ := π
  have hN := A.known.core.nodesEq
  rcases given_node A.rep.2 with ⟨u,j,l,fb,hnode,rfl,⟨hul,hlt⟩,hj⟩ | ⟨n,hn,hG,-⟩
  swap
  · simp only [given_rules_other (W := wd) (p := pi) (hN ▸ hn) hG,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  subst hul
  unfold query.world.World.given_rules
  obtain ⟨i,frame,hi⟩ := spec_imp_exists (gv_frame_instance A.rep.1)
  obtain ⟨o,arg,ho⟩ := spec_imp_exists (gv_instance_argument hi u)
  simp only [s1_node_index wd.ctx pi _ (hN ▸ hnode),bind_ok,frame,arg]
  cases o with
  | some t =>
    simp only [core.option.Option.is_some,Option.isSome_some,↓reduceIte,spec_ok,bind_ok,uncurry]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | none =>
  have hb : Φ.instance.argument u.val = none := ho
  obtain ⟨D,decl,hD,hm⟩ := given_member_of_good hS A.good
  obtain ⟨d,definition,hd⟩ := spec_imp_exists (gv_instance_definition hi)
  simp only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
    definition,bind_ok]
  refine spec_bind (strict.unsettled b.width here paid (by unfold held at space; omega)
    layout.room bytes.cells item hS hrep hδ supply A A.rep.1 ⟨rfl,hlt⟩ hD hm) ?_
  rintro ⟨res,W1,h1,t⟩ ⟨xs,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,id_eq,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨⟨r,W',g,⟨⟩⟩,base,hr,hg1,M1,A1,path⟩ :=
    spec_imp_exists (unsettled_spec hS hrep hδ A hfit A.rep.1 ⟨rfl,hlt⟩ hD hm)
  dsimp only at hr hg1 M1 A1 path
  rw [base,bind_ok] at same
  cases ok_injective same
  simp only [base,uncurry,bind_ok]
  cases res with
  | Err reason =>
    simp only [uncurry,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok yes =>
  have hun : yes = true ↔ w.Unsettled Φ u.val decl.ty := hr
  have z1 := path_growth hw hg1 path
  have size := z1.size
  have priorBudget := budget.move A.known.core M1
  have hel1 := hel.mono hg1.1 (List.prefix_refl ps)
  refine WorldEnded.after_writes ax paid ?_
  cases yes
  case false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    exact b.given_tail strict active pass layout item (by omega) priorBudget hS hs B A1 hmd
      hb ⟨rfl,hlt⟩ hD hm hj M1.step.ctx hd.1 (heapExtends_instance hg1.1 hi)
      (WorldMono.repRep_mono hg1.1 hD0) hst hel1 z1.caps
  have hU := hun.mp rfl
  have accept : ∀ dd, RowsOf decl.ty dd → W1.kind = .Accepting := fun dd h => by
    by_cases hc : w.cut
    · exact A1.known.core.kind.mpr hc
    · exact absurd h (unsettled_no_rows hS hc A.good hD hm hU dd)
  have size1 : 3 * (h1.cells.val.length + 12) + 1 ≤ bound := by
    unfold held at size space
    omega
  have env := A1.ctxRep hS
  have hB1 := hB.mono hg1.1
  have call := b.merge.supply_rules strict slots b.width active pass bytes hS program size1
    env A1.known.core.wfCtx hδ A1.known.core.small (p := pi) (Φ := Φ) (l := u.val) (fb := fb)
  have eqN := A1.known.core.nodesEq
  simp only [↓reduceIte]
  refine spec_bind (call (eqN ▸ A1.rep) hb hD hm (A.good.1.possibleRow _) accept
    (eqN ▸ hB1) (el := el) (eqN ▸ hel1.1)) ?_
  rintro ⟨out,W2,h2,rep2,el2,t2⟩ ⟨ys,ay,result⟩
  dsimp only at result ⊢
  rcases result with ⟨ready,through,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped pass ay stop rfl
  obtain ⟨⟨r,W',g,a,dst,⟨⟩⟩,op,eq⟩ := (bind_eq_ok ..).mp same
  cases ok_injective eq
  have result := supplied_rules_spec (w := w) (W := W1)
    ⟨env.1,A1.known.core.wfCtx.1,hδ,(A1.penv hS).agree.tables⟩ eqN hg1.2.1
    A1.known.core.small ((hfit.grew hg1).mono (by omega)) A1.rep hb hD hm
    (A.good.1.possibleRow _) hU accept hB1 (el := el) hel1.1
  rw [op,spec_ok] at result
  obtain ⟨eqW,-,post⟩ := result
  dsimp only at eqW post
  subst W2
  simp only [op,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  cases out with
  | Err halt =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ay ready through rfl
  | Ok val =>
    simp only [bind_ok]
    obtain ⟨ext,wf,small,-,fam,thunks,-⟩ := post val rfl
    obtain ⟨_,A2⟩ := A1.grow ext wf small
    have grow := (eval_query_world_World_supplied_rules z1.caps pi rep el).out op
    have size2 := grow.2.size
    dsimp only at size2
    have all := heapExtends_trans hg1.1 ext
    refine WorldEnded.after_writes ay pass ?_
    exact b.given_tail (rep := rep2) strict ready through layout item (by omega) priorBudget hS hs B A2 hmd
      hb ⟨rfl,hlt⟩ hD hm hj M1.step.ctx hd.1 (heapExtends_instance all hi)
      (WorldMono.repRep_mono all hD0) hst ⟨thunks,by rw [fam]; exact hel1.2⟩ grow.2.caps

end Lemma.Ir.Execution
