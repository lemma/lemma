module
public import Proofs.Query.CheckedTop
public import Proofs.Query.PickedLoopChecked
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

variable {word entry place flag record row : Usize}

open Lemma.Size eval.query.table

open QueryDepthW.Family Record
theorem RecordHost.picked_elements (b : RecordHost host m live word entry place flag record row)
    {state : M} {prior : List Event} {W : eval.query.world.World} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (fit : WorldEnsure.Fit h 1024) (layout : RecordLayout m place flag record row bound)
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 2 * (held W h + C.elems + 1) ≤ bound) :
    W.picked_elements (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        h pi el state ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t,g,d,_) ← W.picked_elements Lemma_irEvalQueryWorldRecordBuffer directIds
              h pi el ()
            ok (out,t,g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  unfold eval.query.world.World.picked_elements
  obtain ⟨Φ,x⟩ := π
  obtain ⟨n,hn,hpk⟩ := picks_from_spec A.rep.2
  simp only [Lemma.Link.QueryGraph.kind_eq',bind_ok]
  by_cases hc : w.cut
  · simp only [A.known.core.kind.mpr hc,decide_true,↓reduceIte,spec_ok,uncurry,bind_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hk : W.kind ≠ .Accepting := fun h => hc (A.known.core.kind.mp h)
  obtain ⟨o,call,hp⟩ := spec_imp_exists hpk
  simp only [hk,decide_false,Bool.false_eq_true,↓reduceIte,
    s1_node_index W.ctx pi n (A.known.core.nodesEq ▸ hn),call,bind_ok]
  rcases hp with ⟨rfl,-⟩ | ⟨u,l,rfl,hsome,hl⟩
  · simp only [uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have H := hS.fam.ranked
  have hlp : PlaceRep nodes h { pi with expr := u } ⟨Φ,l⟩ := ⟨A.rep.1,hl⟩
  have hop := H.operand A.good (Or.inr (Or.inl hsome))
  have hnl : ¬ LeafW w ⟨Φ,x⟩ := by
    refine not_leaf_of ?_ ?_ <;> intros <;> rintro (rfl : x = _) <;>
      simp [Expr.picksFrom?] at hsome
  have few : ps.length < bound := by
    have := A.known.core.table.1.length_eq
    unfold held at space
    omega
  simp only [Std.bind_assoc,uncurry]
  refine spec_bind (b.checked_top here paid A.known.toOpen hlp few layout
    (fun i => budget i _)) ?_
  rintro ⟨result,W1,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨live1,pass1,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  have P := recall_spec A hlp (below_of_mu hnl hop .same)
  obtain ⟨⟨answer,after⟩,directRead,P⟩ := spec_imp_exists P
  simp only [try_top_eq,same,uncurry,bind_ok]
  rw [directTop,top_read A hlp,directRead] at same
  cases answer with
  | Err err =>
    simp only [bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_halt,bind_ok,uncurry,spec_ok]
    exact .granted ax live1 pass1 rfl
  | Ok src =>
  obtain ⟨ps1,n,G,K,hlr⟩ := P
  obtain ⟨top,test,-⟩ := spec_imp_exists (rep_is_top_spec hlr.1.1)
  simp only [bind_ok,uncurry,test,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,eqW⟩ := same
  subst after
  dsimp only at G K hlr
  have cap1 := (Link_WorldStorage_directRecall caps _).out directRead
  have cost1 := cap1.2.2.size
  dsimp only at cost1
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  cases top
  case false =>
    simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted ax live1 pass1 rfl
  have hrec := hlr.2.1
  have len : src.elems.items.val.length ≤ C.elems := RecCap.elems cap1.2.1
  obtain ⟨ts,hts,htf⟩ := hlr.1.2.1
  have low : ∀ e Ψ, Thunk.pending e Ψ ∈ (R ⟨Φ,l⟩).elems →
      Below w c.ann ⟨Φ,x⟩ ⟨Ψ,e⟩ := fun e Ψ mem =>
    below_elem H hnl hop .same (Late.tight_of_not_cut hc _) ((hrec.elems _).mpr (Or.inl mem))
  simp only [↓reduceIte,Std.bind_assoc]
  refine WorldEnded.after_writes ax paid ?_
  refine spec_bind (b.picked_loop live1 pass1 (A.next G K) fit layout
    (budget.move A.known.core G) cap1.2.2.caps (s := src) (by rw [hts.1]; exact htf)
    low (hel.mono (heapExtends_refl _) G.step.places) (k := 0#usize) (by simp; omega)) ?_
  rintro ⟨res,t,d,s2⟩ ⟨ys,ay,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,agree⟩ | ⟨reason,rfl,stop,-⟩
  · have eq := restore_three (W1.picked_elements_loop Lemma_irEvalQueryWorldRecordBuffer directIds
      h el () src 0#usize)
    rw [agree,bind_ok] at eq
    simp only [eq,uncurry,bind_ok,spec_ok]
    exact .granted ay active pass rfl
  · simp only [uncurry,spec_ok]
    exact .stopped pass1 ay stop rfl

end Lemma.Ir.Execution
