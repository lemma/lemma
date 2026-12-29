module
public import Proofs.Query.CheckedTop
public import Proofs.Query.ByElementsChecked
public import Proofs.Query.JoinTopChecked
public import Proofs.Query.RulePick

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

open eval.query.astep plan.occurrences.Direct.Insts Lemma.Size RecordJoin

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family Record

set_option maxHeartbeats 1900000 in
theorem RecordHost.pick_rules (b : RecordHost host m live word entry place flag record row)
    (fresh : FreshHost outcome.Place host m live place)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) {id : Usize} (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (fit : WorldEnsure.Fit h 0)
    (layout : RecordLayout m place flag record row bound)
    (budget : ReadBudget W ps R bound)
    (previous : w.cut → LateBudget W E (Near w c.ann π) bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {rep : Rep} {B : ARep} (hB : RepRep nodes h rep B)
    {reads : IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S)
    (space : held W h + 1 + 3 * C.elems ≤ bound)
    (size : 6 * h.cells.val.length ≤ bound) :
    W.pick_rules (RunBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        h pi rep reads state ⦃ r => WorldEnded m live prior Halt.Stop
      (do let (out,t,g,a,d,_) ← W.pick_rules Lemma_irEvalQueryWorldRunBuffer
            directIds h pi rep reads ()
          ok (out,t,g,a,d)) (r.1,(r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1),r.2.2.2.2.2) ⦄ := by
  have few : ps.length < bound := by
    unfold held at space
    have := A.known.core.table.1.length_eq
    omega
  have hw := A.known.wf
  have hN := A.known.core.nodesEq
  have H := hS.fam.ranked
  have hp := A.rep
  have hgood := A.good
  obtain ⟨Φ,x⟩ := π
  obtain ⟨n,hn,hpk⟩ := picks_from_spec hp.2
  obtain ⟨o,got,ho⟩ := spec_imp_exists hpk
  unfold eval.query.world.World.pick_rules
  simp only [s1_node_index W.ctx pi n (hN ▸ hn),bind_ok,got]
  rcases ho with ⟨rfl,-⟩ | ⟨l',l,rfl,hsome,hl⟩
  · simp only [bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  dsimp only at hsome ⊢
  have hlp : PlaceRep nodes h { pi with expr := l' } ⟨Φ,l⟩ := ⟨hp.1,hl⟩
  simp only [Std.bind_assoc,uncurry]
  refine spec_bind (b.checked_top here paid A.known.toOpen hlp few layout
    (fun i => budget i _)) ?_
  rintro ⟨result,out,next⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  have P := recall_spec A hlp (below_operand H hgood (Or.inr (Or.inl hsome)))
  obtain ⟨⟨answer,after⟩,directRead,P⟩ := spec_imp_exists P
  simp only [try_top_eq,same,uncurry,bind_ok]
  rw [directTop,top_read A hlp,directRead] at same
  cases answer with
  | Err err =>
    simp only [bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_halt,bind_ok,uncurry,spec_ok]
    exact .granted ax active pass rfl
  | Ok src =>
  obtain ⟨ps1,n,G,K,hlr⟩ := P
  obtain ⟨top,test,-⟩ := spec_imp_exists (rep_is_top_spec hlr.1.1)
  simp only [bind_ok,uncurry,test,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,eqW⟩ := same
  subst after
  dsimp only at G K hlr
  have grow := (Link_WorldStorage_directRecall caps _).out directRead
  have count := grow.2.2.size
  have len : src.elems.items.val.length ≤ C.elems := RecCap.elems grow.2.1
  have hrec := hlr.2.1
  refine WorldEnded.after_writes ax paid ?_
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  cases top
  case false =>
    simp only [Bool.false_eq_true,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active)
      (by simpa using pass) rfl
  simp only [↓reduceIte]
  obtain ⟨zs,az,⟨u,reason,failed,stop⟩ | ⟨parts,t,call,direct,rest⟩⟩ :=
    b.join_top active pass layout hw hB (by omega)
  case inl =>
    simp only [failed,lists.allocated,uncurry,bind_ok,
      from_halt,spec_ok]
    exact .stopped pass az stop rfl
  simp only [call,direct_empty_parts,direct,lists.allocated,uncurry,bind_ok]
  rcases rest with ⟨u,reason,failed,stop⟩ | ⟨dst,u,write,ordinary,alive,through,D,nextRep⟩
  case inl =>
    simp only [failed,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass az stop rfl
  simp only [write,ordinary,uncurry,bind_ok]
  refine WorldEnded.after_writes az pass ?_
  have hnl : ¬ LeafW w ⟨Φ,x⟩ := by
    refine not_leaf_of ?_ ?_ <;> intros <;> rintro (rfl : x = _) <;>
      simp [Expr.picksFrom?] at hsome
  exact b.by_elements fresh alive through (A.next G K)
    (by unfold WorldEnsure.Fit at fit ⊢; omega) layout (budget.move A.known.core G)
    (fun cut => (previous cut).move G) grow.2.2.caps hlr
    (fun e Ψ' h => have he := (hrec.elems _).mpr (Or.inl h)
      have hl := (H.operand hgood (Or.inr (Or.inl hsome))).1
      ⟨(H.elem hl he).1, Late.Within.same.trans (Late.within_elem H hl he)⟩)
    (fun hc e Ψ' h => below_elem H hnl (H.operand hgood (Or.inr (Or.inl hsome)))
      .same (fun h => absurd h hc)
      ((hrec.elems _).mpr (Or.inl h))) nextRep (hr.mono G.step.places)
    len (by dsimp only at count ⊢; omega) size

end Lemma.Ir.Execution
