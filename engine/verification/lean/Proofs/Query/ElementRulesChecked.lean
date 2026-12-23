module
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
theorem RecordHost.element_rules (b : RecordHost host m live word entry place flag record row)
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
    W.element_rules (RunBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        h pi rep reads state ⦃ r => WorldEnded m live prior Halt.Stop
      (do let (out,t,g,a,d,_) ← W.element_rules Lemma_irEvalQueryWorldRunBuffer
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
  obtain ⟨yes,test,hbi⟩ := spec_imp_exists (is_element_spec hN hw hp)
  unfold eval.query.world.World.element_rules
  simp only [test,bind_ok]
  cases yes
  case false =>
    simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hel := hbi.mp rfl
  simp only [↓reduceIte]
  obtain ⟨k,hk,hpos⟩ := _root_.id hel
  dsimp only at hk hpos
  subst hk
  obtain ⟨zs,az,⟨u,reason,failed,stop⟩ | ⟨parts,t,call,direct,rest⟩⟩ :=
    b.join_top here paid layout hw hB (by omega)
  case inl =>
    simp only [failed,lists.allocated,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      from_halt,spec_ok]
    exact .stopped paid az stop rfl
  simp only [call,direct_empty_parts,direct,lists.allocated,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rcases rest with ⟨u,reason,failed,stop⟩ | ⟨dst,u,write,ordinary,alive,through,D,nextRep⟩
  case inl =>
    simp only [failed,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped paid az stop rfl
  simp only [write,ordinary,uncurry,bind_ok]
  refine WorldEnded.after_writes az paid ?_
  obtain ⟨u, hu, hku⟩ := exprRep_binder_node hp.2
  rw [s1_node_index W.ctx pi _ (hN ▸ hu), bind_ok]
  dsimp only
  have hkl : u.val < Φ.binders.length := by
    have := (List.getElem?_eq_some_iff.mp hpos).1
    simp only [Frame.positions, List.length_map] at this
    simp only [Frame.binders, List.length_map]
    rw [hku.1]; exact this
  obtain ⟨t, ht, τ, hτ, htτ⟩ := s1_frame_binder_some h hw hp.1 u hkl
  simp only [ht, bind_ok]
  rw [hku.1] at hτ
  obtain ⟨o,got,ho1,ho2⟩ := spec_imp_exists (pending_place_spec htτ)
  simp only [got,bind_ok]
  cases τ with
  | ready v =>
    simp only [ho1 v rfl,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using alive)
      (by simpa using through) rfl
  | pending l Ψ =>
    obtain ⟨lp, rfl, hlp⟩ := ho2 l Ψ rfl
    dsimp only
    obtain ⟨op, hop⟩ : ∃ op, Φ.bound[k]? = some ((.pending l Ψ, 0), op) := by
      simp only [Frame.positions, Frame.binders, List.getElem?_map] at hpos hτ
      cases e : Φ.bound[k]? with
      | none => rw [e] at hpos; cases hpos
      | some y =>
        rw [e] at hpos hτ
        obtain ⟨⟨t, n⟩, x⟩ := y
        simp only [Option.map_some, Option.some.injEq] at hpos hτ
        subst hpos hτ
        exact ⟨x, rfl⟩
    simp only [Std.bind_assoc,uncurry]
    refine spec_bind (b.checked_recall alive through A.known.toOpen hlp few layout
      (fun i => budget i _)) ?_
    rintro ⟨result,out,next⟩ ⟨xs,ax,answer⟩
    dsimp only at answer ⊢
    rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [uncurry,bind_ok,from_halt,spec_ok]
      exact .stopped through ax stop rfl
    simp only [try_recall_eq,same,uncurry,bind_ok]
    cases result with
    | Err err =>
      simp only [from_halt,bind_ok,uncurry,spec_ok]
      exact .granted ax active pass rfl
    | Ok src =>
    have P := recall_spec A hlp (below_element H hgood hop)
    rw [same,spec_ok] at P
    obtain ⟨ps1,n,G,K,hlr⟩ := P
    dsimp only at G K hlr
    have grow := (Link_WorldStorage_directRecall caps _).out same
    have count := grow.2.2.size
    have len : src.elems.items.val.length ≤ C.elems := RecCap.elems grow.2.1
    have hrec := hlr.2.1
    refine WorldEnded.after_writes ax through ?_
    simp only [bind_ok]
    exact b.by_elements fresh active pass (A.next G K)
      (by unfold WorldEnsure.Fit at fit ⊢; omega) layout (budget.move A.known.core G)
      (fun cut => (previous cut).move G) grow.2.2.caps hlr
      (fun e Ψ' h => have he := (hrec.elems _).mpr (Or.inl h)
        ⟨(H.elem (H.element hgood hop).1 he).1,
          (Late.within_element hop).trans (Late.within_elem H (H.element hgood hop).1 he)⟩)
      (fun hc e Ψ' h => below_elem H (not_leaf_of (by simp) (by simp)) (H.element hgood hop)
        (Late.within_element hop) (fun h => absurd h hc)
        ((hrec.elems _).mpr (Or.inl h))) nextRep (hr.mono G.step.places)
      len (by dsimp only at count ⊢; omega) size

end Lemma.Ir.Execution
