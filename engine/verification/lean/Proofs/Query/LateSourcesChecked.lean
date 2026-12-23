module
public import Proofs.Query.LateReadChecked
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
open RecordJoin
theorem RecordHost.late_of_pick (b : RecordHost host m live word entry place flag record row)
    {state : M} {prior : List Event} {W : eval.query.world.World} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (hc : w.cut) (fit : WorldEnsure.Fit h 1024) (layout : RecordLayout m place flag record row bound)
    (budget : ReadBudget W ps R bound)
    (previous : LateBudget W E (Near w c.ann π) bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 2 * (held W h + C.elems + 1) ≤ bound) :
    W.late_of_pick (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        h pi el state ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t,g,d,_) ← W.late_of_pick Lemma_irEvalQueryWorldRecordBuffer directIds
              h pi el ()
            ok (out,t,g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  unfold eval.query.world.World.late_of_pick
  obtain ⟨Φ,x⟩ := π
  obtain ⟨n,hn,hpk⟩ := picks_from_spec A.rep.2
  obtain ⟨o,call,hp⟩ := spec_imp_exists hpk
  simp only [s1_node_index W.ctx pi n (A.known.core.nodesEq ▸ hn),bind_ok,call]
  rcases hp with ⟨rfl,-⟩ | ⟨u,l,rfl,hsome,hl⟩
  · simp only [spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) (by simp only [uncurry,bind_ok])
  dsimp only at hsome ⊢
  have H := hS.fam.ranked
  exact b.late_read here paid A hc fit layout budget previous caps
    (p := { pi with expr := u }) (ρ := ⟨Φ,l⟩) ⟨A.rep.1,hl⟩
    (below_operand H A.good (Or.inr (Or.inl hsome)))
    (fun hrec e Ψ' h => have he := (hrec.elems _).mpr (Or.inl h)
                         have hh := (H.operand A.good (Or.inr (Or.inl hsome))).1
                         ⟨(H.elem hh he).1, Late.Within.same.trans (Late.within_elem H hh he)⟩)
    hel space true

theorem RecordHost.late_of_element (b : RecordHost host m live word entry place flag record row)
    {state : M} {prior : List Event} {W : eval.query.world.World} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (hc : w.cut) (fit : WorldEnsure.Fit h 1024) (layout : RecordLayout m place flag record row bound)
    (budget : ReadBudget W ps R bound)
    (previous : LateBudget W E (Near w c.ann π) bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 2 * (held W h + C.elems + 1) ≤ bound) :
    W.late_of_element (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        h pi el state ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t,g,d,_) ← W.late_of_element Lemma_irEvalQueryWorldRecordBuffer directIds
              h pi el ()
            ok (out,t,g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  unfold eval.query.world.World.late_of_element
  have hw := A.known.wf
  have hN := A.known.core.nodesEq
  have H := hS.fam.ranked
  have hp := A.rep
  have hgood := A.good
  obtain ⟨Φ,x⟩ := π
  obtain ⟨test,call,hbi⟩ := spec_imp_exists (is_element_spec hN hw hp)
  simp only [call,bind_ok]
  cases test with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) (by simp only [uncurry,bind_ok])
  | true =>
    simp only [↓reduceIte]
    obtain ⟨k, hk, hpos⟩ := hbi.mp rfl
    dsimp only at hk hpos
    subst hk
    obtain ⟨u, hu, hku⟩ := exprRep_binder_node hp.2
    simp only [s1_node_index W.ctx pi _ (hN ▸ hu), bind_ok]
    have hkl : u.val < Φ.binders.length := by
      have := (List.getElem?_eq_some_iff.mp hpos).1
      simp only [Frame.positions, List.length_map] at this
      simp only [Frame.binders, List.length_map]
      rw [hku.1]; exact this
    obtain ⟨t, ht, τ, hτ, htτ⟩ := s1_frame_binder_some h hw hp.1 u hkl
    simp only [ht,bind_ok]
    rw [hku.1] at hτ
    obtain ⟨o,step,ho1,ho2⟩ := spec_imp_exists (pending_place_spec htτ)
    simp only [step, bind_ok]
    cases τ with
    | ready v =>
      simp only [ho1 v rfl,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
        (by simpa using paid) (by simp only [uncurry,bind_ok])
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
      exact b.late_read here paid A hc fit layout budget previous caps hlp
        (below_element H hgood hop)
        (fun hrec e Ψ' h =>
          have he := (hrec.elems _).mpr (Or.inl h)
          ⟨(H.elem (H.element hgood hop).1 he).1,
            (Late.within_element hop).trans (Late.within_elem H (H.element hgood hop).1 he)⟩)
        hel space false

end Lemma.Ir.Execution
