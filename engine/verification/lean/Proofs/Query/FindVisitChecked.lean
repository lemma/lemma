module
public import Proofs.Query.ListVisitChecked
public import Proofs.Query.FoundElementsChecked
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

open Record

variable {cell item header size : Usize}

variable {stride : Usize}

theorem RecordHost.find_visit (b : RecordHost host m live word entry place flag record row)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (slots : SlotsAt eval.query.table.Rep host m live stride)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (hS : Stage c w) {Φ : Frame} {l e : Expr} {ue : Usize} (hue : ExprRep nodes ue.val e)
    {C : Caps} {ctx : context.Ctx}
    (hrec : Late.ARec.Rep w ⟨Φ,l⟩ (R ⟨Φ,l⟩)) :
    ListVisit nodes c w R E id ⟨Φ,.find l e⟩ pi m live C ctx bound (6 * C.len) (listsOf (R ⟨Φ,l⟩).rep)
      (fun W h i el => W.found_elements (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (steps_lists.MapBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
        (plan.typing.Slot.Blanket _ host) h pi i ue el)
      (fun W h i el => W.found_elements Lemma_irEvalQueryWorldRecordBuffer directIds
        Lemma_irEvalSteps_listsMapBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) h pi i ue el) := by
  intro state prior W h ps i v el T F here paid A fit budget caps mem hv len hel space
  obtain ⟨hmv,⟨ts,hts⟩,hn⟩ := (listsOf_rep hrec).mp mem
  refine ⟨b.found_elements rows slots here paid hS A layout items bytes budget caps hn hmv hv hts
    hue fit len hel space,?_⟩
  obtain ⟨⟨r,t,g,d,⟨⟩⟩,call,post⟩ := spec_imp_exists (found_elements_spec hS A fit hn hmv hv hts hue hel)
  simp only [call,spec_ok]
  rintro u rfl
  obtain ⟨ps1,n,move,known,fit1,added,-⟩ := post
  exact ⟨ps1,n,_,_,move,known,fit1,added,(eval_query_world_World_found_elements caps _ _ _ _ len).out call |>.2⟩

set_option maxHeartbeats 1500000 in
theorem RecordHost.find_elements (b : RecordHost host m live word entry place flag record row)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (slots : SlotsAt eval.query.table.Rep host m live stride)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (fit : WorldEnsure.Fit h 64)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 2 * (held W h + 1 + C.lists * (6 * C.len)) ≤ bound) :
    W.find_elements (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (steps_lists.MapBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
        (plan.typing.Slot.Blanket _ host) h pi el state ⦃ r => ElementCheck m live prior
        (W.find_elements Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalSteps_listsMapBuffer
          (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) h pi el ()) r ⦄ := by
  obtain ⟨Φ,x⟩ := π
  have hN := A.known.core.nodesEq
  unfold eval.query.world.World.find_elements
  rcases find_node A.rep.2 with ⟨u,ue,l,e,node,rfl,hu,hue⟩ | ⟨n,hn,other,-⟩
  · simp only [s1_node_index W.ctx pi _ (hN ▸ node),bind_ok]
    exact b.on_lists here paid A fit layout budget caps (p := {pi with expr := u}) (ρ := ⟨Φ,l⟩)
      ⟨A.rep.1,hu⟩ (below_operand hS.fam.ranked A.good (Or.inr (Or.inl rfl))) hel space
      (b.find_visit rows slots layout items bytes hS hue)
  · simp only [s1_node_index W.ctx pi n (hN ▸ hn),bind_ok]
    have done : ElementCheck m live prior (ok (.Ok (),W,h,el,())) (.Ok (),W,h,el,state) := by
      exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
        (by simpa using paid) (by simp only [bind_ok,uncurry])
    cases n <;> first | (rw [spec_ok]; exact done) | exact absurd rfl (other _ _)

end Lemma.Ir.Execution
