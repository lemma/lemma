module
public import Proofs.Query.ListVisitChecked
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

theorem RecordHost.end_visit (b : RecordHost host m live word entry place flag record row)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (hS : Stage c w) {Φ : Frame} {x l : Expr} (hx : x.picksFrom? = some l)
    (first : Bool) {C : Caps} {ctx : context.Ctx}
    (hrec : Late.ARec.Rep w ⟨Φ,l⟩ (R ⟨Φ,l⟩)) :
    ListVisit nodes c w R E id ⟨Φ,x⟩ pi m live C ctx bound 3 (listsOf (R ⟨Φ,l⟩).rep)
      (fun W h i el => W.end_element (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (cells.RowBuffer.Blanket host) h i first el)
      (fun W h i el => W.end_element Lemma_irEvalQueryWorldRecordBuffer directIds directRows h i first el) := by
  intro state prior W h ps i v el T F here paid A _ budget caps mem hv _ hel space
  obtain ⟨hmv,⟨ts,hts⟩,hn⟩ := (listsOf_rep hrec).mp mem
  have hb : ∀ e Ψ, Thunk.pending e Ψ ∈ ts → Below w c.ann ⟨Φ,x⟩ ⟨Ψ,e⟩ :=
    fun e Ψ h => below_listed hS.fam.ranked A.good hx (fun _ hc => hn (hS.fam.changes _ hc))
      hmv hts h
  refine ⟨b.end_element rows here paid A layout items budget caps hv hts hb first hel space,?_⟩
  obtain ⟨⟨r,t,g,d,⟨⟩⟩,call,post⟩ := spec_imp_exists (end_element_spec A hv hts hb first hel)
  simp only [call,spec_ok]
  rintro u rfl
  obtain ⟨ps1,n,move,known,fit,added,-⟩ := post
  exact ⟨ps1,n,_,_,move,known,fit,added,(eval_query_world_World_end_element caps _ _ _).out call |>.2⟩

set_option maxHeartbeats 1300000 in
theorem RecordHost.end_elements (b : RecordHost host m live word entry place flag record row)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (fit : WorldEnsure.Fit h 64)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 2 * (held W h + 1 + C.lists * 3) ≤ bound) :
    W.end_elements (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (cells.RowBuffer.Blanket host) h pi el state ⦃ r => ElementCheck m live prior
        (W.end_elements Lemma_irEvalQueryWorldRecordBuffer directIds directRows h pi el ()) r ⦄ := by
  obtain ⟨Φ,x⟩ := π
  have hN := A.known.core.nodesEq
  unfold eval.query.world.World.end_elements
  rcases end_node A.rep.2 with ⟨u,l,node,rfl,hu⟩ | ⟨u,l,node,rfl,hu⟩ |
    ⟨n,hn,hG1,hG2,-,-⟩
  · simp only [s1_node_index W.ctx pi _ (hN ▸ node),bind_ok]
    exact b.on_lists here paid A fit layout budget caps (p := {pi with expr := u}) (ρ := ⟨Φ,l⟩)
      ⟨A.rep.1,hu⟩ (below_operand hS.fam.ranked A.good (Or.inr (Or.inl rfl))) hel space
      (b.end_visit rows layout items hS rfl true)
  · simp only [s1_node_index W.ctx pi _ (hN ▸ node),bind_ok]
    exact b.on_lists here paid A fit layout budget caps (p := {pi with expr := u}) (ρ := ⟨Φ,l⟩)
      ⟨A.rep.1,hu⟩ (below_operand hS.fam.ranked A.good (Or.inr (Or.inl rfl))) hel space
      (b.end_visit rows layout items hS rfl false)
  · simp only [s1_node_index W.ctx pi n (hN ▸ hn),bind_ok]
    have done : ElementCheck m live prior (ok (.Ok (),W,h,el,())) (.Ok (),W,h,el,state) :=
      WorldEnded.granted (writes := []) (by simp [Addressable]) (by simpa using here)
        (by simpa using paid) (by simp only [bind_ok,uncurry])
    cases n <;> first | (rw [spec_ok]; exact done) | exact absurd rfl (hG1 _) | exact absurd rfl (hG2 _)

end Lemma.Ir.Execution
