module
public import Proofs.Query.SupplyChecked
public import Proofs.Query.SupplyLoopChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lists QueryTable eval.query.table Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {bound n : Nat} {nodes : List ir.program.Node} {word entry cell item header size : Usize}

open query.astep

theorem MergeHost.supply_rules (b : MergeHost host m live word entry)
    (strict : StrictHost host m live)
    {stride : Usize} (slots : SlotsAt outcome.Outcome host m live stride)
    {state : M} {prior : List Event} (width : m.bits = Usize.numBits)
    (here : live state prior) (paid : Passed m prior)
    {limit : Nat} (layout : SupplyLayout m bound limit stride)
    {c : Ctx} {w : Late.World} {W : query.world.World} {h : heap.Heap}
    (stage : Stage c w) (program : planWork c.prog c.ann ≤ limit)
    (space : 3 * (h.cells.val.length + 12) + 1 ≤ bound)
    (env : CtxRep W.ctx h c) (wf : WfCtx W.ctx h)
    (delta : c.δ = δRust) (small : CellsSmall h)
    {p : outcome.Place} {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hp : PlaceRep W.ctx.program.exprs.nodes.val h p ⟨Φ, .given l fb⟩)
    (hb : Φ.instance.argument l = none) {D : Definition} {decl : MemberDecl}
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some decl)
    (row : ∀ d, w.toWorld.possibleRow Φ.instance l d = .mk d rowPath [])
    (accept : ∀ dd, RowsOf decl.ty dd → W.kind = .Accepting)
    {rep : Rep} {B : ARep} (hB : RepOf W.ctx.program.exprs.nodes.val h rep B)
    {el : query.world.Elems} {E : Thunk → Prop}
    (hT : ThunksOf W.ctx.program.exprs.nodes.val h el.elems E) :
    W.supplied_rules (SupplyBuffer.Blanket host) (eval.cells.RowBuffer.Blanket host)
        (table.IndexBuffer.Blanket host) h p rep el state ⦃ r => WorldEnded m live prior Halt.Stop
      (do let (out,t,g,a,d,_) ← W.supplied_rules Lemma_irEvalQueryAstepSupplyBuffer
            Lemma_irEvalCellsRowBuffer directIds h p rep el ()
          ok (out,t,g,a,d))
      (r.1,(r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1),r.2.2.2.2.2) ⦄ := by
  have room := layout.room
  have cells := layout.cells
  have items := layout.items
  unfold query.world.World.supplied_rules
  obtain ⟨mode,eq,yes⟩ : ∃ v, query.world.Kind.Insts.CoreCmpPartialEqKind.eq W.kind
      .Accepting = ok v ∧ (W.kind = .Accepting → v = true) := by
    cases W.kind <;> simp [query.world.Kind.Insts.CoreCmpPartialEqKind.eq,
      query.world.Kind.read_discriminant]
  have can := fun d r => yes (accept d r)
  simp only [eq,bind_ok]
  refine spec_bind (strict.supply_outcomes slots width here paid layout (by omega)
    stage.setup program env wf delta small hp hb hD hm can) ?_
  rintro ⟨out,g,t⟩ ⟨xs,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
      from_halt,bind_ok,spec_ok]
    exact .stopped paid ax stop rfl
  have model : RaiseEnv W.ctx w.ctx := by
    rw [stage.ctx]
    exact ⟨env.1,wf.1,delta,wf.2.2.2.2⟩
  obtain ⟨⟨r,g',⟨⟩⟩,base,grow,os,ok',Os,hO,-⟩ :=
    spec_imp_exists (supplied_outcomes_spec model wf.2.2.1 small hp hb
      (by rw [stage.ctx]; exact hD) hm row can (by omega))
  dsimp only at ok' grow hO
  subst r
  rw [base,bind_ok] at same
  cases ok_injective same
  obtain ⟨os',match',size,len,limits⟩ :=
    (eval_query_astep_supplied_outcomes W.ctx h p mode).out base
  dsimp only at match' size
  cases match'
  have cost := size.size
  obtain ⟨C,current,-⟩ := hB.mono grow.1
  simp only [base,uncurry,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  refine WorldEnded.after_writes ax paid ?_
  refine spec_bind (b.supply_loop strict.collect width (bound := bound) (by omega)
    (by omega) (by omega) active pass grow.2.1 (hT.mono grow.1) hO limits current
    (j := 0#usize) (by simp; omega)) ?_
  rintro ⟨o,g1,a,d,t1⟩ ⟨ys,ay,result⟩
  dsimp only at result ⊢
  simp only [uncurry,spec_ok]
  rcases result with ⟨ready,through,same⟩ | ⟨reason,rfl,stop,-⟩
  · refine .granted ay ready through ?_
    simp only [Std.bind_assoc,uncurry,bind_ok] at same ⊢
    obtain ⟨⟨r,k,u,v,⟨⟩⟩,call,eq⟩ := (bind_eq_ok ..).mp same
    cases ok_injective eq
    simp [call]
  · exact .stopped pass ay stop rfl

end Lemma.Ir.Execution
