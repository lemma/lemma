module
public import Proofs.Query.ByElementsLoopChecked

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

set_option maxHeartbeats 1300000 in
/-- The accepting world joins previous outcomes. The widening world first
schedules every unknown element and only then joins their current values. -/
theorem RecordHost.by_elements (b : RecordHost host m live word entry place flag record row)
    (fresh : FreshHost outcome.Place host m live place)
    (here : live state prior) (paid : Passed m prior)
    {id : Usize} (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (fit : WorldEnsure.Fit h 16)
    (layout : RecordLayout m place flag record row bound)
    (budget : ReadBudget W ps R bound)
    (previous : w.cut → LateBudget W E (Near w c.ann π) bound)
    {C : Caps} {ctx : context.Ctx} (hw : Held C ctx W h)
    {lr : Record} (hl : RecAt nodes h ps W.ways w ρ lr (R ρ))
    (near : ∀ e Ψ, Thunk.pending e Ψ ∈ (R ρ).elems → Near w c.ann π ⟨Ψ,e⟩)
    (below : ¬ w.cut → ∀ e Ψ, Thunk.pending e Ψ ∈ (R ρ).elems → Below w c.ann π ⟨Ψ,e⟩)
    {rep : Rep} {B : ARep} (hB : RepRep nodes h rep B)
    {reads : IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S)
    (length : lr.elems.items.val.length ≤ C.elems)
    (space : held W h + 3 * C.elems ≤ bound)
    (size : 6 * h.cells.val.length ≤ bound) :
    W.by_elements (RunBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        h lr rep reads state ⦃ r => WorldEnded m live prior Halt.Stop
      (do let (out,t,g,a,d,_) ← W.by_elements Lemma_irEvalQueryWorldRunBuffer
            directIds h lr rep reads ()
          ok (out,t,g,a,d)) (r.1,(r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1),r.2.2.2.2.2) ⦄ := by
  obtain ⟨⟨-,⟨ts,hts,htf⟩,-⟩,-⟩ := hl
  unfold eval.query.world.World.by_elements
  simp only [Lemma.Link.QueryGraph.kind_eq',bind_ok]
  by_cases cut : w.cut
  · simp only [A.known.core.kind.mpr cut,decide_true,↓reduceIte,
      eval.query.world.World.late_outcomes,Std.bind_assoc,uncurry,bind_ok]
    refine spec_bind (b.late_elements here paid A cut layout (previous cut) hw hts htf near hB
      (i := 0#usize) (by omega) size) ?_
    rintro ⟨result,t,g,a,next⟩ ⟨xs,ax,answer⟩
    dsimp only at answer ⊢
    rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [uncurry,spec_ok]
      exact .stopped paid ax stop rfl
    obtain ⟨⟨r,t',g',a',⟨⟩⟩,call,-⟩ := spec_imp_exists
      (late_outcomes_spec A cut fit hts htf near (show RepOf nodes h rep B from
        ⟨B,hB,ARep.Same.refl _⟩))
    unfold eval.query.world.World.late_outcomes at call
    rw [call,bind_ok] at same
    cases ok_injective same
    simp only [call,uncurry,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  have kind : ¬ W.kind = .Accepting := fun h => cut (A.known.core.kind.mp h)
  simp only [kind,decide_false,Bool.false_eq_true,↓reduceIte,Std.bind_assoc]
  have hT := thunksOf_list hts htf
  have scan := b.elements_known_loop fresh here paid A layout hw hT
    (miss := alloc.vec.Vec.new outcome.Place) (i := 0#usize) (by omega) (by omega)
    (by simp [alloc.vec.Vec.new]) (by simp)
  unfold scanKnown at scan
  unfold eval.query.world.World.elements_known
  refine spec_bind scan ?_
  rintro ⟨result,t,next⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,from_halt,bind_ok,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨⟨r,t',⟨⟩⟩,call,post⟩ := spec_imp_exists (elements_known_spec A (by unfold WorldEnsure.Fit at fit ⊢; omega) hT (below cut))
  have cap := (eval_query_world_World_elements_known hw _ length).out call
  have cost := cap.2.size
  unfold eval.query.world.World.elements_known at call
  rw [call,bind_ok] at same
  cases ok_injective same
  simp only [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok u =>
    simp only [bind_ok]
    obtain ⟨ps1,n,move,known,-⟩ := post
    refine WorldEnded.after_writes ax paid ?_
    exact b.by_elements_loop active pass (A.next move known) layout
      (budget.move A.known.core move) cap.2.caps hts htf (below cut) hB
      (hr.mono move.step.places) (i := 0#usize) (by dsimp only at cost ⊢; omega) size

end Lemma.Ir.Execution
