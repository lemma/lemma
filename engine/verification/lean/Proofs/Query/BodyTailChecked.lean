module
public import Proofs.Query.BodyFrameChecked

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

open Lists
variable {cell item header stride : Usize} {dst : heap.Heap} {t e f : Usize}

set_option maxHeartbeats 2300000 in
/-- Only products recall the outcome at the bound frame. A map instead
stores the body thunk, even when it has already been interned. -/
theorem RecordHost.body_tail (b : RecordHost host m live word entry place flag record row)
    (rows : Collector Usize host m live heap.Heap.ids cell item header stride 8)
    (here : live state prior) (paid : Passed m prior)
    {id : Usize} (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    (few : ps.length < bound) (size : 6 * h.cells.val.length + 2 ≤ bound)
    {rep : Rep} {B : ARep} (hB : RepRep nodes h rep B)
    {reads : IdSet} {el : Elems} {T : Thunk → Prop} (ht : ThunksOf nodes h el.elems T)
    {Φ : Frame} {x : Expr} (hf : FrameRep nodes h f.val Φ) (he : ExprRep nodes e.val x)
    (hb : Below w c.ann π ⟨Φ,x⟩) {product map : Bool} (exclusive : product → ¬ map) :
    bodyTail (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (steps_lists.MapBuffer.Blanket host) state W h rep reads el f e product map ⦃ r =>
      WorldEnded m live prior Halt.Stop
        (do let (out,t,g,a,d,k,_) ← bodyTail Lemma_irEvalQueryWorldRecordBuffer directIds
              Lemma_irEvalSteps_listsMapBuffer () W h rep reads el f e product map
            ok (out,t,g,a,d,k))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2.1),r.2.2.2.2.2.2) ⦄ := by
  have room := layout.room
  unfold bodyTail
  cases product
  case true =>
    have no : map = false := Bool.eq_false_iff.mpr (exclusive rfl)
    simp only [↓reduceIte,no,Bool.false_eq_true,Std.bind_assoc,uncurry]
    have hp : PlaceRep nodes h ⟨f,e⟩ ⟨Φ,x⟩ := ⟨hf,he⟩
    refine spec_bind (b.checked_recall here paid A.known.toOpen hp few layout
      (fun i => budget i _)) ?_
    rintro ⟨result,out,next⟩ ⟨xs,ax,answer⟩
    dsimp only at answer ⊢
    rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
      exact .stopped paid ax stop rfl
    simp only [try_recall_eq,same,uncurry,bind_ok]
    cases result with
    | Err err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,from_halt,bind_ok,uncurry,spec_ok]
      exact .granted ax active pass rfl
    | Ok src =>
    have P := recall_spec A hp hb
    rw [same,spec_ok] at P
    obtain ⟨ps1,n,G,K,hlr⟩ := P
    have hR := hlr.1.1
    have count := repRep_size hB
    have amount := repRep_size hR
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    refine WorldEnded.after_writes ax paid ?_
    obtain ⟨ys,bill,t1,result⟩ := b.merge.join_reps b.width hB hR (by omega) room active pass
    have ay := bill.layout layout.cells layout.start
    rcases result with ⟨dst,write,ready,through,direct⟩ | ⟨reason,write,stop⟩
    case inr =>
      simp only [write,uncurry,bind_ok,lists.allocated,from_halt,spec_ok]
      exact .stopped pass ay stop rfl
    obtain ⟨dst',joined,D,nextRep,-⟩ :=
      spec_imp_exists (rep_join_spec eqvV (eqvV_iff A.known.wf) hB hR (by omega))
    have eq := direct_copy_result (call := Rep.try_join directIds rep src.rep ()) joined
    rw [direct] at eq
    cases ok_injective eq
    simp only [write,direct,uncurry,bind_ok,lists.allocated]
    refine WorldEnded.after_writes ay pass ?_
    obtain ⟨zs,az,⟨u,reason,failed,stop⟩ | ⟨parts,t,call,init,rest⟩⟩ :=
      b.join_top ready through layout A.known.wf nextRep (by omega)
    case inl =>
      simp only [failed,uncurry,bind_ok,from_halt,spec_ok]
      exact .stopped through az stop rfl
    simp only [call,direct_empty_parts,init,uncurry,bind_ok]
    rcases rest with ⟨u,reason,failed,stop⟩ | ⟨dst2,u,write2,ordinary,alive,through2,-⟩
    case inl =>
      simp only [failed,uncurry,bind_ok,from_halt,spec_ok]
      exact .stopped through az stop rfl
    simp only [write2,ordinary,uncurry,bind_ok,spec_ok]
    exact .granted az alive through2 rfl
  simp only [Bool.false_eq_true,↓reduceIte]
  obtain ⟨zs,az,⟨u,reason,failed,stop⟩ | ⟨parts,t,call,direct,rest⟩⟩ :=
    b.join_top here paid layout A.known.wf hB (by omega)
  case inl =>
    simp only [failed,lists.allocated,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      from_halt,spec_ok]
    exact .stopped paid az stop rfl
  simp only [call,direct_empty_parts,direct,lists.allocated,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rcases rest with ⟨u,reason,failed,stop⟩ | ⟨dst,u,write,ordinary,alive,through,-⟩
  case inl =>
    simp only [failed,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped paid az stop rfl
  simp only [write,ordinary,uncurry,bind_ok]
  cases map
  case false =>
    simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted az alive through rfl
  refine WorldEnded.after_writes az paid ?_
  obtain ⟨⟨t1,h1⟩,pend,-⟩ := spec_imp_exists
    (thunk_pending_spec h e f x Φ A.known.wf A.exprs (by omega) he hf)
  obtain ⟨xs,ax,next,result⟩ := rows.pending_operand b.width alive through room layout.cells
    items (by omega) pend
  rcases result with ⟨made,active,pass⟩ | ⟨reason,failed,stop⟩
  case inr =>
    simp only [↓reduceIte,failed,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped through ax stop rfl
  simp only [↓reduceIte,made,Lemma_irEvalStepsListBuffer.pending,pend,uncurry,bind_ok]
  refine WorldEnded.after_writes ax through ?_
  have len := ht.length
  have repr := ht.choose_spec.1
  rw [idSetRep_length repr] at len
  obtain ⟨ys,bill,last,⟨added,set,ins,ready,through2,ord⟩ | ⟨reason,set,ins,stop⟩⟩ :=
    b.merge.decision_insert b.width active pass repr (bound := bound) (by omega) (by omega) t1
  all_goals have ay := bill.layout layout.cells layout.start
  case inr =>
    simp only [ins,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass ay stop rfl
  simp only [ins,direct_insert_id,ord,uncurry,bind_ok,spec_ok]
  exact .granted ay ready through2 rfl

end Lemma.Ir.Execution
