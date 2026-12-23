module
public import Proofs.Query.BodyTailChecked
public import Proofs.Query.RuleReadWrites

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

set_option maxHeartbeats 2600000 in
/-- Each body reads the list before constructing the unknown-element
frame. Both read IDs and both frame writes precede the operator result. -/
theorem RecordHost.body_core (b : RecordHost host m live word entry place flag record row)
    (rows : Collector Usize host m live heap.Heap.ids cell item header stride 8)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) {Φ : Frame} {x l body : Expr} {id : Usize}
    (A : WorldEnsure.At nodes c w R E id.val ⟨Φ,x⟩ pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    (space : held W h + 4 ≤ bound) (size : 6 * (h.cells.val.length + 2) + 2 ≤ bound)
    {rep : Rep} {B : ARep} (hB : RepRep nodes h rep B)
    {reads : IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S)
    {el : Elems} {T : Thunk → Prop} (ht : ThunksOf nodes h el.elems T)
    (hbo : x.bodyOp? = some (l,body)) {ul ub : Usize}
    (hul : ExprRep nodes ul.val l) (hub : ExprRep nodes ub.val body)
    {pb mb : Bool} (exclusive : pb → ¬ mb) :
    bodyCore (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (steps_lists.MapBuffer.Blanket host) state W h pi rep reads el ul ub pb mb ⦃ r =>
      WorldEnded m live prior Halt.Stop
        (do let (out,t,g,a,d,k,_) ← bodyCore Lemma_irEvalQueryWorldRecordBuffer directIds
              Lemma_irEvalSteps_listsMapBuffer () W h pi rep reads el ul ub pb mb
            ok (out,t,g,a,d,k))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2.1),r.2.2.2.2.2.2) ⦄ := by
  have room := layout.room
  have H := hS.fam.ranked
  have hp := A.rep
  have hlp : PlaceRep nodes h { pi with expr := ul } ⟨Φ,l⟩ := ⟨hp.1,hul⟩
  have hbl := below_operand H A.good (Or.inl (by simp [hbo] : x.bodyOp?.map (·.1) = some l))
  have few : ps.length < bound := by
    have := A.known.core.table.1.length_eq
    unfold held at space
    omega
  unfold bodyCore
  simp only [Std.bind_assoc,uncurry]
  refine spec_bind (b.checked_recall here paid A.known.toOpen hlp few layout
    (fun i => budget i _)) ?_
  rintro ⟨result,W1,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨live1,pass1,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  simp only [try_recall_eq,same,uncurry,bind_ok]
  cases result with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_halt,bind_ok,uncurry,spec_ok]
    exact .granted ax live1 pass1 rfl
  | Ok src =>
  have P := recall_spec A hlp hbl
  rw [same,spec_ok] at P
  obtain ⟨ps1,n,G,K,hlr⟩ := P
  dsimp only at G K hlr
  have cap1 := (Link_WorldStorage_directRecall caps _).out same
  have cost1 := cap1.2.2.size
  dsimp only at cost1
  obtain ⟨top,test,isTop⟩ := spec_imp_exists (rep_is_top_spec hlr.1.1)
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,test]
  cases top
  case false =>
    simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted ax live1 pass1 rfl
  have htop : (R ⟨Φ,l⟩).rep.isTop = true := by
    obtain ⟨P,hP⟩ := isTop.mp rfl
    rw [hP]; rfl
  have hbb := below_body H A.good hbo ((Lemma.Ir.AbsStep.rep_isTop hlr.2.1).mp htop)
  have few1 : ps1.length < bound := by
    have := K.core.table.1.length_eq
    unfold held at space cost1
    omega
  have A1 := A.next G K
  have read1 := hr.mono G.step.places
  simp only [↓reduceIte,Std.bind_assoc,uncurry]
  refine WorldEnded.after_writes ax paid ?_
  refine spec_bind (b.checked_insert_id live1 pass1 K.core hlp read1 few1 layout) ?_
  rintro ⟨result,W2,reads1,s2⟩ ⟨ys,ay,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨live2,pass2,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass1 ay stop rfl
  obtain ⟨⟨r,t,d⟩,call,post⟩ := spec_imp_exists (insert_id_spec A1 hlp read1)
  simp only [try_insert_eq,call,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  simp only [try_insert_eq,call,bind_ok,uncurry]
  cases r with
  | Err err =>
    simp only [from_halt,bind_ok,uncurry,spec_ok]
    exact .granted ay live2 pass2 rfl
  | Ok _ =>
  obtain ⟨ps2,n2,G2,K2,seen⟩ := post
  dsimp only at G2 K2 seen
  have cap2 := (Link_WorldStorage_directInsert cap1.2.2.caps _ _).out call
  have cost2 := cap2.1.2.size
  dsimp only at cost2
  have A2 := A1.next G2 K2
  obtain ⟨⟨lt,h1⟩,pend,g1,hlt⟩ := spec_imp_exists
    (thunk_pending_spec h ul pi.frame l Φ A2.known.wf A.exprs (by omega) hul hp.1)
  dsimp only at g1 hlt
  refine WorldEnded.after_writes ay pass1 ?_
  obtain ⟨zs,az,s3,first⟩ := rows.pending_operand b.width live2 pass2 room layout.cells
    items (by omega) pend
  rcases first with ⟨made,live3,pass3⟩ | ⟨reason,failed,stop⟩
  case inr =>
    simp only [failed,lists.allocated,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass2 az stop rfl
  simp only [made,Lemma_irEvalStepsListBuffer.pending,pend,lists.allocated,uncurry,bind_ok]
  have len1 := g1.2.2.1
  have hp1 := heapExtends_place g1.1 hp
  obtain ⟨⟨bf,h2⟩,extend,g2,hbf⟩ := spec_imp_exists
    (frame_extend_spec h1 pi.frame pi.expr lt 0#usize Φ x _ 0 g1.2.1 A.exprs
      (by omega) hp1.1 hp1.2 hlt ⟨rfl,by unfold wordLimit; norm_num⟩)
  dsimp only at g2 hbf
  refine WorldEnded.after_writes az pass2 ?_
  obtain ⟨us,au,s4,second⟩ := rows.body_frame b.width live3 pass3 room layout.cells
    items (by omega) (pi := pi) hp1.1 extend
  rcases second with ⟨boundFrame,live4,pass4⟩ | ⟨reason,failed,stop⟩
  case inr =>
    simp only [failed,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass3 au stop rfl
  simp only [boundFrame,Lemma_irEvalSteps_listsMapBuffer.bind,extend,uncurry,bind_ok]
  have grow := g1.trans g2
  have len := grow.2.2.1
  obtain ⟨G3,A3⟩ := A2.grew grow
  have hbp : PlaceRep nodes h2 { frame := bf, expr := ub } (bodyPlace ⟨Φ,x⟩ l body) :=
    ⟨hbf,hub⟩
  have few2 : ps2.length < bound := by
    have := K2.core.table.1.length_eq
    unfold held at space cost1 cost2
    omega
  have read2 := seen.mono G3.step.places
  refine WorldEnded.after_writes au pass3 ?_
  refine spec_bind (b.checked_insert_id live4 pass4 A3.known.core hbp read2 few2 layout) ?_
  rintro ⟨result,W3,reads2,s5⟩ ⟨vs,av,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨live5,pass5,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass4 av stop rfl
  obtain ⟨⟨r,t,d⟩,call3,post⟩ := spec_imp_exists (insert_id_spec A3 hbp read2)
  simp only [try_insert_eq,call3,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  simp only [try_insert_eq,call3,bind_ok,uncurry]
  cases r with
  | Err err =>
    simp only [from_halt,bind_ok,uncurry,spec_ok]
    exact .granted av live5 pass5 rfl
  | Ok _ =>
  obtain ⟨ps3,n3,G4,K4,-⟩ := post
  dsimp only at G4 K4
  have cap3 := (Link_WorldStorage_directInsert (cap2.1.2.caps.mono grow.1.1) _ _).out call3
  have cost3 := cap3.1.2.size
  dsimp only at cost3
  have few3 : ps3.length < bound := by
    have := K4.core.table.1.length_eq
    unfold held at space cost1 cost2 cost3
    omega
  have B3 := (((budget.move A.known.core G).move K.core G2).move K2.core G3).move A3.known.core G4
  simp only [bind_ok]
  refine WorldEnded.after_writes av pass4 ?_
  exact b.body_tail rows live5 pass5 (A3.next G4 K4) layout items B3 few3 (by omega)
    (WorldMono.repRep_mono grow.1 hB) (ht.mono grow.1) hbf hub hbb exclusive

end Lemma.Ir.Execution
