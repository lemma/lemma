module
public import Proofs.Query.WalkChecked
public import Proofs.Query.UnitSizeChecked
public import Proofs.Query.SizeWalk

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Link.PathsSpec


open Lemma.Link.Lists Lemma.Ir.QuerySimGiven

set_option maxHeartbeats 2400000 in
theorem WalkHost.checked_unit (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    {width : Usize} (slots : SlotsAt eval.query.world.Walk host m live width)
    (size : width.val ≤ 96) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {C : Caps} {ctx : eval.context.Ctx}
    (hS : Setup c c.ann) (hrep : c.Fits)
    (hnl : ¬ LeafW (c.widening c.ann) π) {f : Key × Nat × Nat × Int}
    (hok : UnitOk nodes c f)
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps)
    (hw : Held C ctx W heap)
    (space : held W heap + walkSteps C + 4 ≤ bound)
    (budget : ReadBudget W ps R bound) (here : live state prior) (paid : Passed m prior)
    {path measure unit : Usize} (hf : NamedRep heap (path,measure,unit) f)
    (hp : PathIn heap.cells.val C.path path.val) (depth : f.1.length ≤ C.path) :
      eval.query.world.World.try_unit_reads_of
      (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      (eval.steps.ApplicationBuffer.Blanket host)
      (eval.cells.FrameBuffer.Blanket host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) (paths.PathBuffer.Blanket host)
      W heap path measure unit state ⦃ z => ReadEnded m live prior
        (eval.query.world.World.try_unit_reads_of
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer
      W heap path measure unit ()) z ⦄ := by
  obtain ⟨⟨d,hsite⟩,hnode⟩ := hok
  obtain ⟨pathRep,hm,hu⟩ := hf
  dsimp only at pathRep hm hu
  have ht := rowsTyped_of_site hS hsite
  have lower := Nat.mul_le_mul_right (rowChildren C + 10) depth
  have enough := space
  unfold walkSteps at enough
  unfold ReadEnded eval.query.world.World.try_unit_reads_of
  refine spec_bind (b.checked_walk layout slots size cells hS hrep hnl ht A hw (by omega)
    budget here paid pathRep) ?_
  rintro ⟨res,t,g,s⟩ ⟨xs,a,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨here1,pass1,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped paid a stop rfl
  change directWalk W heap path = ok (res,t,g) at same
  have walk := walk_spec hS hrep A hnl ht pathRep
  rw [same,spec_ok] at walk
  have cost := post_iff.mp (Link_WorldStorage_directWalk hw path hp) _ same
  simp only [try_walk_eq,same,uncurry,bind_ok]
  cases res with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_halt,uncurry,bind_ok,spec_ok]
    exact .granted a here1 pass1 rfl
  | Ok k =>
  obtain ⟨qs,n,M1,K1,_,wk,hk,hwk⟩ := walk
  dsimp only at M1 K1 hk hwk
  have A1 := A.next M1 K1
  have hN := K1.core.nodesEq
  obtain ⟨e,expr,he⟩ := spec_imp_exists (TableSpec.size_of_expr_rep
    (A1.env (stage_wide hS)).agree.tables hm hu (by rw [hN]; exact hnode))
  rw [hN] at he
  have len := K1.core.table.1.length_eq
  have small : held t g ≤ held W heap + (walkSteps C + 1) := cost.2.size
  unfold held at small space
  have room := layout.arrays.room
  simp only [core.result.Result.Insts.CoreOpsTry.branch,expr,bind_ok]
  refine WorldEnded.after_writes a paid ?_
  have init := (MergeWrites.start (bound := bound) b.records.merge.wordSize).layout
    layout.arrays.cells layout.arrays.start
  obtain ⟨s2,⟨own,new,here2,pass2,direct⟩ | ⟨reason,new,stop⟩⟩ :=
    b.records.merge.empty_decision b.records.width here1 pass1
  case inr =>
    simp only [new,uncurry,query.astep.lists.allocated,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped pass1 init stop rfl
  refine WorldEnded.after_writes init pass1 ?_
  obtain ⟨s3,⟨before,new2,here3,pass3,direct2⟩ | ⟨reason,new2,stop⟩⟩ :=
    b.records.merge.empty_decision b.records.width here2 pass2
  case inr =>
    simp only [new,new2,uncurry,query.astep.lists.allocated,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped pass2 init stop rfl
  refine WorldEnded.after_writes init pass2 ?_
  rw [direct,ok.injEq] at direct2
  subst before
  have empty := idSet_new_spec
  rw [direct,spec_ok] at empty
  simp only [new,new2,direct_new_ids,direct,uncurry,query.astep.lists.allocated,vec_index_ok hk,bind_ok]
  obtain ⟨ys,bill,s4,⟨added,dst,insert,here4,pass4,ordinary⟩ | ⟨reason,dst,insert,stop⟩⟩ :=
    b.records.merge.decision_insert b.records.width here3 pass3 empty (bound := bound)
      (by simp; omega) (by simp; omega) wk.lists
  all_goals have fits := bill.layout layout.arrays.cells layout.arrays.start
  case inr =>
    simp only [insert,uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped pass3 fits stop rfl
  refine WorldEnded.after_writes fits pass3 ?_
  simp only [insert,direct_insert_id,ordinary,uncurry,bind_ok]
  rcases hwk.1 with ⟨hst,hno⟩ | ⟨⟨i,parent⟩,I,rs,hst,hi,hI,hway⟩
  · rw [hst]
    simp only
    refine spec_bind (SlotsAt.walk_way b.ways b.records.width here4 pass4 own dst (W := t)
      (by omega) room layout.routes) ?_
    rintro ⟨r,t1,last⟩ ⟨vs,cv,result⟩
    dsimp only at result ⊢
    rcases result with ⟨done,through,same⟩ | ⟨reason,rfl,stop,-⟩
    · obtain ⟨⟨r1,w1,⟨⟩⟩,run,endEq⟩ := (bind_eq_ok ..).mp same
      cases ok_injective endEq
      simp only [run,uncurry,bind_ok,spec_ok]
      exact .granted cv done through rfl
    · simp only [uncurry,spec_ok]
      exact WorldEnded.stopped pass4 cv stop rfl
  · rw [hst]
    dsimp only at hI ⊢
    refine spec_bind (b.records.checked_size_read b.runtime here4 pass4 A1 hI he
      (PlacesOf.empty empty) (by omega) (by omega) layout.arrays layout.items) ?_
    rintro ⟨out,t2,g2,ids,s5⟩ ⟨us,cu,result⟩
    dsimp only at result ⊢
    rcases result with ⟨here5,pass5,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [uncurry,bind_ok,from_halt,spec_ok]
      exact WorldEnded.stopped pass4 cu stop rfl
    simp only [try_size_eq,same,uncurry,bind_ok]
    cases out with
    | Err err =>
      simp only [from_halt,uncurry,bind_ok,spec_ok]
      exact WorldEnded.granted cu here5 pass5 rfl
    | Ok val =>
    refine WorldEnded.after_writes cu pass4 ?_
    have cap := post_iff.mp (Link_WorldStorage_directSize cost.2.caps i e own) _ same
    have grow : held t2 g2 ≤ held t g + 2 := cap.1.2.size
    unfold held at grow
    have seen := idSet_insert_spec empty wk.lists (by simp; omega)
    rw [ordinary,spec_ok] at seen
    simp only [List.not_mem_nil,↓reduceIte] at seen
    obtain ⟨zs,charge,s6,⟨flag,more,ins,here6,pass6,ord⟩ | ⟨reason,more,ins,stop⟩⟩ :=
      b.records.merge.decision_insert b.records.width here5 pass5 seen.2 (bound := bound)
        (by simp; omega) (by simp; omega) parent
    all_goals have cz := charge.layout layout.arrays.cells layout.arrays.start
    case inr =>
      simp only [ins,uncurry,bind_ok,from_halt,spec_ok]
      exact WorldEnded.stopped pass5 cz stop rfl
    refine WorldEnded.after_writes cz pass5 ?_
    simp only [ins,direct_insert_id,ord,uncurry,bind_ok]
    refine spec_bind (SlotsAt.walk_way b.ways b.records.width here6 pass6 ids more (W := t2)
      (by omega) room layout.routes) ?_
    rintro ⟨r,t3,last⟩ ⟨vs,cv,result⟩
    dsimp only at result ⊢
    rcases result with ⟨done,through,same⟩ | ⟨reason,rfl,stop,-⟩
    · obtain ⟨⟨r1,w1,⟨⟩⟩,run,endEq⟩ := (bind_eq_ok ..).mp same
      cases ok_injective endEq
      simp only [run,uncurry,bind_ok,spec_ok]
      exact .granted cv done through rfl
    · simp only [uncurry,spec_ok]
      exact WorldEnded.stopped pass6 cv stop rfl

end Lemma.Ir.Execution
