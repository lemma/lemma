module
public import Proofs.Query.DirectChildren
public import Proofs.Query.WalkFunding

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

/-- Pass the reservations of a completed stage to the remaining computation. -/
theorem WorldEnded.after_writes {α β γ ε : Type} {writes : List Event}
    {failure : storage.Stop → ε} {direct : Result (core.result.Result α ε × β)}
    {call : Result γ} {project : γ → core.result.Result α ε × β × M}
    (fits : Addressable m.bits writes) (paid : Passed m prior)
    (tail : call ⦃ r => WorldEnded m live (prior ++ writes) failure direct (project r) ⦄) :
    call ⦃ r => WorldEnded m live prior failure direct (project r) ⦄ :=
  spec_mono tail fun _ h => h.prepend fits paid

set_option maxHeartbeats 3500000 in
theorem WalkHost.row_step (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    (here : live state prior) (paid : Passed m prior)
    {C : Caps} {ctx : eval.context.Ctx} (hw : Held C ctx W heap)
    (space : held W heap + (rowChildren C + 10) ≤ bound) (budget : ReadBudget W ps R bound)
    (hS : Setup c c.ann)
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps) (hfit : WorldEnsure.Fit heap 16)
    (hnl : ¬ LeafW (c.widening c.ann) π) {k l j : Usize} {ln : Nat} (hl : NatRep l ln)
    {P : Key}
    (hT : ∀ I rs D m, AInstanceAt (c.widening c.ann) P I rs →
      c.prog.definitions[I.definition]? = some D → D.member ln = some m →
      ∃ dd, m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))
    {wk : eval.query.world.Walk} (hk : W.walks.val[k.val]? = some wk)
    (h : WalkRep nodes heap ps W.ways (c.widening c.ann) P wk) :
    eval.query.world.World.row_step (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      (steps.ApplicationBuffer.Blanket host) (eval.cells.FrameBuffer.Blanket host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      W heap k l j state ⦃ r => ReadEnded m live prior
        (W.row_step Lemma_irEvalQueryWorldRecordBuffer directIds
          Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
          (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) heap k l j ()) r ⦄ := by
  unfold ReadEnded eval.query.world.World.row_step
  simp only [vec_index_ok hk,bind_ok]
  rcases h.1 with ⟨hst,hno⟩ | ⟨⟨i,parent⟩,I,rs,hst,hi,hI,hway⟩
  · simp only [hst,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  rw [hst]
  dsimp only at hI hway ⊢

  have length := A.known.core.table.1.length_eq
  have room := layout.arrays.room
  have small := space
  unfold held at small
  obtain ⟨⟨decision,h1,⟨⟩⟩,call,o,eq,hg1,ho⟩ := spec_imp_exists
    (try_rows_place_spec hS A (hfit.mono (by omega)) hI hl)
  dsimp only at eq hg1 ho
  subst decision
  refine spec_bind (b.runtime.walk_row_place b.records.width here paid (by omega) room
    layout.arrays.cells layout.items call) ?_
  rintro ⟨res,h2,u1⟩ ⟨xs,a1,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active1,pass1,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      from_halt,spec_ok]
    exact WorldEnded.stopped paid a1 stop rfl
  cases ok_injective same
  simp only [call,uncurry,query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases o with
  | none =>
    simp only [uncurry,bind_ok,spec_ok]
    exact WorldEnded.granted a1 active1 pass1 rfl
  | some p =>
  refine WorldEnded.after_writes a1 paid ?_
  obtain ⟨M1,A1⟩ := A.grew hg1
  obtain ⟨D,member,hD,hm,hrr,hp⟩ := ho
  simp only
  have a2 := (MergeWrites.start (bound := bound) b.records.merge.wordSize).layout
    layout.arrays.cells layout.arrays.start
  obtain ⟨u2,⟨empty2,new2,active2,pass2,direct2⟩ | ⟨reason,new2,stop⟩⟩ :=
    b.records.merge.empty_decision b.records.width active1 pass1
  case inr =>
    simp only [new2,uncurry,bind_ok,
      from_halt,spec_ok]
    exact WorldEnded.stopped pass1 a2 stop rfl
  refine WorldEnded.after_writes a2 pass1 ?_
  have init2 := idSet_new_spec
  rw [direct2,spec_ok] at init2
  simp only [new2,direct_new_ids,direct2,uncurry,bind_ok]
  refine spec_bind (b.records.checked_insert_id active2 pass2 A1.known.core hp
    (PlacesOf.empty init2) (by omega) layout.arrays) ?_
  rintro ⟨res3,W2,own,u3⟩ ⟨xs3,a3,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active3,pass3,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped pass2 a3 stop rfl
  obtain ⟨⟨r,w2,ids,⟨⟩⟩,run3,last⟩ := (bind_eq_ok ..).mp same
  cases ok_injective last
  simp only [run3,uncurry,bind_ok]
  cases res3 with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact WorldEnded.granted a3 active3 pass3 rfl
  | Ok val3 =>
  simp only [bind_ok]
  refine WorldEnded.after_writes a3 pass2 ?_
  have ins : Lemma.Link.WorldStorage.directInsert W p empty2 = ok (.Ok val3,W2,own) := by
    simp only [Lemma.Link.WorldStorage.directInsert,run3,uncurry,bind_ok]
  have sem := insert_id_spec A1 hp (into := empty2) (PlacesOf.empty init2)
  rw [ins,spec_ok] at sem
  obtain ⟨ps2,n2,M2,K2,hown⟩ := sem
  dsimp only at M2 K2
  have A2 := A1.next M2 K2
  have grow := (post_iff.mp (eval_query_world_World_try_rows_place W heap i l) _ call).1
  have growth : h1.cells.val.length ≤ heap.cells.val.length + 2 := grow.size
  have fit2 := (post_iff.mp (Link_WorldStorage_directInsert (hw.mono grow.cells) p empty2) _ ins).1.2
  have size2 : held W2 h1 ≤ held W h1 + 1 := fit2.size
  have len2 := K2.core.table.1.length_eq
  unfold held at size2
  have a4 := (MergeWrites.start (bound := bound) b.records.merge.wordSize).layout
    layout.arrays.cells layout.arrays.start
  obtain ⟨u4,⟨empty4,new4,active4,pass4,direct4⟩ | ⟨reason,new4,stop⟩⟩ :=
    b.records.merge.empty_decision b.records.width active3 pass3
  case inr =>
    simp only [new4,uncurry,bind_ok,
      from_halt,spec_ok]
    exact WorldEnded.stopped pass3 a4 stop rfl
  refine WorldEnded.after_writes a4 pass3 ?_
  have init4 := idSet_new_spec
  rw [direct4,spec_ok] at init4
  simp only [new4,direct_new_ids,direct4,uncurry,bind_ok]
  refine spec_bind (b.records.walk_row_children b.runtime b.reached b.pairs active4 pass4 hS A2
    ((hfit.grew hg1).mono (by omega)) hnl hi (s := ⟨i,empty4⟩) (heapExtends_instance hg1.1 hI)
    (PlacesOf.empty init4) hl (fun D m hD hm _ => hT I rs D m hi hD hm) (some j)
    (by omega) (by omega) layout.arrays (budget.move A.known.core (M1.trans M2))
    layout.items layout.reached layout.pairBytes) ?_
  rintro ⟨res5,W3,h3,u5⟩ ⟨xs5,a5,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active5,pass5,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped pass4 a5 stop rfl
  obtain ⟨⟨r,w3,h0,⟨⟩⟩,run5,last⟩ := (bind_eq_ok ..).mp same
  cases ok_injective last
  simp only [run5,uncurry,bind_ok]
  cases res5 with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact WorldEnded.granted a5 active5 pass5 rfl
  | Ok val5 =>
  simp only [bind_ok]
  refine WorldEnded.after_writes a5 pass4 ?_
  have row : Lemma.Link.WorldStorage.directRows W2 h1 ⟨i,empty4⟩ l (some j) = ok (.Ok val5,W3,h3) := by
    simp only [Lemma.Link.WorldStorage.directRows,run5,uncurry,bind_ok]
  have kids := row_children_spec hS A2 ((hfit.grew hg1).mono (by omega)) hnl hi
    (s := ⟨i,empty4⟩) (heapExtends_instance hg1.1 hI) (PlacesOf.empty init4)
    hl (fun D m hD hm _ => hT I rs D m hi hD hm) (some j)
  rw [row,spec_ok] at kids
  obtain ⟨ps3,n3,M3,K3,hg3,hsame3,hkids,-⟩ := kids
  dsimp only at K3 hkids
  have fit3 := (post_iff.mp (Link_WorldStorage_directRows fit2.caps ⟨i,empty4⟩ l (some j)) _ row).1.2
  have size3 : held W3 h3 ≤ held W2 h1 + (rowChildren C + 5) := fit3.size
  unfold held at size3
  refine spec_bind (b.child_state layout active5 pass5 K3.core (by unfold held; omega) hkids parent) ?_
  rintro ⟨res6,W4,u6⟩ ⟨xs6,a6,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active6,pass6,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped pass5 a6 stop rfl
  obtain ⟨⟨r,w4,⟨⟩⟩,run6,last⟩ := (bind_eq_ok ..).mp same
  cases ok_injective last
  simp only [run6,uncurry,bind_ok]
  cases res6 with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact WorldEnded.granted a6 active6 pass6 rfl
  | Ok val6 =>
  simp only [bind_ok]
  refine WorldEnded.after_writes a6 pass5 ?_
  have fit4 := (post_iff.mp (eval_query_world_World_state_of fit3.caps parent val5.deref) _ run6).2
  have size4 : held W4 h3 ≤ held W3 h3 + 1 := fit4.size
  unfold held at size4
  have a7 := (MergeWrites.start (bound := bound) b.records.merge.wordSize).layout
    layout.arrays.cells layout.arrays.start
  obtain ⟨u7,⟨empty7,new7,active7,pass7,direct7⟩ | ⟨reason,new7,stop⟩⟩ :=
    b.records.merge.empty_decision b.records.width active6 pass6
  case inr =>
    simp only [new7,uncurry,bind_ok,
      from_halt,spec_ok]
    exact WorldEnded.stopped pass6 a7 stop rfl
  have init7 := idSet_new_spec
  rw [direct7,spec_ok] at init7
  simp only [new7,direct_new_ids,direct7,uncurry,bind_ok]

  refine WorldEnded.after_writes a7 pass6 ?_
  have one : 1 < bound := by omega
  have two : 2 ≤ Usize.max := by omega
  have inserted : ∀ (b : Bool) (dst : IdSet), empty7.insert wk.lists = ok (b,dst) →
      IdSetRep dst [wk.lists.val] := by
    intro flag dst eq
    have r := idSet_insert_spec init7 wk.lists two
    rw [eq,spec_ok] at r
    simpa using r.2
  obtain ⟨xs8,bill8,u8,⟨flag8,dst8,insert8,active8,pass8,ordinary8⟩ |
      ⟨reason,dst8,insert8,stop⟩⟩ := b.records.merge.decision_insert b.records.width
    active7 pass7 init7 (bound := bound) (by simp; omega) (by simp; omega) wk.lists
  all_goals have a8 := bill8.layout layout.arrays.cells layout.arrays.start
  case inr =>
    simp only [insert8,uncurry,bind_ok,
      from_halt,spec_ok]
    exact WorldEnded.stopped pass7 a8 stop rfl
  simp only [insert8,direct_insert_id,ordinary8,uncurry,bind_ok]
  refine WorldEnded.after_writes a8 pass7 ?_
  obtain ⟨xs9,bill9,u9,⟨flag9,dst9,insert9,active9,pass9,ordinary9⟩ |
      ⟨reason,dst9,insert9,stop⟩⟩ := b.records.merge.decision_insert b.records.width
    active8 pass8 (inserted flag8 dst8 ordinary8) (bound := bound) (by simp; omega) (by simp; omega) parent
  all_goals have a9 := bill9.layout layout.arrays.cells layout.arrays.start
  case inr =>
    simp only [insert9,uncurry,bind_ok,
      from_halt,spec_ok]
    exact WorldEnded.stopped pass8 a9 stop rfl
  simp only [insert9,ordinary9,uncurry,bind_ok]
  refine WorldEnded.after_writes a9 pass8 ?_
  refine spec_bind (SlotsAt.walk_way b.ways b.records.width active9 pass9 own dst9
    (by omega) room layout.routes) ?_
  rintro ⟨decision,W5,u10⟩ ⟨xs10,a10,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active10,pass10,same⟩ | ⟨reason,rfl,stop,-⟩
  · obtain ⟨⟨r,w5,⟨⟩⟩,run10,last⟩ := (bind_eq_ok ..).mp same
    cases ok_injective last
    cases decision <;> simp only [run10,uncurry,bind_ok,from_halt,spec_ok] <;>
      exact WorldEnded.granted a10 active10 pass10 rfl
  · simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped pass9 a10 stop rfl

end Lemma.Ir.Execution
