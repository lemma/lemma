module
public import Proofs.Query.WalkGrowth

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists Lemma.Ir.QuerySimGiven Lemma.Link.WorldSupplies

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

set_option maxHeartbeats 1600000 in
/-- Each row dependency is recalled before the child scan. A miss or
    refusal ends the walk without authorising a later write. -/
theorem RecordHost.walk_row_children (b : RecordHost host m live word entry place flag record slot)
    (runtime : StrictHost host m live)
    (slots : SlotsAt eval.query.world.Reached host m live stride)
    (pairs : SlotsAt (Usize × Option outcome.Place) host m live pair)
    (here : live state prior) (paid : Passed m prior)
    (hS : Setup c c.ann) (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps)
    (hfit : WorldEnsure.Fit heap 32) (hnl : ¬ LeafW (c.widening c.ann) π) {P : Key} {I : Instance}
    {rs : List Place} (hi : AInstanceAt (c.widening c.ann) P I rs)
    {s : eval.query.world.Reached} (hs : InstanceRep nodes heap s.«instance».val I)
    {S0 : Place → Prop} (hr : PlacesOf ps s.reads S0) {l : Usize} {ln : Nat} (hl : NatRep l ln)
    (hT : ∀ D member, c.prog.definitions[I.definition]? = some D → D.member ln = some member →
      (c.widening c.ann).RowsRead I ln member → ∃ dd,
        member.ty = .list (.inst {dd}) ∨ member.ty = .list (.row dd))
    (k : Option Usize) (few : ps.length + 2 < bound) (space : heap.cells.val.length + 2 ≤ bound)
    (layout : RecordLayout m place flag record slot bound) (budget : ReadBudget W ps R bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1)) (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (one : pair.val < 2 ^ (m.bits - 1)) :
    try_row_children (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      (steps.ApplicationBuffer.Blanket host) (eval.cells.FrameBuffer.Blanket host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      W heap s l k state ⦃ r => ReadEnded m live prior
        (try_row_children Lemma_irEvalQueryWorldRecordBuffer directIds
          Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
          (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) W heap s l k ()) r ⦄ := by
  obtain ⟨⟨decision,h1,⟨⟩⟩,call,o,eq,hg1,ho⟩ := spec_imp_exists
    (try_rows_place_spec hS A (hfit.mono (by omega)) hs hl)
  dsimp only at eq hg1 ho
  subst decision
  unfold ReadEnded try_row_children
  refine spec_bind (runtime.walk_row_place b.width here paid (by omega) layout.room layout.cells items call) ?_
  rintro ⟨res,h2,u⟩ ⟨xs,a,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      from_halt,spec_ok]
    exact WorldEnded.stopped paid a stop rfl
  cases ok_injective same
  simp only [call,uncurry,query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases o with
  | none =>
    simp only [uncurry,bind_ok,spec_ok]
    exact WorldEnded.granted a active pass rfl
  | some p =>
  obtain ⟨M1,A1⟩ := A.grew hg1
  obtain ⟨D,member,hD,hm,hrr,hp⟩ := ho
  obtain ⟨dd,hty⟩ := hT D member hD hm hrr
  have hleaf := list_leaf hS hi hD hm hrr hty
  refine spec_bind (b.checked_recall active pass A1.known.toOpen hp (by omega) layout
    (fun j => budget j _)) ?_
  rintro ⟨decision,W1,u1⟩ ⟨ys,cy,read⟩
  dsimp only at read ⊢
  rcases read with ⟨active1,pass1,same1⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.prepend (.stopped pass cy stop rfl) a paid
  have first := recall_spec A1 hp (below_leaf hnl (Late.goodP_whole.mpr hleaf.1) hleaf.2
    (reach_within hS hi (some _) _ _))
  rw [same1,spec_ok] at first
  simp only [try_recall_eq,same1,uncurry,bind_ok]
  cases decision with
  | Err err =>
    simp only [from_halt,uncurry,bind_ok,spec_ok]
    exact WorldEnded.prepend (.granted cy active1 pass1 rfl) a paid
  | Ok val =>
  obtain ⟨ps1,n,M2,K2,hrec⟩ := first
  dsimp only at M2 K2 hrec
  have grow1 := recall_growth A1.known.core hp same1
  rw [K2.core.finishedLen] at grow1
  have A2 := A1.next M2 K2
  simp only [bind_ok]
  refine spec_bind (b.checked_rule_id active1 pass1 K2.core hp (by omega) layout) ?_
  rintro ⟨decision,W2,u2⟩ ⟨zs,cz,ruled⟩
  dsimp only at ruled ⊢
  rcases ruled with ⟨active2,pass2,same2⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.prepend (WorldEnded.prepend (.stopped pass1 cz stop rfl) cy pass) a paid
  have second := rule_id_spec A2 hp
  rw [same2,spec_ok] at second
  simp only [try_rule_eq,same2,uncurry,bind_ok]
  cases decision with
  | Err err =>
    simp only [from_halt,uncurry,bind_ok,spec_ok]
    exact WorldEnded.prepend (WorldEnded.prepend (.granted cz active2 pass2 rfl) cy pass) a paid
  | Ok lid =>
  obtain ⟨ps2,n2,M3,K3,hlid⟩ := second
  dsimp only at M3 K3 hlid
  have grow2 := rule_growth K2.core hp same2
  rw [K3.core.finishedLen] at grow2
  obtain ⟨base,baseRun,hbase⟩ := spec_imp_exists (gv_instance_path (heapExtends_instance hg1.1 hs))
  obtain ⟨⟨key,heap2⟩,push,hg2,hkey⟩ := spec_imp_exists
    (Apply.path_push_grew (Machine.gvInternAt_of A.exprs) (s := .Label l) (g := .label ln)
      hg1.2.1 ((hfit.grew hg1).room (by omega)) hbase hl)
  dsimp only at hg2 hkey
  have size := hg1.2.2.1
  obtain ⟨ws,cw,v,extended⟩ := runtime.collect.single (length := 0)
    (d := .PathPush base (.Label l)) b.width active2 pass2 trivial
      (by have := layout.room; omega) (show h1.cells.val.length ≤ bound by omega) push
  have bill := cw.layout layout.cells items
  rcases extended with ⟨write,active3,pass3⟩ | ⟨reason,write,stop⟩
  case inr =>
    simp only [bind_ok,baseRun,steps.ApplicationBuffer.Blanket.extend,eval.heap.Heap.try_path_push,
      write,uncurry,from_halt,spec_ok]
    exact WorldEnded.prepend (WorldEnded.prepend (WorldEnded.prepend
      (.stopped pass2 bill stop rfl) cz pass1) cy pass) a paid
  simp only [bind_ok,baseRun,steps.ApplicationBuffer.Blanket.extend,eval.heap.Heap.try_path_push,
    write,uncurry,Lemma_irEvalStepsApplicationBuffer.extend,push]
  obtain ⟨ts,hts,hels⟩ := hrec.1.2.1
  have elemCount : val.elems.items.val.length ≤ h1.cells.val.length := by
    rw [idSetRep_length hts]
    apply nodup_lt_length hts.2.1
    intro u hu
    obtain ⟨t,-,rep⟩ := QuerySearch.forall₂_mem_left hels hu
    exact Lemma.Link.ThunkRep.lt rep
  have hels' := hels.imp fun _ _ h => heapExtends_thunk hg2.1 h
  rw [← hts.1] at hels'
  obtain ⟨fb,hfb,hrq⟩ := rowsRead_given hS hi hD hm hrr
  have ready : ∀ t ∈ val.elems.items.val, ∃ x, ThunkRep nodes heap2 t.val (.ready x) := by
    intro t ht
    obtain ⟨th,mem,rep⟩ := QuerySearch.forall₂_mem_left hels' (List.mem_map_of_mem (f := (·.val)) ht)
    have fromMember := (Late.elemFrom_whole _).mp ((hrec.2.1.elems th).mpr (Or.inl mem))
    rw [hfb] at fromMember
    obtain ⟨x,hx,-⟩ := RKP.given_elem (Φ := I.frame ln) hD hm hrr.1 hrq hty fromMember
    exact ⟨x,hx ▸ rep⟩
  refine spec_mono (b.merge.walk_row_loop slots pairs b.width active3 pass3 hg2.2.1
    K3.core.placesRoom W2 s.«instance» ((hr.mono M2.step.places).mono M3.step.places)
    hkey k hlid val ready (C := fun _ _ => False) (Kids.none (by simp))
    (by simp; omega) (by omega) layout.room layout.cells layout.start bytes one) ?_
  exact fun z later => WorldEnded.prepend (WorldEnded.prepend (WorldEnded.prepend
    (WorldEnded.prepend later bill pass2) cz pass1) cy pass) a paid

end Lemma.Ir.Execution
