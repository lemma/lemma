module
public import Proofs.Query.GlobalRowsChecked
public import Proofs.Query.GlobalMarks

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
open Globals

/-- Only the first declaration of a label can contribute a row, and only
    when its type leads to a target. All other declarations leave the host untouched. -/
theorem WalkHost.global_rows (b : WalkHost host m live word entry place flag record slot stride pair way)
    (here : live state prior) (paid : Passed m prior)
    (hS : Setup c c.ann) (hrep : c.Fits)
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps)
    (hfit : WorldEnsure.Fit heap 0) (hnl : ¬ LeafW (c.widening c.ann) π) {P : Key} {I : Instance}
    {rs : List Place} (hi : AInstanceAt (c.widening c.ann) P I rs)
    {i mi : Usize} (hI : InstanceRep nodes heap i.val I)
    {D : Definition} (hD : c.prog.definitions[I.definition]? = some D)
    (hmi : mi.val < D.members.length) (leads : Slice Bool)
    {mine : IdSet} {T : Place → Prop} (hm : PlacesOf ps mine T)
    {C : Caps} {ctx : context.Ctx} (hw : Held C ctx W heap)
    (space : held W heap + 6 ≤ bound) (budget : ReadBudget W ps R bound)
    (layout : WalkLayout m place flag record slot stride pair way bound) :
    W.global_rows (RoundBuffer.Blanket host) heap i mi leads mine state ⦃ r =>
      VisitEnded m live prior (W.global_rows Lemma_irEvalQueryWorldRoundBuffer heap i mi leads mine ()) r ⦄ := by
  have hag := (A.env (stage_wide hS)).agree
  obtain ⟨dd,get,hdd⟩ := spec_imp_exists (gv_instance_definition hI)
  have hdd' : dd.val = I.definition := hdd.1
  obtain ⟨⟨lab,lead,first⟩,atMember,mm,hmm,hlab,hlead,hfirst⟩ := spec_imp_exists
    (member_at_spec hag.prog hag.tables dd mi (D := D) (by rw [hdd']; exact hD) hmi leads)
  dsimp only at hlab hlead hfirst
  unfold VisitEnded eval.query.world.World.global_rows
  simp only [get,atMember,bind_ok,uncurry]
  cases first <;> cases lead
  all_goals simp only [ite_true,Bool.false_eq_true,ite_false,eval.query.world.World.first_rows,
    bind_ok,uncurry,spec_ok]
  · exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  · exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  · exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hmem : D.member lab.val = some mm := by
    unfold Definition.member
    rw [hlab,List.find?_eq_bind_findIdx?_getElem?,hfirst.mp rfl]
    exact hmm
  have hl : NatRep lab lab.val := by
    refine ⟨rfl, ?_⟩
    rw [hlab]
    exact ((hrep.1.2.1.2.2.1 D (List.mem_of_getElem? hD)).1 mm (List.mem_of_getElem? hmm)).1
  have small := space
  unfold held at small
  obtain ⟨⟨decision,h1,⟨⟩⟩,call,o,eq,hg1,ho⟩ := spec_imp_exists
    (try_rows_place_spec hS A (hfit.mono (by omega)) hI hl)
  dsimp only at eq hg1 ho
  subst decision
  refine spec_bind (b.runtime.walk_row_place b.records.width here paid (by omega)
    layout.arrays.room layout.arrays.cells layout.items call) ?_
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
  obtain ⟨D',member,hD',hm',_,hp⟩ := ho
  have grow := (post_iff.mp (eval_query_world_World_try_rows_place W heap i lab) _ call).1
  have growth : h1.cells.val.length ≤ heap.cells.val.length + 2 := grow.size
  refine b.lead_rows active1 pass1 hS A1 ((hfit.grew hg1).mono (by omega)) hnl hi
    (heapExtends_instance hg1.1 hI) hl ?_ hp hm (hw.mono grow.cells) (by unfold held; omega)
    (budget.move A.known.core M1) layout
  intro D2 m2 e1 e2 _
  rw [hD] at e1
  cases e1
  rw [hmem] at e2
  cases e2
  obtain ⟨f,ty,_⟩ := hlead.mp rfl
  exact ⟨f,ty⟩

end Lemma.Ir.Execution
