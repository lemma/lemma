module
public import Proofs.Query.LateAddChecked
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
open Record RecordJoin

set_option maxHeartbeats 1400000 in
theorem RecordHost.late_of_member (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (cut : w.cut) (budget : LateBudget W E (Near w c.ann π) bound)
    {j l : Usize} {J : Instance} {ln : Nat} (hJ : InstanceRep nodes h j.val J)
    (hl : NatRep l ln) (path : Usize)
    (hg : ∀ ρ, memberPlace? w ln J = some ρ → Near w c.ann π ρ)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 2 * (held W h + 2) ≤ bound) :
    W.late_of_member (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (cells.FrameBuffer.Blanket host) h j l path el state ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t,g,d,_) ← W.late_of_member Lemma_irEvalQueryWorldRecordBuffer directIds
              Lemma_irEvalCellsFrameBuffer h j l path el ()
            ok (out,t,g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  have hca := (A.env hS).agree
  have hcx := hS.ctx
  subst hcx
  unfold eval.query.world.World.late_of_member
  obtain ⟨r0,check,room⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len h.cells))
  simp only [check,bind_ok]
  cases r0 with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok,uncurry]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | Ok _ =>
  have fit : WorldEnsure.Fit h 0 := by unfold WorldEnsure.Fit; simpa using room
  obtain ⟨pathId,fetch,-⟩ := spec_imp_exists (gv_instance_path hJ)
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,fetch]
  by_cases eqPath : pathId = path
  swap
  · simp only [bne_iff_ne,ne_eq,eqPath,not_false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  simp only [bne_iff_ne,ne_eq,eqPath,not_true_eq_false,↓reduceIte]
  obtain ⟨d,get,hd⟩ := spec_imp_exists (gv_instance_definition hJ)
  obtain ⟨o,lookup,ho⟩ := spec_imp_exists (Lemma.Link.given_member hca.prog hca.tables d l)
  simp only [bind_ok,get,lookup]
  cases o with
  | none =>
    simp only [uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | some mr =>
  rw [hd.1,hl.1] at ho
  split at ho
  · contradiction
  rename_i D hD
  split at ho
  · contradiction
  rename_i member hm
  obtain ⟨mr',same,hmr⟩ := ho
  cases same
  have frame := Lemma.Machine.member_place_spec (Lemma.Machine.gvInternAt_of A.exprs) A.known.wf
    (fit.room (by omega)) A.known.core.small hJ hl
    (by rw [← A.known.core.nodesEq]; exact hmr.2.2.2.1)
  unfold eval.cells.member_place at frame
  obtain ⟨⟨p,h1⟩,call,hext,hcl,hwf1,hsm1,hp⟩ := spec_imp_exists frame
  obtain ⟨⟨i,g⟩,eq,hcall⟩ := Lemma.Link.s1_bind_ok_inv call
  simp only [uncurry,Result.ok.injEq,Prod.mk.injEq] at hcall
  obtain ⟨eqP,eqH⟩ := hcall
  subst p g
  dsimp only at hext hcl hwf1 hsm1 hp
  have small : h.cells.val.length ≤ bound := by unfold held at space; omega
  obtain ⟨xs,bill,s1,result⟩ := strict.collect.single (length := 0)
    (d := .FrameRoot j (some l)) b.width here paid trivial (fit.room (by omega)) small eq
  have ax := bill.layout layout.cells items
  rcases result with ⟨made,live1,pass1⟩ | ⟨reason,failed,stop⟩
  case inr =>
    simp only [cells.FrameBuffer.Blanket.frame,heap.Heap.try_frame,failed,
      eval.query.astep.lists.allocated,from_halt,uncurry,bind_ok,spec_ok]
    exact .stopped paid ax stop rfl
  simp only [cells.FrameBuffer.Blanket.frame,heap.Heap.try_frame,made,
    Lemma_irEvalCellsFrameBuffer.frame,eq,eval.query.astep.lists.allocated,uncurry,bind_ok,Std.bind_assoc]
  obtain ⟨move,A1⟩ := A.grow hext hwf1 hsm1
  have near := hg ⟨J.frame ln,member.expr⟩ (by simp [memberPlace?, memberOf?, hD, hm])
  have few : ps.length < bound := by
    have := A.known.core.table.1.length_eq
    unfold held at space
    omega
  refine WorldEnded.after_writes ax paid ?_
  refine spec_bind (b.late_add live1 pass1 A1 cut layout (budget.move move) hp near
    (hel.mono hext (List.prefix_refl ps)) few (by unfold held at space; omega)) ?_
  rintro ⟨result,t,dst,s2⟩ ⟨ys,ay,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  · have link := restore_three (W.late_add Lemma_irEvalQueryWorldRecordBuffer directIds
      {frame := i, expr := mr.expr} el ())
    rw [same,bind_ok] at link
    simp only [link,uncurry,bind_ok,spec_ok]
    exact .granted ay active pass rfl
  · simp only [uncurry,spec_ok]
    exact .stopped pass1 ay stop rfl

end Lemma.Ir.Execution
