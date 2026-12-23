module
public import Proofs.Query.ProjectionJoin

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.Lists eval.query.astep

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {pi : outcome.Place} {π : Place}
    {R E : Place → ARec} {id : Usize}

/-- Every member returns the same record state, heap and accumulated reads
    as the direct operation, or stops on the first denied reservation. -/
def MemberPaid (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (direct : Result (core.result.Result Unit Halt × eval.query.world.World × eval.heap.Heap ×
      AResult × Unit))
    (r : core.result.Result Unit Halt × eval.query.world.World × eval.heap.Heap × AResult × M) :=
  WorldEnded m live prior Halt.Stop
    (do let (out,t,h,a,_) ← direct; ok (out,t,h,a))
    (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2)

/-- The path and label select the previous or current round. Both reads
    fund the join from the history left by the record copy. -/
theorem RecordHost.checked_project_member (b : RecordHost host m live word entry place flag record slot)
    (runtime : StrictHost host m live) (hS : Stage c w)
    (A : WorldEnsure.At nodes c w R E id.val π pi W heap ps)
    (hcut : w.cut) {j l row : Usize} {J : Instance} {ln : Nat} (hJ : InstanceRep nodes heap j.val J)
    (hl : NatRep l ln) (hrow : PathRep heap row.val rowPath)
    (hgd : ∀ ρ, memberPlace? w ln J = some ρ → Near w c.ann π ρ)
    (hbelow : J.path ≠ rowPath → ∀ ρ, memberPlace? w ln J = some ρ → Below w c.ann π ρ)
    {a : AResult} {T : Outcome → Prop} {S : Place → Prop} {n : Nat}
    (ha : Acc nodes heap a T S n)
    (here : live state prior) (paid : Passed m prior)
    (few : ps.length < bound) (layout : RecordLayout m place flag record slot bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (size : 6 * (heap.cells.val.length + 1) ≤ bound)
    (reads : n < bound)
    (budget : ReadBudget W ps R bound)
    (previous : LateBudget W E (Near w c.ann π) bound) :
    W.project_member (ProjectionBuffer.Blanket host) heap j l row a state ⦃ r =>
      MemberPaid m live prior (W.project_member projection heap j l row a ()) r ⦄ := by
  have hca := (A.env hS).agree
  have hcx := hS.ctx
  subst hcx
  rw [member_eq]
  unfold eval.query.world.World.project_member MemberPaid
  dsimp only
  obtain ⟨r0,roomCall,hr0⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len heap.cells))
  rw [roomCall,bind_ok,bind_ok]
  cases r0 with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | Ok _ =>
  have hfit : WorldEnsure.Fit heap 0 := by unfold WorldEnsure.Fit; simpa using hr0
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  obtain ⟨d,hde,hd⟩ := spec_imp_exists (gv_instance_definition hJ)
  obtain ⟨o,hoe,ho⟩ := spec_imp_exists (Lemma.Link.given_member hca.prog hca.tables d l)
  simp only [hde,hoe,bind_ok]
  cases o with
  | none =>
    simp only [uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | some mr =>
  rw [hd.1,hl.1] at ho
  cases hD : w.ctx.prog.definitions[J.definition]? with
  | none => simp [hD] at ho
  | some D =>
  rw [hD] at ho
  dsimp only at ho
  cases hm : D.member ln with
  | none => simp [hm] at ho
  | some member =>
  rw [hm] at ho
  obtain ⟨mr',eq,hmr⟩ := ho
  cases eq
  have hmp : memberPlace? w ln J = some ⟨J.frame ln,member.expr⟩ := by
    simp [memberPlace?,memberOf?,hD,hm]
  have hN := A.known.core.nodesEq
  obtain ⟨⟨q,h1⟩,call,hext,hcl,hwf1,hsm1,hq⟩ := spec_imp_exists
    (Machine.member_place_spec (Machine.gvInternAt_of A.exprs) A.known.wf
      (hfit.room (by omega)) A.known.core.small hJ hl (by rw [← hN]; exact hmr.2.2.2.1))
  dsimp only at hext hcl hwf1 hsm1 hq
  dsimp only
  rw [call,bind_ok]
  unfold cells.member_place cells.make_frame at call
  obtain ⟨⟨fid,out⟩,frame,hout⟩ := Lemma.Link.s1_bind_ok_inv call
  simp only [uncurry,ok.injEq,Prod.mk.injEq] at hout
  obtain ⟨eqQ,eqH⟩ := hout
  subst q out
  obtain ⟨xs,bill,s1,ans⟩ := runtime.collect.single (length := 0)
    (d := .FrameRoot j (some l)) b.width here paid trivial
    (by have := layout.room; omega) (show heap.cells.val.length ≤ bound by omega) frame
  have cx := bill.layout layout.cells items
  rcases ans with ⟨save,active,pass⟩ | ⟨reason,save,stop⟩
  case inr =>
    simp only [cells.FrameBuffer.Blanket.frame,eval.heap.Heap.try_frame,save,
      query.astep.lists.allocated,bind_ok,
      uncurry,from_halt,spec_ok]
    exact .stopped paid cx stop rfl
  simp only [cells.FrameBuffer.Blanket.frame,eval.heap.Heap.try_frame,save,
    query.astep.lists.allocated,bind_ok,uncurry]
  obtain ⟨M1,A1⟩ := A.grow hext hwf1 hsm1
  obtain ⟨p,hpe,hp⟩ := spec_imp_exists (gv_instance_path (heapExtends_instance hext hJ))
  rw [hpe,bind_ok,bind_ok]
  have hrow1 := Lemma.Link.HeapSpec.pathRep_mono hext hrow
  have hiff : p = row ↔ J.path = rowPath := by
    constructor
    · rintro rfl; exact Lists.pathFun hp _ hrow1
    · intro e; rw [e] at hp; exact UScalar.eq_of_val_eq (given_pathRep_inj hwf1 hp hrow1)
  obtain ⟨⟨B,hleft,-⟩,sr,hreads,-,nreads⟩ := ha.mono hext
  have capacity : 6 * h1.cells.val.length ≤ bound := by omega
  by_cases hpr : p = row
  · simp only [hpr,↓reduceIte]
    refine spec_bind (b.checked_late active pass A1 hcut hq few layout
      (previous _ (hgd _ hmp))) ?_
    rintro ⟨result,t,s2⟩ ⟨ys,cy,paidRead⟩
    dsimp only at paidRead ⊢
    rcases paidRead with ⟨live2,pass2,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [uncurry,bind_ok,from_halt,spec_ok]
      exact WorldEnded.prepend (.stopped pass cy stop rfl) cx paid
    have hr := late_spec A1 hcut hq (hgd _ hmp)
    rw [same,spec_ok] at hr
    rw [same,bind_ok]
    cases result with
    | Err err =>
      simp only [uncurry,bind_ok,from_halt,spec_ok]
      exact WorldEnded.prepend (.granted cy live2 pass2 rfl) cx paid
    | Ok recd =>
    obtain ⟨ps1,n1,M2,K2,ht,-⟩ := hr
    obtain ⟨zs,cz,s3,joined⟩ := b.projection_join live2 pass2 layout capacity hleft ht.1.1
    rcases joined with ⟨dst,save3,live3,pass3,spec3⟩ | ⟨reason,save3,stop⟩
    · simp only [uncurry,
        bind_ok,save3,spec3,spec_ok]
      exact WorldEnded.prepend (WorldEnded.prepend (.granted cz live3 pass3 rfl) cy pass) cx paid
    · simp only [uncurry,
        bind_ok,save3,from_halt,spec_ok]
      exact WorldEnded.prepend (WorldEnded.prepend (.stopped pass2 cz stop rfl) cy pass) cx paid
  · simp only [hpr,↓reduceIte]
    refine spec_bind (b.checked_recall active pass A1.known.toOpen hq few layout
      (fun i => budget i _)) ?_
    rintro ⟨result,t,s2⟩ ⟨ys,cy,paidRead⟩
    dsimp only at paidRead ⊢
    rcases paidRead with ⟨live2,pass2,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [uncurry,bind_ok,from_halt,spec_ok]
      exact WorldEnded.prepend (.stopped pass cy stop rfl) cx paid
    have hr := recall_spec A1 hq (hbelow (fun hp => hpr (hiff.mpr hp)) _ hmp)
    rw [same,spec_ok] at hr
    simp only [Lemma.Link.WorldStorage.directRep,same,bind_ok,uncurry]
    cases result with
    | Err err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,uncurry,spec_ok]
      exact WorldEnded.prepend (.granted cy live2 pass2 rfl) cx paid
    | Ok recd =>
    obtain ⟨ps1,n1,M2,K2,ht⟩ := hr
    obtain ⟨empty,emptyCall,-⟩ := spec_imp_exists (QuerySearch.rep_isEmptyB_spec ht.1.1)
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,emptyCall,uncurry]
    cases empty with
    | true =>
      obtain ⟨zs,cz,s3,joined⟩ := b.projection_join live2 pass2 layout capacity hleft ht.1.1
      rcases joined with ⟨dst,save3,live3,pass3,spec3⟩ | ⟨reason,save3,stop⟩
      · simp only [↓reduceIte,uncurry,bind_ok,save3,spec3,spec_ok]
        exact WorldEnded.prepend (WorldEnded.prepend (.granted cz live3 pass3 rfl) cy pass) cx paid
      · simp only [↓reduceIte,uncurry,bind_ok,save3,from_halt,spec_ok]
        exact WorldEnded.prepend (WorldEnded.prepend (.stopped pass2 cz stop rfl) cy pass) cx paid
    | false =>
      obtain ⟨zs,cz,s3,stored⟩ := SlotsAt.write_bounded b.places b.width live2 pass2
        (v := a.reads) {frame := fid,expr := mr.expr}
        (by rw [hreads.length_eq]; omega) layout.room layout.places
      rcases stored with ⟨v,push,put,live3,pass3⟩ | ⟨reason,push,stop⟩
      case inr =>
        simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,push,from_halt,spec_ok]
        exact WorldEnded.prepend (WorldEnded.prepend (.stopped pass2 cz stop rfl) cy pass) cx paid
      obtain ⟨ws,cw,s4,joined⟩ := b.projection_join live3 pass3 layout capacity hleft ht.1.1
      rcases joined with ⟨dst,save4,live4,pass4,spec4⟩ | ⟨reason,save4,stop⟩
      · simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,push,put,save4,spec4,spec_ok]
        refine WorldEnded.prepend (WorldEnded.prepend ?_ cy pass) cx paid
        exact WorldEnded.prepend (.granted cw live4 pass4 rfl) cz pass2
      · simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,push,save4,from_halt,spec_ok]
        refine WorldEnded.prepend (WorldEnded.prepend ?_ cy pass) cx paid
        exact WorldEnded.prepend (.stopped pass3 cw stop rfl) cz pass2

end Lemma.Ir.Execution
