module
public import Proofs.Query.RequiredChoice

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.RequiredLoop

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Link.Lists
open Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {Z : Option Sizes} {nodes : List ir.program.Node} {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
  {ms : eval.query.machine.Requireds} {W : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

open plan.occurrences.Direct.Insts

/-! ## The members of the instances of a record -/

/-- **`insts_of`** of the rep of a record: its instances, as those of the model. -/
theorem insts_of_spec {heap : eval.heap.Heap} {r : eval.query.table.Rep} {a : ARep}
    (h : RepRep nodes heap r a) :
    Lemma.Link.WorldStorage.directInsts heap r ⦃ js =>
      List.Forall₂ (fun (y : Usize) J => InstanceRep nodes heap y.val J) js.val a.parts.insts ⦄ := by
  obtain ⟨js,call,rep,-⟩ := spec_imp_exists (WorldEnsure.insts_of_spec h)
  rw [call,spec_ok]
  exact rep

/-- The member `l` of the instance `J` is the place `ρ`. -/
def MemberAt (P : Program) (l : Nat) (J : Instance) (ρ : Place) : Prop :=
  ∃ D m, P.definitions[J.definition]? = some D ∧ D.member l = some m ∧ ρ = ⟨J.frame l, m.expr⟩

/-- **`add_member`**: the place of a member of an instance joins the places. -/
theorem add_member_spec (hW : WState Z nodes c dp W heap ps) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    {out : alloc.vec.Vec eval.outcome.Place} {ρs : List Place}
    (hρ : List.Forall₂ (PlaceRep nodes heap) out.val ρs) (hout : out.val.length < Usize.max)
    {j l : Usize} {J : Instance} {ln : Nat} (hJ : InstanceRep nodes heap j.val J) (hl : NatRep l ln) :
    eval.query.machine.add_member Lemma_irEvalQueryMachineRequiredBuffer W.ctx heap out j l () ⦃ r => r.1 = .Ok () ∧ HeapExtends heap r.2.1 ∧ WfHeap nodes r.2.1 ∧
      CellsSmall r.2.1 ∧ r.2.2.1.val.length ≤ out.val.length + 1 ∧
      ∃ σs, List.Forall₂ (PlaceRep nodes r.2.1) r.2.2.1.val σs ∧
        ∀ ρ, ρ ∈ σs ↔ ρ ∈ ρs ∨ MemberAt c.prog ln J ρ ⦄ := by
  have hca := hW.env.agree
  have hN := hW.nodesEq
  unfold eval.query.machine.add_member
  refine spec_bind (gv_instance_definition hJ) ?_
  intro d hd
  refine spec_bind (given_member hca.prog hca.tables d l) ?_
  intro o ho
  rw [hd.1, hl.1] at ho
  have none' : (∀ ρ, ¬ MemberAt c.prog ln J ρ) →
      (ok (.Ok (),heap,out,()) : Result (core.result.Result Unit eval.storage.Stop × eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Unit)) ⦃ r =>
        r.1 = .Ok () ∧ HeapExtends heap r.2.1 ∧ WfHeap nodes r.2.1 ∧ CellsSmall r.2.1 ∧
        r.2.2.1.val.length ≤ out.val.length + 1 ∧ ∃ σs, List.Forall₂ (PlaceRep nodes r.2.1) r.2.2.1.val σs ∧
          ∀ ρ, ρ ∈ σs ↔ ρ ∈ ρs ∨ MemberAt c.prog ln J ρ ⦄ := fun h =>
    (spec_ok _).mpr ⟨rfl, heapExtends_refl _, hW.wf, hW.small, Nat.le_succ _, ρs, hρ,
      fun ρ => (or_iff_left (h ρ)).symm⟩
  cases hD : c.prog.definitions[J.definition]? with
  | none =>
    rw [show (requestContext c dp).prog.definitions[J.definition]? = _ from hD] at ho
    dsimp only at ho
    subst ho
    exact none' fun ρ ⟨D, m, h, _⟩ => by rw [hD] at h; cases h
  | some D =>
  rw [show (requestContext c dp).prog.definitions[J.definition]? = _ from hD] at ho
  dsimp only at ho
  cases hm : D.member ln with
  | none =>
    rw [hm] at ho
    dsimp only at ho
    subst ho
    exact none' fun ρ ⟨D', m, h, h', _⟩ => by
      rw [hD] at h; cases h; rw [hm] at h'; cases h'
  | some m =>
  rw [hm] at ho
  obtain ⟨mr, rfl, hmr⟩ := ho
  simp only []
  obtain ⟨f,heap1,frame,hext,-,hwf1,hf,hsm1⟩ :=
    Machine.make_frame_small (Machine.gvInternAt_of hW.exprs) hW.wf hroom hW.small
      hJ (o := some l) (ol := some ln) hl
  let q : eval.outcome.Place := ⟨f,mr.expr⟩
  have hq : PlaceRep nodes heap1 q ⟨J.frame ln,m.expr⟩ := ⟨hf,by rw [← hN]; exact hmr.2.2.2.1⟩
  obtain ⟨out1,ho1,ho1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out q hout)
  have frameCall : Lemma_irEvalCellsFrameBuffer.frame
      () heap j (some l) = ok (.Ok f,(),heap1) := by
    simp only [Lemma_irEvalCellsFrameBuffer.frame,frame,uncurry,bind_ok]
  have store : Lemma_irPlanTypingSlot.store
      () out q = ok (.Ok (),(),out1) := by
    simp only [Lemma_irPlanTypingSlot.store,ho1,bind_ok]
  simp only [frameCall,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  erw [store,bind_ok]
  simp only [uncurry,bind_ok,spec_ok]
  refine ⟨trivial,hext,hwf1,hsm1,by rw [ho1v]; simp,_,by
    rw [ho1v]
    exact List.rel_append (hρ.imp fun _ _ h => heapExtends_place hext h) (.cons hq .nil),fun ρ' => ?_⟩
  rw [List.mem_append, List.mem_singleton]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨D, m, hD, hm, rfl⟩
  · rintro ⟨D', m', h, h', rfl⟩
    rw [hD] at h; cases h; rw [hm] at h'; cases h'; rfl

/-- **`member_places`**: the places of a member of some instances. -/
theorem member_places_spec (hW : WState Z nodes c dp W heap ps) {js : Slice Usize} {l : Usize} {ln : Nat}
    {Js : List Instance} (hjs : List.Forall₂ (fun (y : Usize) J => InstanceRep nodes heap y.val J) js.val Js)
    (hl : NatRep l ln) :
    eval.query.machine.member_places Lemma_irEvalQueryMachineRequiredBuffer W.ctx heap js l () ⦃ r => match r.1 with
      | .Ok out => HeapExtends heap r.2.1 ∧ WfHeap nodes r.2.1 ∧ CellsSmall r.2.1 ∧
          ∃ ρs, List.Forall₂ (PlaceRep nodes r.2.1) out.val ρs ∧
            ∀ ρ, ρ ∈ ρs ↔ ∃ J ∈ Js, MemberAt c.prog ln J ρ
      | .Err x => x = .Stop .Index ⦄ := by
  have hlen : js.val.length = Js.length := hjs.length_eq
  have hjl : js.val.length ≤ Usize.max := js.property
  unfold eval.query.machine.member_places eval.query.machine.member_places_loop
  apply loop.spec_decr_nat (measure := fun q => Js.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ Js.length ∧ q.2.2.1.val.length ≤ q.2.2.2.val ∧ HeapExtends heap q.1 ∧
      WfHeap nodes q.1 ∧ CellsSmall q.1 ∧ ∃ ρs, List.Forall₂ (PlaceRep nodes q.1) q.2.2.1.val ρs ∧
        ∀ ρ, ρ ∈ ρs ↔ ∃ J ∈ Js.take q.2.2.2.val, MemberAt c.prog ln J ρ)
  · rintro ⟨h1, ⟨⟩, out, j⟩ ⟨hj, hol, hext, hwf1, hsm1, ρs, hρ, hmem⟩
    dsimp only at hj hol hext hwf1 hsm1 hρ hmem ⊢
    unfold eval.query.machine.member_places_loop.body
    by_cases hlt : j < Slice.len js
    · simp only [hlt, ↓reduceIte]
      have hj' : j.val < Js.length := by rw [← hlen]; scalar_tac
      refine spec_bind (table_room_spec _) ?_
      intro r0 hr0
      cases r0 with
      | Err z =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
        exact hr0
      | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hr0' : h1.cells.val.length ≤ heapRoom := by simpa using hr0
      have hbig := usize_big
      obtain ⟨u, hu, hJ⟩ := Lemma.Link.forall₂_getElem?' hjs (List.getElem?_eq_getElem hj')
      rw [slice_index_ok hu, bind_ok]
      have hW1 := (hW.grow hext hwf1 hsm1).1
      refine spec_bind (add_member_spec hW1 (by omega) hρ (by omega)
        (heapExtends_instance hext hJ) hl) ?_
      rintro ⟨status,h2,out1,⟨⟩⟩ ⟨eq,hext2, hwf2, hsm2, ho1, σs, hσ, hmem2⟩
      dsimp only at hext2 hwf2 hsm2 ho1 hσ hmem2
      dsimp only at eq
      subst status
      simp only [uncurry,eval.query.astep.lists.allocated,bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      have htk : Js.take j1.val = Js.take j.val ++ [Js[j.val]] := by
        rw [hj1', List.take_succ_eq_append_getElem hj']
      rw [hj1, bind_ok, spec_ok]
      dsimp only
      refine ⟨⟨by omega, by omega, heapExtends_trans hext hext2, hwf2, hsm2, σs, hσ, fun ρ => ?_⟩,
        by omega⟩
      rw [hmem2 ρ, hmem ρ, htk]
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = Js.length := by scalar_tac
      rw [this, List.take_length] at hmem
      exact ⟨hext, hwf1, hsm1, ρs, hρ, hmem⟩
  · exact ⟨by simp, by simp, heapExtends_refl _, hW.wf, hW.small, [], by simp, by simp⟩

end Lemma.Link.RequiredLoop
