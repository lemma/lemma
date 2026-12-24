module
public import Proofs.Query.InspectionAdvance
public import Proofs.Steps.GivenAccess
public import Proofs.Steps.StepBinder

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Inspection

open Lemma.eval query.inspection QueryMust InspectionScan InspectionMarks Lemma.Link.Lists

variable {memo : outcome.Memo} {nodes : List ir.program.Node} {c : Ctx} {es : List Entry}
    {bound n : Nat} {keys : Set Key} {scan dst : query.inspection.Scan} {h out : heap.Heap} {e : Entry}

variable {M : Type} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event}

open plan.occurrences.Direct.Insts

variable {host : storage.Storage M} {ctx : eval.context.Ctx} {p : outcome.Place}
    {Φ : Frame} {x : Expr} {reads : List Place} {result : Outcome}

abbrev Progress (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (prior : List Event) (state : M) (ctx : eval.context.Ctx) (memo : outcome.Memo)
    (p : outcome.Place) (scan : query.inspection.Scan) (h : heap.Heap) (c : Ctx) (es : List Entry)
    (bound : Nat) (keys : Set Key) (n : Nat) :=
  Advanced m live prior (Ready ctx.program.exprs.nodes.val c es memo bound keys n)
    (Scan.visit (table.IndexBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
        (steps.ApplicationBuffer.Blanket host) scan ctx h memo p state)
    (Scan.visit Lemma_irEvalTableIndexBuffer Lemma_irEvalCellsFrameBuffer
        Lemma_irEvalStepsApplicationBuffer scan ctx h memo p ())

def MarkOnly (ctx : eval.context.Ctx) (memo : outcome.Memo)
    (p : outcome.Place) (scan : query.inspection.Scan) (h : heap.Heap) (c : Ctx) (es : List Entry)
    (bound : Nat) (keys : Set Key) (n : Nat) : Prop :=
  ∀ (T : Type) (allocator : storage.Storage T) (s : T), ∃ dst,
    Scan.visit (table.IndexBuffer.Blanket allocator) (cells.FrameBuffer.Blanket allocator)
      (steps.ApplicationBuffer.Blanket allocator) scan ctx h memo p s = ok (.Ok (),dst,h,s) ∧
    Scan.visit Lemma_irEvalTableIndexBuffer Lemma_irEvalCellsFrameBuffer
      Lemma_irEvalStepsApplicationBuffer scan ctx h memo p () = ok (.Ok (),dst,h,()) ∧
    Ready ctx.program.exprs.nodes.val c es memo bound keys n dst h ∧ Stepped c es n scan dst h h

theorem MarkOnly.progress (here : live state prior) (pass : Passed m prior)
    (step : MarkOnly ctx memo p scan h c es bound keys n) :
    Progress host m live prior state ctx memo p scan h c es bound keys n := by
  obtain ⟨dst,left,right,next⟩ := step M host state
  unfold Progress
  rw [left,right]
  exact Advanced.free here pass next.1

theorem inspect (ready : Ready ctx.program.exprs.nodes.val c es memo bound keys (n+1) scan h)
    (answer : IsAnswer c es) (get : es[n]? = some ⟨⟨Φ,.isVeto x⟩,result,reads⟩)
    (active : scan.marks.val[n]? = some true) (exprs : WfExprs ctx.program.exprs.nodes.val)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,.isVeto x⟩)
    : MarkOnly ctx memo p scan h c es bound keys n := by
  intro M host state
  obtain ⟨scope,expr⟩ := place
  dsimp only at scope expr
  obtain ⟨inst,read,_⟩ := spec_imp_exists (gv_frame_instance scope)
  cases expr with
  | @isVeto _ a _ form arg =>
    obtain ⟨dst,run,len,marked⟩ := spec_imp_exists (mark_read ready.2.1 exprs ready.2.2.1
      answer get (marks := scan.marks.slice)
      (Nat.le_of_succ_le ready.size.1)
      (p := { p with expr := a }) (π := ⟨Φ,x⟩) ⟨scope,arg⟩ .inspect)
    unfold Scan.visit
    simp only [read,vec_index_ok form,bind_ok,alloc.vec.Vec.deref_mut,lift,uncurry,run]
    refine ⟨_,rfl,rfl,?_⟩
    refine ready.marked answer get active (by simp [Leaf]) ?_ ?_ rfl
    · exact len
    · intro j a ha
      refine (marked j a ha).trans ?_
      apply or_congr_right
      constructor
      · intro same
        rw [same]
        exact .inspect
      · intro edge
        generalize a.place = ρ at edge ⊢
        cases edge with
        | inspect => rfl
        | strict part => simp [Expr.strictParts,Expr.bodyOp?] at part

theorem stated {g : Nat} {xs : List Expr} {ty : Ty} (ready : Ready ctx.program.exprs.nodes.val c es memo bound keys (n+1) scan h)
    (answer : IsAnswer c es) (get : es[n]? = some ⟨⟨Φ,.violate g xs ty⟩,result,reads⟩)
    (active : scan.marks.val[n]? = some true) (exprs : WfExprs ctx.program.exprs.nodes.val)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,.violate g xs ty⟩)
    : MarkOnly ctx memo p scan h c es bound keys n := by
  intro M host state
  obtain ⟨scope,expr⟩ := place
  dsimp only at scope expr
  obtain ⟨inst,read,_⟩ := spec_imp_exists (gv_frame_instance scope)
  cases expr with
  | @violate _ goal v ty' _ _ _ form _ args _ =>
    rw [ids,List.forall₂_map_left_iff] at args
    obtain ⟨dst,run,len,marked⟩ := spec_imp_exists (operands_read ready.2.1 exprs ready.2.2.1
      answer get (marks := scan.marks.slice) (parts := alloc.vec.Vec.deref v) (xs := xs)
      (Nat.le_of_succ_le ready.size.1) scope (by simpa only [deref_val] using args)
      (fun _ part => .stated part))
    unfold Scan.visit
    simp only [read,vec_index_ok form,bind_ok,alloc.vec.Vec.deref_mut,lift,uncurry,run]
    refine ⟨_,rfl,rfl,?_⟩
    refine ready.marked answer get active (by simp [Leaf]) ?_ ?_ rfl
    · exact len
    · intro j a ha
      refine (marked j a ha).trans ?_
      apply or_congr_right
      constructor
      · rintro ⟨x,part,eq⟩
        rw [eq]
        exact .stated part
      · intro edge
        generalize a.place = ρ at edge ⊢
        cases edge with
        | stated part => exact ⟨_,part,rfl⟩
        | strict part => simp [Expr.strictParts,Expr.bodyOp?] at part

theorem binder {k : Nat} (ready : Ready ctx.program.exprs.nodes.val c es memo bound keys (n+1) scan h)
    (answer : IsAnswer c es) (get : es[n]? = some ⟨⟨Φ,.binder k⟩,result,reads⟩)
    (active : scan.marks.val[n]? = some true) (exprs : WfExprs ctx.program.exprs.nodes.val)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,.binder k⟩)
    : MarkOnly ctx memo p scan h c es bound keys n := by
  intro M host state
  obtain ⟨scope,expr⟩ := place
  dsimp only at scope expr
  obtain ⟨inst,read,_⟩ := spec_imp_exists (gv_frame_instance scope)
  cases expr with
  | @binder _ u _ form index =>
    have inside : k < Φ.binders.length := by
      have step := answer.2 n _ get
      cases step with
      | binder hit _ => exact (List.getElem?_eq_some_iff.mp hit).1
    obtain ⟨t,force,τ,found,thunk⟩ := s1_frame_binder_some h ready.2.1 scope u (by rwa [index.1])
    rw [index.1] at found
    obtain ⟨dst,run,len,marked⟩ := spec_imp_exists (binding_read ready.2.1 exprs ready.2.2.1
      answer get (marks := scan.marks.slice) (Nat.le_of_succ_le ready.size.1)
      thunk (fun _ _ eq => .binder (by rw [found,eq])))
    unfold Scan.visit
    simp only [read,force,vec_index_ok form,bind_ok,alloc.vec.Vec.deref_mut,lift,uncurry,run]
    refine ⟨_,rfl,rfl,?_⟩
    refine ready.marked answer get active (by simp [Leaf]) ?_ ?_ rfl
    · exact len
    · intro j a ha
      refine (marked j a ha).trans ?_
      apply or_congr_right
      constructor
      · rintro ⟨x,Ψ,eq,same⟩
        rw [same]
        exact .binder (by rw [found,eq])
      · intro edge
        generalize a.place = ρ at edge ⊢
        cases edge with
        | binder hit => exact ⟨_,_,Option.some.inj (found.symm.trans hit),rfl⟩
        | strict part => simp [Expr.strictParts,Expr.bodyOp?] at part

end Lemma.Ir.Execution.Inspection
