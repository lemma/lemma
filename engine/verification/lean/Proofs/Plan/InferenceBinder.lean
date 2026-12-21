module
public import Proofs.Plan.TypingBinder
public import Proofs.Plan.InferenceLoop
public import Proofs.Heap.Slots

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec plan.typing plan.occurrences CopyTrace plan.premises

abbrev BindCall := ∀ (M : Type), eval.storage.Storage M → M →
  Result (core.result.Result Usize eval.storage.Stop × Typer × M)

structure BinderWrites (call : BindCall) (out : Typer) (id : Usize) : Prop where
  scheduled : ∀ s : InferenceLayout, ∃ events : List Event,
    (s.Fits → Addressable 64 events) ∧
    ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop} {state : M} {prior : List Event},
    InferenceHost host m live s → live state prior → Passed m prior →
    ∃ next, (call M host state = ok (.Ok id,out,next) ∧
        live next (prior ++ events) ∧ Passed m (prior ++ events)) ∨
      ∃ reason t', call M host state = ok (.Err reason,t',next) ∧
        SC.WriteStop m (prior ++ events) reason
  observed : ∀ {s : InferenceLayout} {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop} {state : M} {prior : List Event},
    StepHost host m live s → live state prior → Passed m prior →
    ∃ events : List Event, (s.Fits → Addressable 64 events) ∧
    ∃ next, (call M host state = ok (.Ok id,out,next) ∧
        live next (prior ++ events) ∧ Passed m (prior ++ events)) ∨
      ∃ reason t', call M host state = ok (.Err reason,t',next) ∧
        SC.WriteStop m (prior ++ events) reason

open Direct.Insts in
abbrev directBind := Typer.try_bind (Lemma_irPlanTypingSlot ScopeNode)
  (Lemma_irPlanPremisesTableBuffer Usize) (Lemma_irPlanPremisesTableBuffer (Usize × I64))
  (Lemma_irPlanPremisesTableBuffer ir.syntax.KeyPart)

variable {self out : Typer} {parent id : Usize} {ty : ir.syntax.Ty}

theorem bind_direct (direct : directPush self parent ty () = ok (.Ok id,out,())) :
    directBind self parent ty () = ok (.Ok id,out,()) := by
  have copy := direct_ok (typeCopy (s := BinderStorage.elements) (prior := []) (state := ())
    (direct_fresh _ _) (direct_fresh _ _) (direct_fresh _ _) trivial ty)
  unfold directPush at direct
  simp [directBind,Typer.try_bind,copy,uncurry,core.result.Result.Insts.CoreOpsTry.branch,direct]

abbrev bindWith {M : Type} (host : eval.storage.Storage M) :=
  Typer.try_bind (Slot.Blanket ScopeNode host)
    (TableBuffer.Blanket Usize host) (TableBuffer.Blanket (Usize × I64) host)
    (TableBuffer.Blanket ir.syntax.KeyPart host)

theorem bind_writes {found : Usize} {P : Ir.Program} {d : Nat} {T : Ir.Ty}
    (counted : P.Counted) (rep : TyRep ty T) (wf : T.WF P d)
    (bound : self.scopes.val.length ≤ 2 * Ir.nodeLimit)
    (search : Typer.try_push_loop self parent ty 0#usize 0#usize = ok (self,found))
    (small : self.scopes.val.length < Usize.max)
    (direct : directPush self parent ty () = ok (.Ok id,out,())) :
    BinderWrites (fun _ host state => bindWith host self parent ty state) out id := by
  constructor
  · intro s
    refine ⟨s.bind ty self.scopes.val.length (decide (found ≠ 0#usize)),
      fun fit => fit.bind counted rep wf bound _,?_⟩
    intro M host m live state prior physical here passed
    have width := physical.table.index.width
    obtain ⟨_,i,ids⟩ := physical.copies.ids
    obtain ⟨_,d,dimensions⟩ := physical.copies.dimensions
    obtain ⟨_,k,keys⟩ := physical.copies.keys
    have copy := typeCopy (c := checked m live) (state := state) (prior := prior) (s := s.copies.sizes)
      (by rw [← d]; exact checked_fresh dimensions width)
      (by rw [← i]; exact checked_fresh ids width)
      (by rw [← k]; exact checked_fresh keys width) ⟨here,passed⟩ ty
    dsimp only [InferenceLayout.bind]
    rw [← List.append_assoc]
    obtain ⟨after,⟨read,alive,pass⟩ | ⟨reason,read,deny⟩⟩ := copy
    · obtain ⟨next,⟨write,valid,granted⟩ | ⟨reason,write,deny⟩⟩ :=
        checked_push (physical.scopes self alive) alive pass width small search direct
      · exact ⟨next,.inl ⟨by simp [bindWith,Typer.try_bind,read,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,write],valid,granted⟩⟩
      · exact ⟨next,.inr ⟨reason,self,by simp [bindWith,Typer.try_bind,read,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,write],deny⟩⟩
    · exact ⟨after,.inr ⟨reason,self,by simp [bindWith,Typer.try_bind,read,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],SC.WriteStop.append deny _⟩⟩
  · intro s M host m live state prior physical here passed
    have width := physical.width
    obtain ⟨_,i,ids⟩ := physical.copies.ids
    obtain ⟨_,d,dimensions⟩ := physical.copies.dimensions
    obtain ⟨_,k,keys⟩ := physical.copies.keys
    have copy := typeCopy (c := checked m live) (state := state) (prior := prior) (s := s.copies.sizes)
      (by rw [← d]; exact checked_fresh dimensions width)
      (by rw [← i]; exact checked_fresh ids width)
      (by rw [← k]; exact checked_fresh keys width) ⟨here,passed⟩ ty
    obtain ⟨after,⟨read,alive,pass⟩ | ⟨reason,read,deny⟩⟩ := copy
    · obtain ⟨available,space⟩ := physical.scopes self alive
      let requests := if found ≠ 0#usize then [] else
        appendEvents available s.scope.val self.scopes.val.length
      refine ⟨s.copies.sizes.typeCopy ty ++ requests,?_,?_⟩
      · intro fits
        apply (s.copy counted rep wf).append
        have limit := InferenceLayout.buffer
          (show self.scopes.val.length + 1 ≤ 2 * Ir.nodeLimit + 2 by omega) fits.scopeSize
        unfold requests appendEvents
        split
        · simp [Addressable]
        split <;> simp [Addressable]
        exact limit
      rw [← List.append_assoc]
      obtain ⟨next,⟨write,valid,granted⟩ | ⟨reason,write,deny⟩⟩ :=
        checked_push_at space alive pass width small search direct
      · exact ⟨next,.inl ⟨by simp [bindWith,Typer.try_bind,read,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,write],valid,granted⟩⟩
      · exact ⟨next,.inr ⟨reason,self,by simp [bindWith,Typer.try_bind,read,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,write],deny⟩⟩
    · exact ⟨s.copies.sizes.typeCopy ty,fun _ => s.copy counted rep wf,after,.inr ⟨reason,self,by simp [bindWith,Typer.try_bind,read,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],deny⟩⟩

open Direct.Insts in
abbrev directScope := Typer.try_scope_of_loop (Lemma_irPlanTypingSlot ScopeNode)
  (Lemma_irPlanPremisesTableBuffer Usize) (Lemma_irPlanPremisesTableBuffer (Usize × I64))
  (Lemma_irPlanPremisesTableBuffer ir.syntax.KeyPart)

abbrev scopeWith {M : Type} (host : eval.storage.Storage M) :=
  Typer.try_scope_of_loop (Slot.Blanket ScopeNode host)
    (TableBuffer.Blanket Usize host) (TableBuffer.Blanket (Usize × I64) host)
    (TableBuffer.Blanket ir.syntax.KeyPart host)

def ScopeLoopWrites (t : Typer) (xs : Slice ir.syntax.Ty) (id i : Usize)
    (out : Typer) (root : Usize) : Prop :=
  BinderWrites (fun _ host state => scopeWith host t xs state id i) out root

variable {xs : Slice ir.syntax.Ty} {i j root : Usize} {mid : Typer}

theorem scope_done (done : ¬ i > 0#usize) :
    ScopeLoopWrites self xs id i self id := by
  constructor
  · intro s
    refine ⟨[],by simp [Addressable],?_⟩
    intro M host m live state prior physical here passed
    refine ⟨state,.inl ⟨?_,by simpa using here,by simpa using passed⟩⟩
    dsimp only [scopeWith]
    rw [nextBinder]
    simp [Typer.try_scope_of_loop.body,done]
  · intro s M host m live state prior physical here passed
    refine ⟨[],by simp [Addressable],?_⟩
    refine ⟨state,.inl ⟨?_,by simpa using here,by simpa using passed⟩⟩
    dsimp only [scopeWith]
    rw [nextBinder]
    simp [Typer.try_scope_of_loop.body,done]

theorem scope_advance (more : i > 0#usize) (dec : i - 1#usize = ok j)
    (read : xs.val[j.val]? = some ty)
    (first : BinderWrites (fun _ host state => bindWith host self parent ty state) mid id)
    (tail : ScopeLoopWrites mid xs id j out root) :
    ScopeLoopWrites self xs parent i out root := by
  constructor
  · intro s
    obtain ⟨us,left,turn⟩ := first.scheduled s
    obtain ⟨vs,right,rest⟩ := tail.scheduled s
    refine ⟨us ++ vs,fun fit => Addressable.append (left fit) (right fit),?_⟩
    intro M host m live state prior physical here passed
    rw [← List.append_assoc]
    dsimp only [scopeWith]
    rw [nextBinder]
    obtain ⟨after,⟨step,alive,pass⟩ | ⟨reason,t',step,deny⟩⟩ := turn physical here passed
    · unfold bindWith at step
      simp only [Typer.try_scope_of_loop.body,more,ite_true,dec,bind_ok,slice_at j read,
        step,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      exact rest physical alive pass
    · unfold bindWith at step
      refine ⟨after,.inr ⟨reason,t',?_,deny.append vs⟩⟩
      simp [Typer.try_scope_of_loop.body,more,dec,slice_at j read,step,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · intro s M host m live state prior physical here passed
    obtain ⟨us,left,after,⟨step,alive,pass⟩ | ⟨reason,t',step,deny⟩⟩ :=
      first.observed physical here passed
    · obtain ⟨vs,right,rest⟩ := tail.observed physical alive pass
      refine ⟨us ++ vs,fun fit => (left fit).append (right fit),?_⟩
      rw [← List.append_assoc]
      dsimp only [scopeWith]
      rw [nextBinder]
      unfold bindWith at step
      simp only [Typer.try_scope_of_loop.body,more,ite_true,dec,bind_ok,slice_at j read,
        step,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      exact rest
    · refine ⟨us,left,after,.inr ⟨reason,t',?_,deny⟩⟩
      dsimp only [scopeWith]
      rw [nextBinder]
      unfold bindWith at step
      simp [Typer.try_scope_of_loop.body,more,dec,slice_at j read,step,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

abbrev leastWithHost {M : Type} (host : eval.storage.Storage M) :=
  try_least_in (InferenceBuffer.Blanket host)
    (Slot.Blanket ScopeNode host) (Slot.Blanket ir.syntax.Ty host) (Slot.Blanket Frame host)
    (Slot.Blanket (Usize × Option ir.syntax.Ty) host)
    (TableBuffer.Blanket Usize host) (TableBuffer.Blanket (Usize × I64) host)
    (TableBuffer.Blanket ir.syntax.KeyPart host)

variable {index : Option eval.table.KeyTable} {rp : ir.program.Program} {env : Scope}
  {expr : Usize} {value : Option ir.syntax.Ty}

structure InputWrites (index : Option eval.table.KeyTable) (rp : ir.program.Program)
    (env : Scope) (head : Option ir.syntax.Ty) (expr : Usize) (value : Option ir.syntax.Ty) : Prop where
  scheduled : ∀ s : InferenceLayout, ∃ events : List Event,
    (s.Fits → Addressable 64 events) ∧
    ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop} {state : M} {prior : List Event},
    InferenceHost host m live s → live state prior → Passed m prior →
    (checked m live).Returns (prior ++ events)
      (leastWithHost host index rp env head expr state) value
  observed : ∀ {s : InferenceLayout} {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop} {state : M} {prior : List Event},
    TurnHost host m live s → live state prior → Passed m prior →
    ∃ events : List Event, (s.Fits → Addressable 64 events) ∧
    (checked m live).Returns (prior ++ events)
      (leastWithHost host index rp env head expr state) value

theorem input_writes (start : Typer.new env.definition = ok self)
    (scope : ScopeLoopWrites self env.binders.deref 0#usize env.binders.deref.len mid root)
    (least : LeastWrites mid index rp root expr out value) :
    InputWrites index rp env none expr value := by
  constructor
  · intro s
    obtain ⟨xs,left,binders⟩ := scope.scheduled s
    obtain ⟨ys,right,run⟩ := least.scheduled s
    refine ⟨typeStart s.word.val ++ (xs ++ ys),
      fun fit => Addressable.append fit.start (Addressable.append (left fit) (right fit)),?_⟩
    intro M host m live state prior physical here passed
    rw [← List.append_assoc]
    obtain ⟨first,⟨init,ready,okStart⟩ | ⟨reason,init,denied⟩⟩ :=
      checked_typer physical.table.index.slots here passed physical.table.index.width _ start
    · rw [← List.append_assoc]
      obtain ⟨next,⟨call,bound,okBind⟩ | ⟨reason,t,call,denied⟩⟩ := binders physical ready okStart
      · obtain ⟨last,⟨result,alive⟩ | ⟨reason,t,result,denied⟩⟩ := run physical bound okBind
        · unfold inferWith at result
          unfold scopeWith at call
          exact ⟨last,.inl ⟨by simp [leastWithHost,try_least_in,init,Typer.try_scope_of,
            call,result,uncurry,core.result.Result.Insts.CoreOpsTry.branch],alive⟩⟩
        · unfold inferWith at result
          unfold scopeWith at call
          exact ⟨last,.inr ⟨reason,by simp [leastWithHost,try_least_in,init,Typer.try_scope_of,
            call,result,uncurry,core.result.Result.Insts.CoreOpsTry.branch],denied⟩⟩
      · unfold scopeWith at call
        exact ⟨next,.inr ⟨reason,by simp [leastWithHost,try_least_in,init,Typer.try_scope_of,
          call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],denied.append ys⟩⟩
    · exact ⟨first,.inr ⟨reason,by simp [leastWithHost,try_least_in,init,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],SC.WriteStop.append denied _⟩⟩
  · intro s M host m live state prior physical here passed
    obtain ⟨first,⟨init,ready,okStart⟩ | ⟨reason,init,denied⟩⟩ :=
      checked_typer physical.words here passed physical.width _ start
    · obtain ⟨xs,left,next,⟨call,bound,okBind⟩ | ⟨reason,t,call,denied⟩⟩ :=
        scope.observed physical.toStepHost ready okStart
      · obtain ⟨ys,right,last,result⟩ := least.observed physical bound okBind
        refine ⟨typeStart s.word.val ++ xs ++ ys,
          fun fit => (fit.start.append (left fit)).append (right fit),?_⟩
        rw [← List.append_assoc,← List.append_assoc]
        unfold scopeWith at call
        rcases result with ⟨result,alive⟩ | ⟨reason,t,result,denied⟩
        · unfold inferWith at result
          exact ⟨last,.inl ⟨by simp [leastWithHost,try_least_in,init,Typer.try_scope_of,
            call,result,uncurry,core.result.Result.Insts.CoreOpsTry.branch],alive⟩⟩
        · unfold inferWith at result
          exact ⟨last,.inr ⟨reason,by simp [leastWithHost,try_least_in,init,Typer.try_scope_of,
            call,result,uncurry,core.result.Result.Insts.CoreOpsTry.branch],denied⟩⟩
      · refine ⟨typeStart s.word.val ++ xs,fun fit => fit.start.append (left fit),?_⟩
        rw [← List.append_assoc]
        unfold scopeWith at call
        exact ⟨next,.inr ⟨reason,by simp [leastWithHost,try_least_in,init,Typer.try_scope_of,
          call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],denied⟩⟩
    · exact ⟨typeStart s.word.val,fun fit => fit.start,first,.inr ⟨reason,
        by simp [leastWithHost,try_least_in,init,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],denied⟩⟩

theorem input_direct (start : Typer.new env.definition = ok self)
    (scope : directScope self env.binders.deref () 0#usize env.binders.deref.len = ok (.Ok root,mid,()))
    (least : Typer.least mid index rp root expr = ok (value,out)) :
    least_with index rp env expr = ok value := by
  unfold Typer.new at start
  obtain ⟨⟨decision,⟨⟩⟩,init,eq⟩ := (bind_eq_ok ..).mp start
  cases decision with
  | Err => simp [uncurry,plan.types.copied] at eq
  | Ok t =>
    simp [uncurry,plan.types.copied] at eq
    subst t
    unfold Typer.least at least
    obtain ⟨⟨r,t,⟨⟩⟩,run,eq⟩ := (bind_eq_ok ..).mp least
    cases r with
    | Err => simp [uncurry,plan.types.copied] at eq
    | Ok answer =>
      simp [uncurry,plan.types.copied] at eq
      unfold directScope at scope
      simp [least_with,least_in,try_least_in,init,Typer.try_scope_of,scope,run,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied,eq.1]

theorem input_head {inner : Scope}
    (definition : inner.definition = env.definition)
    (binders : inner.binders.val = ty :: env.binders.val)
    (run : InputWrites index rp inner none expr value) :
    InputWrites index rp env (some ty) expr value := by
  constructor
  · intro s
    obtain ⟨events,layout,proof⟩ := run.scheduled s
    refine ⟨events,layout,?_⟩
    intro M host m live state prior physical here passed
    unfold leastWithHost
    rw [try_least_in_some _ _ _ _ _ _ _ _ definition binders]
    exact proof physical here passed
  · intro s M host m live state prior physical here passed
    unfold leastWithHost
    rw [try_least_in_some _ _ _ _ _ _ _ _ definition binders]
    exact run.observed physical here passed

end Lemma.Link.PlanRoom
