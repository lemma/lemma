module
public import Proofs.ExecutionUnitFrame
public import Proofs.Apply.UnitCells
public import Proofs.Reasons.BinderHost

/-! The two unit callers use the same size walk. At iteration i the
buffer has at most i entries and the heap has at most i new frames. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom F1 Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {first h out : heap.Heap} {ctx : context.Ctx}
    {names : Slice (Usize × Usize)} {os : Slice outcome.Outcome}
    {nl : List (Nat × Nat)} {os' : List Outcome} {final : alloc.vec.Vec outcome.Place}

structure SizeInputs (ctx : context.Ctx) (h : heap.Heap) (names : Slice (Usize × Usize))
    (os : Slice outcome.Outcome) (nl : List (Nat × Nat)) (os' : List Outcome) : Prop where
  tables : TablesRep ctx.program ctx.annotations ctx.tables
  namesRep : List.Forall₂ (fun (p : Usize × Usize) (q : Nat × Nat) =>
    NatRep p.1 q.1 ∧ NatRep p.2 q.2) names.val nl
  values : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val h) os.val os'
  found : ∀ (j : Nat) (q : Nat × Nat) (o : Outcome), nl[j]? = some q → os'[j]? = some o →
    (∃ I, o = .val (.inst I)) → ∃ i, ExprRep ctx.program.exprs.nodes.val i (.sizeOf q.1 q.2)
  room : h.cells.val.length + names.val.length + 1 ≤ Usize.max

private theorem unit_frames {state : M} {prior : List Event} {h : heap.Heap}
    {pl : alloc.vec.Vec outcome.Place} {i : Usize}
    (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (data : SizeInputs ctx first names os nl os')
    (grew : Grew ctx.program.exprs.nodes.val first h i.val) (used : pl.val.length ≤ i.val)
    (ordinary : units.try_size_places_loop directFrames ctx.program ctx.annotations ctx.tables ctx.request
        h names os () pl i = ok (.Ok final,out,())) :
    let call := units.try_size_places_loop (cells.FrameBuffer.Blanket host)
        ctx.program ctx.annotations ctx.tables ctx.request h names os state pl i
    ∃ writes, SizeFrameWrites (Collection (first.cells.val.length + names.val.length) 0 8)
        (names.val.length - i.val) writes ∧ ∃ next,
      (call = ok (.Ok final,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends first partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  rw [size_places_unroll] at ordinary
  rw [size_places_unroll]
  simp only [units.try_size_places_loop.body] at ordinary ⊢
  by_cases hi : i < Slice.len names
  case neg =>
    simp only [hi,↓reduceIte,bind_ok] at ordinary ⊢
    cases ok_injective ordinary
    exact ⟨[],.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  by_cases ho : i < Slice.len os
  case neg =>
    simp only [hi,ho,↓reduceIte,bind_ok] at ordinary ⊢
    cases ok_injective ordinary
    exact ⟨[],.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  have hn := data.namesRep.length_eq
  have hv := data.values.length_eq
  have top : i.val < names.val.length := by scalar_tac
  have take : i.val < os.val.length := by scalar_tac
  have atName := List.getElem?_eq_getElem top
  have atValue := List.getElem?_eq_getElem take
  have nameIr := List.getElem?_eq_getElem (show i.val < nl.length by omega)
  have valueIr := List.getElem?_eq_getElem (show i.val < os'.length by omega)
  have matchName := forall₂_getElem?' data.namesRep atName nameIr
  have val := heapExtends_outcome grew.1 (forall₂_getElem?' data.values atValue valueIr)
  have room : h.cells.val.length + 2 ≤ Usize.max := by have := data.room; have := grew.2.2.1; omega
  obtain ⟨opt,dst,one,added,_⟩ := size_place_spec grew.2.1 data.tables room matchName val
    (data.found _ _ _ nameIr valueIr)
  have idx : Slice.index_usize names i = ok names.val[i.val] := by simp [Slice.index_usize,atName]
  have idx' : Slice.index_usize os i = ok os.val[i.val] := by simp [Slice.index_usize,atValue]
  simp only [hi,ho,↓reduceIte,idx,idx',bind_ok] at ordinary ⊢
  obtain ⟨front,charge,mid,⟨call,active,grants⟩ | ⟨reason,halt,stop⟩⟩ :=
    b.unit_frame (bound := first.cells.val.length + names.val.length) width here paid room
      (by have := grew.2.2.1; omega) one
  case inr =>
    refine ⟨front,?_,mid,.inr ⟨reason,h,?_,grew.1,grew.2.1,stop⟩⟩
    · simpa only [List.append_nil] using
        SizeFrameWrites.next (total := names.val.length - i.val) (n := 0) (by omega) charge .empty
    · simp [halt,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  simp only [directFrames,one,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_assoc] at ordinary
  obtain ⟨row,push,rest⟩ := (bind_eq_ok ..).mp ordinary
  obtain ⟨j,inc,rest⟩ := (bind_eq_ok ..).mp rest
  have hj : j.val = i.val + 1 := (usize_add_eq_ok.mp inc).2
  have more : Grew ctx.program.exprs.nodes.val first dst j.val := by rw [hj]; exact grew.trans added
  have len : row.val.length ≤ j.val := by
    cases opt with
    | none => cases ok_injective push; omega
    | some p => rw [Replay.vec_push_ok_val push,List.length_append]; simp; omega
  obtain ⟨later,cost,next,ok⟩ := unit_frames b width active grants data more len rest
  refine ⟨_,.next (by omega) charge cost,next,?_⟩
  rw [← List.append_assoc]
  simpa only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,push,inc] using ok
termination_by names.val.length - i.val
decreasing_by omega

theorem StrictHost.size_places (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (wf : WfHeap ctx.program.exprs.nodes.val h) (data : SizeInputs ctx h names os nl os')
    (ordinary : units.size_places ctx h names os = ok (final,out)) :
    let call := units.try_size_places (cells.FrameBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket outcome.Place host) ctx h names os state
    ∃ writes, SizePlacesCost (h.cells.val.length + names.val.length) b.place.val
        names.val.length writes ∧ ∃ next,
      (call = ok (.Ok final,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  obtain ⟨mid,⟨start,active,grants⟩ | ⟨reason,start,bytes,denied⟩⟩ :=
    CopyTrace.checked_fresh b.places width ⟨here,paid⟩ names.len
  all_goals change plan.premises.TableBuffer.Blanket.fresh outcome.Place host state names.len = _ at start
  · obtain ⟨⟨decision,dst,⟨⟩⟩,call,pl,success,_,_⟩ := s1_spec_exists
      (size_places_loop_spec wf data.tables names os nl os' data.namesRep data.values data.found data.room)
    change decision = .Ok pl at success
    subst decision
    simp only [units.size_places,units.try_size_places,
      plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,call] at ordinary
    cases ok_injective ordinary
    obtain ⟨later,cost,next,result⟩ := unit_frames b width active grants data (Grew.refl wf)
      (by simp [alloc.vec.Vec.new]) call
    refine ⟨_,⟨later,rfl,cost⟩,next,?_⟩
    rw [← List.append_assoc]
    simpa only [units.try_size_places,start,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      Slice.len_val] using result
  · refine ⟨freshEvents names.val.length b.place.val,⟨[],by simp,.empty⟩,mid,
      .inr ⟨reason,h,?_,heapExtends_refl _,wf,?_⟩⟩
    · simp [units.try_size_places,start,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

end Lemma.Ir.Execution
