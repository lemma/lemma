module
public import Proofs.Steps.GivenAmountLoop

/-! The path pass of a supplied amount either asks for the first
unresolved member or passes all of its reads to the size gather. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval

abbrev FactorResult := core.result.Result (alloc.vec.Vec outcome.Place × outcome.Outcome) outcome.Place

def FactorOutcome (reads : alloc.vec.Vec outcome.Place) (r : FactorResult) (step : outcome.Stepped) : Prop :=
  match r with
  | .Err p => step = .Need p 0#usize
  | .Ok (rs,o) => ∃ full, step = .Done full o ∧ full.val = reads.val ++ rs.val

abbrev amountCall (A : AmIn) (h : heap.Heap) (reads : alloc.vec.Vec outcome.Place)
    (os : alloc.vec.Vec outcome.Outcome) (i : Usize) :=
  given.reads_amount_loop0 A.ctx.program A.ctx.annotations A.ctx.tables A.ctx.request h A.memo A.known
    A.s.frame A.s.instance A.s.definition A.s.label A.s.ty A.n A.fs reads os i

variable {A : AmIn} {h dst out : heap.Heap} {reads : alloc.vec.Vec outcome.Place}
    {os : alloc.vec.Vec outcome.Outcome} {i : Usize} {rs : List Place} {xs : List Outcome}
    {step result : outcome.Stepped} {f : request.ReqFactor} {r : FactorResult}

theorem amount_at_end (full : A.fs.val.length ≤ i.val)
    (run : amountCall A h reads os i = ok (result,out)) :
    given.amount_sizes A.ctx h A.memo A.s A.n A.fs ⟨reads,os⟩ = ok (result,out) := by
  unfold amountCall at run
  rw [am_loop_def] at run
  obtain ⟨r,body,more⟩ := Lemma.Link.Cursor.cursor_loop_ok _ _ _ run
  obtain ⟨y,call,eq⟩ := (am_end_ok A.ctx A.memo A.known A.s A.n A.fs h reads os i full).2 r body
  rw [eq] at more
  rcases more with ⟨_,bad,_⟩ | done
  · contradiction
  · rw [ControlFlow.done.inj done] at call
    exact call

def FactorAdvance (A : AmIn) (os : alloc.vec.Vec outcome.Outcome) (i : Usize)
    (dst : heap.Heap) (step result : outcome.Stepped) (out : heap.Heap) : Prop :=
  match step with
  | .Need p k => result = .Need p k ∧ out = dst
  | .Done full o => ∃ os' j rs' xs', os.push o = ok os' ∧ i + 1#usize = ok j ∧ j.val = i.val + 1 ∧
      AmState A dst full os' j.val rs' xs' ∧ amountCall A dst full os' j = ok (result,out)

theorem amount_next (H : AmHyps) (okA : AmOk A) (atI : AmState A h reads os i.val rs xs)
    (lt : i.val < A.fl.length) (get : A.fs.val[i.val]? = some f)
    (run : amountCall A h reads os i = ok (result,out)) :
    ∃ r dst, given.read_factor A.ctx h A.memo A.known A.s f.path = ok (r,dst) ∧
      ∀ step, FactorOutcome reads r step → FactorAdvance A os i dst step result out := by
  unfold amountCall at run
  rw [am_loop_def] at run
  obtain ⟨t,body,more⟩ := Lemma.Link.Cursor.cursor_loop_ok _ _ _ run
  change given.reads_amount_loop0.body A.ctx.program A.ctx.annotations A.ctx.tables A.ctx.request
    A.memo A.known A.s.frame A.s.instance A.s.definition A.s.label A.s.ty A.n A.fs h reads os i = ok t at body
  have preserve := (am_step_sound H A okA atI lt body).1
  rw [am_body_eq A.ctx A.memo A.known A.s A.n A.fs h reads os i f
    (by rw [okA.len_eq]; exact lt) get] at body
  obtain ⟨⟨r,dst⟩,call,advance⟩ := (bind_eq_ok ..).mp body
  refine ⟨r,dst,call,?_⟩
  intro step kept
  cases r with
  | Err p =>
    change step = _ at kept
    subst step
    have eq := ok_injective (advance.symm.trans (amCont_err reads os i p dst))
    subst t
    rcases more with ⟨_,bad,_⟩ | done
    · contradiction
    · exact ⟨(congrArg Prod.fst (ControlFlow.done.inj done)).symm,
        (congrArg Prod.snd (ControlFlow.done.inj done)).symm⟩
  | Ok pair =>
    obtain ⟨places,o⟩ := pair
    obtain ⟨full,rfl,order⟩ := kept
    obtain ⟨ps,os',j,push,add,inc,rfl⟩ := amCont_ok_iff reads os i places o dst advance
    have room := full.property
    rw [order,List.length_append] at room
    obtain ⟨ps',other,order'⟩ := s1_spec_exists (ga_places_loop0 reads places room)
    have agree := ok_injective (push.symm.trans other)
    subst ps'
    have same := alloc.vec.Vec.ext full ps (order.trans order'.symm)
    subst ps
    obtain ⟨rs',xs',atJ,plus⟩ := preserve dst full os' j rfl
    rcases more with ⟨state,eq,rest⟩ | bad
    · cases ControlFlow.cont.inj eq
      exact ⟨os',j,rs',xs',add,inc,plus,by rw [plus]; exact atJ,rest⟩
    · contradiction

end Lemma.Ir.Execution

namespace Lemma.Ir.Execution

open Lemma.eval

theorem sizes_cursor {A : AmIn} {h out : heap.Heap} {p : outcome.Place} {k : Usize}
    {reads : alloc.vec.Vec outcome.Place} {os : alloc.vec.Vec outcome.Outcome}
    (call : given.amount_sizes A.ctx h A.memo A.s A.n A.fs ⟨reads,os⟩ = ok (.Need p k,out)) :
    k = 0#usize := by
  unfold given.amount_sizes at call
  obtain ⟨⟨names,exps⟩,_,next⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨sizes,mid⟩,_,rest⟩ := (bind_eq_ok ..).mp next
  obtain ⟨got,_,answer⟩ := (bind_eq_ok ..).mp rest
  cases got with
  | Need q => cases ok_injective answer; rfl
  | Got values =>
    obtain ⟨_,_,a⟩ := (bind_eq_ok ..).mp answer
    obtain ⟨_,_,b⟩ := (bind_eq_ok ..).mp a
    obtain ⟨⟨all,dst⟩,_,c⟩ := (bind_eq_ok ..).mp b
    cases all with
    | Violation o => cases ok_injective c
    | Values vs =>
      obtain ⟨_,_,d⟩ := (bind_eq_ok ..).mp c
      obtain ⟨_,_,e⟩ := (bind_eq_ok ..).mp d
      obtain ⟨_,_,f⟩ := (bind_eq_ok ..).mp e
      obtain ⟨⟨opt,finalHeap⟩,_,last⟩ := (bind_eq_ok ..).mp f
      cases opt <;> simp [uncurry] at last

theorem amount_cursor {A : AmIn} {h out : heap.Heap} {p : outcome.Place} {k : Usize}
    {reads : alloc.vec.Vec outcome.Place} {os : alloc.vec.Vec outcome.Outcome}
    {rs : List Place} {xs : List Outcome} {i : Usize}
    (helpers : AmHyps) (okA : AmOk A) (atI : AmState A h reads os i.val rs xs)
    (run : amountCall A h reads os i = ok (.Need p k,out)) : k = 0#usize := by
  by_cases lt : i.val < A.fl.length
  case neg =>
    exact sizes_cursor (A := A) (amount_at_end (by rw [okA.len_eq]; omega) run)
  unfold amountCall at run
  rw [am_loop_def] at run
  obtain ⟨t,body,more⟩ := Lemma.Link.Cursor.cursor_loop_ok _ _ _ run
  change given.reads_amount_loop0.body A.ctx.program A.ctx.annotations A.ctx.tables A.ctx.request
    A.memo A.known A.s.frame A.s.instance A.s.definition A.s.label A.s.ty A.n A.fs h reads os i = ok t at body
  obtain ⟨preserve,finish⟩ := am_step_sound helpers A okA atI lt body
  rcases more with ⟨⟨dst,full,vs,j⟩,eq,rest⟩ | done
  · obtain ⟨rs',xs',atJ,plus⟩ := preserve dst full vs j eq
    exact amount_cursor helpers okA (i := j) (by rw [plus]; exact atJ) rest
  · obtain ⟨q,eq⟩ := (finish _ done).1
    exact (outcome.Stepped.Need.inj eq).2
termination_by A.fl.length - i.val
decreasing_by omega

end Lemma.Ir.Execution
