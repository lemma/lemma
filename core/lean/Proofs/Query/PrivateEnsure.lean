module
public import Proofs.Query.PrivateAdvance
public import Proofs.Query.RustWorldEnsure2

/-! Generated ensure turns and the push sequence in reverse operand order. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Link.HeapSpec Lemma.Machine

namespace Lemma.Link.QueryWorld

abbrev EnsureState := eval.query.world.World × eval.heap.Heap × alloc.vec.Vec Usize
abbrev EnsureEnd := WTup eval.heap.Heap

def ensureBody (z : EnsureState) :=
  eval.query.world.World.ensure_loop0.body z.1 z.2.1 z.2.2

inductive PushPrefix (check : PrivateCheck) (more : alloc.vec.Vec eval.outcome.Place)
    (W : eval.query.world.World) (st : alloc.vec.Vec Usize) (k : Usize) :
    eval.query.world.World → alloc.vec.Vec Usize → Nat → Prop where
  | start : PushPrefix check more W st k W st k.val
  | next {V a j x X b i} : PushPrefix check more W st k V a (j + 1) →
      more.val[j]? = some x → V.push_need x a = ok (X,b) → Padded V X 0 →
      b.val = pushTop a.val i → check.stack b.val → PushPrefix check more W st k X b j

def AfterAdvance (check : PrivateCheck) (st : alloc.vec.Vec Usize) (i top : Usize)
    (q : CanonAnswer) (z : EnsureState) : Prop :=
  match q.1 with
  | .Ok _ => ∃ a, alloc.vec.Vec.resize core.clone.CloneUsize st i 0#usize = ok a ∧
      a.val = st.val.take i.val ∧ z = ({ q.2.1 with waiting := q.2.1.waiting.set top false },q.2.2,a)
  | .Err p => ∃ more V a j,
      alloc.slice.Slice.to_vec eval.outcome.Place.Insts.CoreCloneClone q.2.1.wanted.deref = ok more ∧
      more.val = q.2.1.wanted.val ∧ check.places more.val.length ∧
      PushPrefix check more {q.2.1 with wanted := alloc.vec.Vec.new _} st more.len V a 0 ∧
      V.push_need p a = ok (z.1,z.2.2) ∧ Padded V z.1 0 ∧
      z.2.2.val = pushTop a.val j ∧ z.2.1 = q.2.2

def EnsureTurn (check : PrivateCheck) (z : EnsureState) (step : ControlFlow EnsureState EnsureEnd) : Prop :=
  check.heap z.2.1 ∧ check.stack z.2.2.val ∧
    match step with
    | .done t => z.2.2.val = [] ∧ t = tup z.1 z.2.1
    | .cont u => ∃ i top q,
        z.2.2.len - 1#usize = ok i ∧ z.2.2.val[i.val]? = some top ∧
        let live := { z.1 with waiting := z.1.waiting.set top true }
        live.advance z.2.1 top = ok q ∧ AdvanceRun check live z.2.1 top q ∧
        AfterAdvance check z.2.2 i top q u

def EnsureRun (check : PrivateCheck) (W : eval.query.world.World) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (id : Usize) (V : eval.query.world.World) (hv : eval.heap.Heap) : Prop :=
  ∃ X st, W.id p = ok (id,X) ∧ (alloc.vec.Vec.new Usize).push id = ok st ∧
    st.val = [id] ∧ History ensureBody (EnsureTurn check) (X,h,st) (tup V hv)

/-- A close visit can extend the heap while routing between consecutive ensures. -/
abbrev EnsureCheck := eval.query.world.World → eval.heap.Heap → eval.outcome.Place →
    Usize → eval.query.world.World → eval.heap.Heap → Prop

abbrev SpanCheck := eval.query.world.World → eval.heap.Heap → eval.query.world.World → eval.heap.Heap → Prop

inductive PrivatePath (paid : EnsureCheck) :
    eval.query.world.World → eval.heap.Heap → eval.query.world.World → eval.heap.Heap → Prop where
  | extend {W h hv} : HeapExtends h hv → PrivatePath paid W h W hv
  | copy {W : eval.query.world.World} {h p r} : W.recall h p = ok (.Ok r,W,h) →
      ChildRecord W h r → PrivatePath paid W h W h
  | call {W h p id V hv} : W.ensure h p = ok (id,V,hv) → paid W h p id V hv → PrivatePath paid W h V hv
  | trans {W h V hv X hx} : PrivatePath paid W h V hv → PrivatePath paid V hv X hx →
      PrivatePath paid W h X hx

def Recorded (W : eval.query.world.World) (h : eval.heap.Heap) (p : eval.outcome.Place)
    (id : Usize) (V : eval.query.world.World) (hv : eval.heap.Heap) : Prop :=
  ∃ P : Program, ∃ A N, P.queryRoom A N ≤ roomCap ∧ EnsureRun (ledgerCheck P A N) W h p id V hv

structure PrivateKeep (W : eval.query.world.World) (h : eval.heap.Heap)
    (V : eval.query.world.World) (hv : eval.heap.Heap) : Prop where
  memo : MemoKeep W V
  path : PrivatePath Recorded W h V hv

theorem PrivateKeep.refl (W h) : PrivateKeep W h W h :=
  ⟨.refl _,.extend (heapExtends_refl _)⟩

theorem PrivateKeep.trans {W h V hv X hx} (a : PrivateKeep W h V hv) (b : PrivateKeep V hv X hx) :
    PrivateKeep W h X hx := ⟨a.memo.trans b.memo,a.path.trans b.path⟩

theorem PrivateKeep.extend {W h V hv hx} (a : PrivateKeep W h V hv) (e : HeapExtends hv hx) :
    PrivateKeep W h V hx := ⟨a.memo,a.path.trans (.extend e)⟩


theorem historyGhost {S T D : Type} {rel : D → D → Prop} (wf : WellFounded rel)
    (inv : S → D → Prop) (post : T → Prop) (body : S → Result (ControlFlow S T))
    (tag : S → ControlFlow S T → Prop) (start : S)
    (step : ∀ x d, inv x d → body x ⦃ r => tag x r ∧ match r with
        | .done z => post z
        | .cont y => ∃ e, inv y e ∧ rel e d ⦄)
    (d : D) (init : inv start d) :
    loop body start ⦃ t => History body tag start t ∧ post t ⦄ := by
  refine loop_ghost wf (fun x k => inv x k ∧ ∀ t, History body tag x t → History body tag start t)
    _ body ?_ d start ⟨init,fun _ path => path⟩
  rintro x k ⟨state,pre⟩
  obtain ⟨r,eq,cost,valid⟩ := spec_imp_exists (step x k state)
  rw [eq,spec_ok]
  cases r with
  | done t => exact ⟨pre _ (.stop eq cost),valid⟩
  | cont y =>
    obtain ⟨e,after,lt⟩ := valid
    exact ⟨e,⟨after,fun t tail => pre t (.more eq cost tail)⟩,lt⟩

end Lemma.Link.QueryWorld
