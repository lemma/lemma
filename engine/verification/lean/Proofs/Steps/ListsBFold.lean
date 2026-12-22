module
public import Proofs.Machine.History
public import Proofs.Steps.FoldArithmetic
public import Proofs.Steps.ListsCells
public import Proofs.Steps.ListsMemo
public import Proofs.Steps.PureGets
public import Proofs.Steps.ListsBKeep
public import Proofs.Steps.StepRaise
public import Proofs.Steps.KeyedBasics
public import Proofs.PrimitiveSound
public import Proofs.TypeSound.F_Fold
public import Proofs.F1.PrimOut
public import Proofs.CommonRust

/-! `fold_out`, `sum_out` and `product_out` of `engine/src/core/eval/lists.rs` against
`Ir.foldOut`, `Ir.sumOut` and `Ir.productOut`. The fold keeps what each step makes as an operand
(`F1.applied_to_spec` for the first step, `lb_fold_step_spec` for the others) and makes a value of
the heap of it only at the end, or for the requirement of a failing step. A fold of values of the
type `T` of an operator that keeps it (`FoldSide`) has values of bounded dimension: the values of a
type are of the dimensions of that type, which are within 1,024 (`Ty.WF`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

/-- What a pure function needs of its environment, without the room of the heap: `PureEnv` without
`HeapRoom`. -/
def PurePre (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) : Prop :=
  ProgramRep ctx.program c.prog ∧ WfProgram ctx.program ∧
    WfHeap ctx.program.exprs.nodes.val heap ∧ c.δ = δRust ∧ CellsSmall heap ∧
    TablesRep ctx.program ctx.annotations ctx.tables

theorem fold_operands {T : Elem} {a x : Value} (ha : a.OfElem T) (hx : x.OfElem T) :
    Operands [a, x] [T, T] [none, none] := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl <;> assumption
  · intro p hp q hq
    simp at hp
    rcases hp with rfl | rfl <;> simp at hq

/-- A primitive that keeps the type `T`, of two values of it, gives a value of it. -/
theorem lb_primOut_ofElem {c : Ctx} {Φ : Frame} {op : Op} {T : Elem} {a x v : Value}
    (hop : opType op [(T, none), (T, none)] = some T) (ha : a.OfElem T) (hx : x.OfElem T)
    (h : primOut c Φ op [a, x] = some (.val v)) : v.OfElem T := by
  obtain ⟨res, hres, hok⟩ := primitiveSound c.δ op [a, x] [T, T] [none, none] T (fold_operands ha hx) hop
  unfold primOut at h
  rw [hres] at h
  cases res with
  | ok r' =>
    simp only [Option.map_some, Option.some.injEq, Outcome.val.injEq] at h
    subst h
    exact hok _ rfl
  | error cause =>
    simp [Ctx.raise] at h

theorem lb_foldOut_ok {c : Ctx} {Φ : Frame} {op : Op} {a x v : Value} {rest : List Value}
    (h : op.apply c.δ [a, x] = some (.ok v)) :
    foldOut c Φ op a (x :: rest) = foldOut c Φ op v rest := by
  simp only [foldOut, h]

theorem lb_foldOut_error {c : Ctx} {Φ : Frame} {op : Op} {a x : Value} {rest : List Value}
    {cause : Cause} (h : op.apply c.δ [a, x] = some (.error cause)) :
    foldOut c Φ op a (x :: rest) = some (c.raise Φ (cause.requirement op [a, x])) := by
  simp only [foldOut, h]

theorem lb_foldOut_none {c : Ctx} {Φ : Frame} {op : Op} {a x : Value} {rest : List Value}
    (h : op.apply c.δ [a, x] = none) : foldOut c Φ op a (x :: rest) = none := by
  simp only [foldOut, h]

/-- The value at a position of a slice of values. -/
theorem lb_elem_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap} {vs : Slice Usize}
    {xs : List Value} (hvs : ValuesRep nodes heap vs xs) {j : Nat} (hj : j < xs.length)
    (hjv : j < vs.val.length) : ValueRep nodes heap vs.val[j].val xs[j] := by
  obtain ⟨y, hy, hr⟩ := s1_forall₂_getElem hvs (i := j) (by simpa using hjv)
  rw [List.getElem?_eq_getElem hj] at hy
  cases hy
  simpa using hr

/-- A step of the fold after the first: the operand made so far and a value of the heap. -/
theorem lb_fold_step_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (op : ir.syntax.Op) (m : primitives.Operand)
    (hm : primitives.Operand.Ok m) (hmk : ∀ p ∈ m.dimension.val, p.1.val < measureLimit)
    (v : Usize) (x : Value) (hv : ValueRep nodes heap v.val x)
    (h2 : ∀ y ∈ [m.toValue, x], F1.DimensionRoom y)
    (hxb : ∀ y ∈ [m.toValue, x], y.DimBounded)
    (hrb : ∀ w, Op.apply δRust op.toIr [m.toValue, x] = some (.ok w) → w.DimBounded) :
    foldApplied heap op m v ⦃ a =>
      F1.AppliedOk a (Op.apply δRust op.toIr [m.toValue, x]) ⦄ := by
  rw [fold_step_call]
  have ho := F1.operand_of_spec hv
  cases hvx : Ir.view x with
  | none =>
    simp only [hvx] at ho
    step with ho as ⟨o, hoo⟩
    subst hoo
    simp only [spec_ok]
    rw [F1.apply_none_of_view_none (F1.mapM_view_none ⟨x, by simp, hvx⟩)]
    exact ⟨trivial, (fun y hy => by cases hy), (fun o ho => by cases ho)⟩
  | some p =>
    simp only [hvx] at ho
    obtain ⟨o, hoe, y, hoy, hy⟩ := spec_imp_exists ho
    subst hoy
    rw [hoe, bind_ok]
    simp only
    exact F1.apply_operands_spec op _ [m.toValue, x] h2
      (.cons (F1.operandOf_toValue hm hmk) (.cons hy .nil)) hxb hrb

/-- What the fold has made: nothing yet (the value is the accumulator `a` of the heap), or an
operand that stands for the value. -/
def MadeRep (a : Value) : Option primitives.Operand → Value → Prop
  | none, ak => ak = a
  | some m, ak => primitives.Operand.Ok m ∧ (∀ p ∈ m.dimension.val, p.1.val < measureLimit) ∧
      m.toValue = ak

abbrev directFold := plan.occurrences.Direct.Insts.Lemma_irEvalListsFoldBuffer

abbrev foldBody (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize) (op : ir.syntax.Op)
    (acc : Usize) (vs : Slice Usize) (z : Unit × Option primitives.Operand × Usize) :=
  eval.lists.try_fold_out_loop.body directFold ctx.program ctx.annotations ctx.tables ctx.request
    h f op acc vs z.1 z.2.1 z.2.2

def FoldState (nodes : List ir.program.Node) (h : eval.heap.Heap) (op : ir.syntax.Op)
    (acc : Usize) (vs : Slice Usize) (made : Option primitives.Operand) (k : Usize) : Prop :=
  k.val ≤ vs.val.length ∧ ∃ a bk T xs, ValueRep nodes h acc.val a ∧
    ValuesRep nodes h vs xs ∧ FoldSide (opIr op) T xs ∧ MadeRep a made bk ∧ bk.OfElem T

def FoldTrace (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize) (op : ir.syntax.Op)
    (acc : Usize) (vs : Slice Usize) (made : Option primitives.Operand) (k : Usize)
    (r : Option eval.outcome.Outcome × eval.heap.Heap) :=
  Machine.History (foldBody ctx h f op acc vs) (fun z _ =>
    FoldState ctx.program.exprs.nodes.val h op acc vs z.2.1 z.2.2)
    ((),made,k) (.Ok r.1,r.2,())

/-- The loop of `fold_out`: the fold of the values from position `k` on, from what is made so far.
Only the result is a value of the heap, or the requirement of a failing step. -/
theorem lb_fold_loop_history {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hpre : PurePre ctx heap c) (hroom : heap.cells.val.length + 16 < Usize.max)
    (frame : Usize) (Φ : Frame) (op : ir.syntax.Op) (vs : Slice Usize)
    (xs : List Value) (T : Elem) (hside : FoldSide (opIr op) T xs)
    (dims : ∀ x : Value, x.OfElem T → F1.DimensionRoom x)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (acc : Usize) (a : Value) (hacc : ValueRep ctx.program.exprs.nodes.val heap acc.val a)
    (made : Option primitives.Operand) (k : Usize) (ak : Value) (hk : k.val ≤ vs.val.length)
    (hmk : made.isSome → 1 ≤ k.val) (hm : MadeRep a made ak) (hakT : ak.OfElem T) :
    eval.lists.try_fold_out_loop directFold ctx.program ctx.annotations ctx.tables ctx.request heap
      frame op acc vs () made k ⦃ r => ∃ answer, r.1 = .Ok answer ∧
      FoldTrace ctx heap frame op acc vs made k (answer,r.2.1) ∧
      Grew ctx.program.exprs.nodes.val heap r.2.1 (4 * vs.val.length) ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2.1 answer
        (foldOut c Φ (opIr op) ak (xs.drop k.val)) ⦄ := by
  have hlv : xs.length = vs.val.length := by simpa using hvs.length_eq.symm
  have hwf := hpre.2.2.1
  have hδ : c.δ = δRust := hpre.2.2.2.1
  have hopE : opIr op = op.toIr := F1.opIr_eq op
  have hsm := hpre.2.2.2.2.1
  unfold eval.lists.try_fold_out_loop
  refine spec_mono (Machine.history
    (post := fun r => match r.1 with
      | .Err _ => False
      | .Ok answer => Grew ctx.program.exprs.nodes.val heap r.2.1 (4 * vs.val.length) ∧
          OptOutcomeRep ctx.program.exprs.nodes.val r.2.1 answer
            (foldOut c Φ (opIr op) ak (xs.drop k.val)))
    (work := fun z _ => FoldState ctx.program.exprs.nodes.val heap op acc vs z.2.1 z.2.2)
    (measure := fun (q : Unit × Option primitives.Operand × Usize) => vs.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ vs.val.length ∧ (q.2.1.isSome → 1 ≤ q.2.2.val) ∧
      ∃ bk, MadeRep a q.2.1 bk ∧ bk.OfElem T ∧
        foldOut c Φ (opIr op) bk (xs.drop q.2.2.val) = foldOut c Φ (opIr op) ak (xs.drop k.val))
    (body := foldBody ctx heap frame op acc vs) (start := ((),made,k)) ?_ ?_) ?_
  · rintro ⟨⟨⟩,md,j⟩ ⟨hj,hmj,bk,hbk,hbkT,hf⟩
    simp only at hj hmj hbk hbkT hf ⊢
    refine spec_mono ?_ (fun _ facts => ⟨⟨hj,a,bk,T,xs,hacc,hvs,hside,hbk,hbkT⟩,facts⟩)
    unfold foldBody eval.lists.try_fold_out_loop.body
    by_cases hlt : j < Slice.len vs
    · have hlt' : j.val < vs.val.length := by
        have := Slice.len_val vs
        scalar_tac
      rw [ite_eq_left hlt]
      have hjx : j.val < xs.length := by omega
      have hxj := lb_elem_rep hvs hjx hlt'
      have hxjT : xs[j.val].OfElem T := hside.2.2 _ (List.getElem_mem hjx)
      have h2 : ∀ y ∈ [bk, xs[j.val]], F1.DimensionRoom y := by
        intro y hy
        apply dims
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact hbkT
        · exact hxjT
      have hxb : ∀ y ∈ [bk, xs[j.val]], y.DimBounded := by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact hside.2.1 _ hbkT
        · exact hside.2.1 _ hxjT
      have hrb : ∀ v, Op.apply δRust op.toIr [bk, xs[j.val]] = some (.ok v) → v.DimBounded := by
        intro v hv
        apply hside.2.1
        apply lb_primOut_ofElem (c := c) (Φ := Φ) hside.1 hbkT hxjT
        simp [primOut, hδ, hopE, hv]
      have hdrop : xs.drop j.val = xs[j.val] :: xs.drop (j.val + 1) :=
        List.drop_eq_getElem_cons hjx
      have hroom1 : heap.cells.val.length + 2 ≤ Usize.max := by omega
      cases md with
      | none =>
        simp only [MadeRep] at hbk
        subst hbk
        simp only
        step as ⟨xj, hxj'⟩
        simp only [Std.lift,bind_ok,
          plan.occurrences.Direct.Insts.Lemma_irEvalListsFoldBuffer.first,
          plan.occurrences.Direct.Insts.Lemma_irEvalListsFoldBuffer.fault,
          plan.occurrences.Direct.Insts.Lemma_irEvalListsFoldBuffer.reject,
          Std.bind_assoc,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        let v2 := Array.to_slice (Array.make 2#usize [acc,xj])
        have hvs2 : ValuesRep ctx.program.exprs.nodes.val heap v2
            [bk, xs[j.val]] := by
          simp only [ValuesRep,v2,Array.to_slice,Array.make]
          exact .cons (by simpa using hacc) (.cons (by rw [hxj']; simpa using hxj) .nil)
        step with F1.applied_to_spec op v2 [bk, xs[j.val]] h2 hvs2 hxb hrb
          as ⟨ap, hap⟩
        obtain ⟨hap, hka, hkf⟩ := hap
        cases ap with
        | Done r =>
          cases hR : Op.apply δRust op.toIr [bk, xs[j.val]] with
          | none => rw [hR] at hap; exact hap.elim
          | some r' =>
            cases r' with
            | error cc => rw [hR] at hap; exact hap.elim
            | ok v =>
              rw [hR] at hap
              obtain ⟨hxv, rfl⟩ := hap
              have hR' : (opIr op).apply c.δ [bk, xs[j.val]] = some (.ok r.toValue) := by
                rw [hδ, hopE]; exact hR
              simp only
              step as ⟨j', hj'⟩
              refine ⟨by omega, fun _ => by omega, ⟨r.toValue, ⟨hxv.1, hka r rfl, rfl⟩,
                lb_primOut_ofElem (c := c) (Φ := Φ) hside.1 hbkT hxjT (by simp [primOut, hR']), ?_⟩, by omega⟩
              rw [hj', ← hf, hdrop]
              exact (lb_foldOut_ok hR').symm
        | Fault cause =>
          cases hR : Op.apply δRust op.toIr [bk, xs[j.val]] with
          | none => rw [hR] at hap; exact hap.elim
          | some r' =>
            cases r' with
            | ok v => rw [hR] at hap; exact hap.elim
            | error cc =>
              rw [hR] at hap
              have hR' : (opIr op).apply c.δ [bk, xs[j.val]] = some (.error cc) := by
                rw [hδ, hopE]; exact hR
              simp only
              let v3 := Array.to_slice (Array.make 2#usize [acc,xj])
              have hvs3 : ValuesRep ctx.program.exprs.nodes.val heap v3
                  [bk, xs[j.val]] := by
                simp only [ValuesRep,v3,Array.to_slice,Array.make]
                exact .cons (by simpa using hacc) (.cons (by rw [hxj']; simpa using hxj) .nil)
              step with F1.cause_requirement_spec hwf hroom1 op v3
                [bk, xs[j.val]] hvs3 cause cc hap (fun o ho => hkf o (by rw [ho]))
                as ⟨new, hg, hrq⟩
              obtain ⟨req,heap1⟩ := new
              dsimp only at hg hrq
              have hroom2 : heap1.cells.val.length + 4 ≤ Usize.max := by
                have := hg.2.2.1; omega
              step with s1_raise hpre.1 hpre.2.2.2.2.2 rfl hg.2.1 hpre.2.1.1 hroom2
                (hg.2.2.2 hsm) (Lemma.Link.HeapSpec.heapExtends_frame hg.1 hΦ) hrq (F1.cause_req_small _ (by
                  have : 4294967295 ≤ Usize.max := by scalar_tac
                  simp; omega))
                as ⟨raised, h2e, h2w, h2l, h2s, h2o⟩
              refine ⟨⟨HeapSpec.heapExtends_trans hg.1 h2e, h2w, by have := hg.2.2.1; omega,
                fun _ => h2s⟩, ?_⟩
              rw [← hf, hdrop, lb_foldOut_error hR']
              exact h2o
        | Undefined =>
          cases hR : Op.apply δRust op.toIr [bk, xs[j.val]] with
          | none =>
            have hR' : (opIr op).apply c.δ [bk, xs[j.val]] = none := by
              rw [hδ, hopE]; exact hR
            simp only [spec_ok]
            refine ⟨(Grew.refl hwf).mono (by omega), ?_⟩
            rw [← hf, hdrop, lb_foldOut_none hR']
            trivial
          | some r' => rw [hR] at hap; cases r' <;> exact hap.elim
      | some m =>
        obtain ⟨hmo, hmk', rfl⟩ := hbk
        have hj1 : 1 ≤ j.val := hmj rfl
        simp only
        step as ⟨xj, hxj'⟩
        obtain ⟨ap,execute,hap⟩ := spec_imp_exists (lb_fold_step_spec op m hmo hmk' xj xs[j.val]
          (by rw [hxj']; simpa using hxj) h2 hxb hrb)
        have read := foldApplied.direct execute
        simp only [
          plan.occurrences.Direct.Insts.Lemma_irEvalListsFoldBuffer.publish,
          plan.occurrences.Direct.Insts.Lemma_irEvalListsFoldBuffer.fault,
          plan.occurrences.Direct.Insts.Lemma_irEvalListsFoldBuffer.reject,
          read,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        obtain ⟨hap, hka, hkf⟩ := hap
        cases ap with
        | Done r =>
          cases hR : Op.apply δRust op.toIr [m.toValue, xs[j.val]] with
          | none => rw [hR] at hap; exact hap.elim
          | some r' =>
            cases r' with
            | error cc => rw [hR] at hap; exact hap.elim
            | ok v =>
              rw [hR] at hap
              obtain ⟨hxv, rfl⟩ := hap
              have hR' : (opIr op).apply c.δ [m.toValue, xs[j.val]] = some (.ok r.toValue) := by
                rw [hδ, hopE]; exact hR
              simp only
              step as ⟨j', hj'⟩
              refine ⟨by omega, fun _ => by omega, ⟨r.toValue, ⟨hxv.1, hka r rfl, rfl⟩,
                lb_primOut_ofElem (c := c) (Φ := Φ) hside.1 hbkT hxjT (by simp [primOut, hR']), ?_⟩, by omega⟩
              rw [hj', ← hf, hdrop]
              exact (lb_foldOut_ok hR').symm
        | Fault cause =>
          cases hR : Op.apply δRust op.toIr [m.toValue, xs[j.val]] with
          | none => rw [hR] at hap; exact hap.elim
          | some r' =>
            cases r' with
            | ok v => rw [hR] at hap; exact hap.elim
            | error cc =>
              rw [hR] at hap
              have hR' : (opIr op).apply c.δ [m.toValue, xs[j.val]] = some (.error cc) := by
                rw [hδ, hopE]; exact hR
              obtain ⟨⟨a2, heap1⟩, hvo, hg1, hrv⟩ :=
                spec_imp_exists (F1.value_of_operand_spec hwf hroom1 hmo hmk')
              simp only at hg1 hrv
              simp only [hvo, bind_ok]
              simp only [Std.lift,bind_ok]
              let v3 := Array.to_slice (Array.make 2#usize [a2,xj])
              have hvs3 : ValuesRep ctx.program.exprs.nodes.val heap1 v3
                  [m.toValue, xs[j.val]] := by
                simp only [ValuesRep,v3,Array.to_slice,Array.make]
                exact .cons (by simpa using hrv)
                  (.cons (by rw [hxj']; simpa using Lemma.Link.HeapSpec.heapExtends_value hg1.1 hxj) .nil)
              have hroom1' : heap1.cells.val.length + 2 ≤ Usize.max := by
                have := hg1.2.2.1; omega
              step with F1.cause_requirement_spec hg1.2.1 hroom1' op v3
                [m.toValue, xs[j.val]] hvs3 cause cc hap (fun o ho => hkf o (by rw [ho]))
                as ⟨new, hg, hrq⟩
              obtain ⟨req,heap2⟩ := new
              dsimp only at hg hrq
              have hroom2 : heap2.cells.val.length + 4 ≤ Usize.max := by
                have := hg1.2.2.1; have := hg.2.2.1; omega
              step with s1_raise hpre.1 hpre.2.2.2.2.2 rfl hg.2.1 hpre.2.1.1 hroom2
                (hg.2.2.2 (hg1.2.2.2 hsm)) (Lemma.Link.HeapSpec.heapExtends_frame hg.1 (Lemma.Link.HeapSpec.heapExtends_frame hg1.1 hΦ)) hrq
                (F1.cause_req_small _ (by
                  have : 4294967295 ≤ Usize.max := by scalar_tac
                  simp; omega)) as ⟨raised, h3e, h3w, h3l, h3s, h3o⟩
              refine ⟨⟨HeapSpec.heapExtends_trans (HeapSpec.heapExtends_trans hg1.1 hg.1) h3e, h3w,
                by have := hg1.2.2.1; have := hg.2.2.1; omega, fun _ => h3s⟩, ?_⟩
              rw [← hf, hdrop, lb_foldOut_error hR']
              exact h3o
        | Undefined =>
          cases hR : Op.apply δRust op.toIr [m.toValue, xs[j.val]] with
          | none =>
            have hR' : (opIr op).apply c.δ [m.toValue, xs[j.val]] = none := by
              rw [hδ, hopE]; exact hR
            simp only [spec_ok]
            refine ⟨(Grew.refl hwf).mono (by omega), ?_⟩
            rw [← hf, hdrop, lb_foldOut_none hR']
            trivial
          | some r' => rw [hR] at hap; cases r' <;> exact hap.elim
    · rw [ite_eq_right hlt]
      have hjn : j.val = vs.val.length := by
        have := Slice.len_val vs
        have : ¬ j.val < vs.val.length := fun h => hlt (by scalar_tac)
        omega
      have hjx : xs.drop j.val = [] := List.drop_of_length_le (by omega)
      rw [hjx] at hf
      simp only [foldOut] at hf
      cases md with
      | none =>
        simp only [MadeRep] at hbk
        subst hbk
        simp only [spec_ok]
        refine ⟨(Grew.refl hwf).mono (by omega), ?_⟩
        rw [← hf]
        exact .val hacc
      | some m =>
        obtain ⟨hmo, hmk', rfl⟩ := hbk
        have hj1 : 1 ≤ j.val := hmj rfl
        simp only [
          plan.occurrences.Direct.Insts.Lemma_irEvalListsFoldBuffer.publish,Std.bind_assoc,
          uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        step with F1.value_of_operand_spec hwf (by omega) hmo hmk' as ⟨made, hg1, hrv⟩
        refine ⟨hg1.mono (by omega), ?_⟩
        rw [← hf]
        exact .val hrv
  · exact ⟨hk, hmk, ak, hm, hakT, rfl⟩
  · rintro ⟨r,h,⟨⟩⟩ ⟨hist,post⟩
    cases r with
    | Err => exact False.elim post
    | Ok value => exact ⟨value,rfl,hist,post⟩

theorem lb_sum_out_history {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hpre : PurePre ctx heap c) (hroom : heap.cells.val.length + 18 ≤ Usize.max)
    (frame : Usize) (Φ : Frame) (ty : ir.syntax.Elem) (T : Elem) (vs : Slice Usize)
    (xs : List Value)
    (hside : FoldSide .add T xs) (dims : ∀ x : Value, x.OfElem T → F1.DimensionRoom x)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ) (hT : ElemRep ty T)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) :
    eval.lists.sum_out ctx heap frame ty vs ⦃ r =>
      (∀ o, r.1 = some o → ∃ z h1, eval.lists.zero_of
        plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer heap ty () = ok (.Ok (some z),h1,()) ∧
        WfHeap ctx.program.exprs.nodes.val h1 ∧ CellsSmall h1 ∧ FoldTrace ctx h1 frame .Add z vs none 0#usize r) ∧
      Grew ctx.program.exprs.nodes.val heap r.2 (4 * xs.length + 1) ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (sumOut c Φ T xs) ⦄ := by
  have hlv := hvs.length_eq
  simp only [List.length_map] at hlv
  unfold eval.lists.sum_out eval.lists.try_sum_out
  have hl1 : heap.cells.val.length + 2 ≤ Usize.max := by omega
  obtain ⟨⟨raw,heap1,⟨⟩⟩,hz,o,eq,hg,hmatch⟩ := spec_imp_exists
    (zero_of_spec heap ty T hpre.2.2.1 hl1 hT)
  dsimp only at hg hmatch eq
  subst raw
  simp only [plan.occurrences.Direct.Insts.Lemma_irEvalListsFoldBuffer,hz,uncurry,Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  cases o with
  | none =>
    have hn' : zeroOf T = none := by
      cases hzt : zeroOf T with
      | none => rfl
      | some x => rw [hzt] at hmatch; exact hmatch.elim
    simp only [Std.bind_ok,uncurry,plan.types.copied,spec_ok]
    refine ⟨(by intro o eq; cases eq),hg.mono (by omega), ?_⟩
    have hs : sumOut c Φ T xs = none := by simp [sumOut, hn']
    rw [hs]
    trivial
  | some z =>
    obtain ⟨x0, hx0, hzr⟩ : ∃ x0, zeroOf T = some x0 ∧
        ValueRep ctx.program.exprs.nodes.val heap1 z.val x0 := by
      cases hzt : zeroOf T with
      | none => rw [hzt] at hmatch; exact hmatch.elim
      | some x => rw [hzt] at hmatch; exact ⟨x, rfl, hmatch⟩
    have hpre1 : PurePre ctx heap1 c := ⟨hpre.1, hpre.2.1, hg.2.1, hpre.2.2.2.1, hg.2.2.2 hpre.2.2.2.2.1, hpre.2.2.2.2.2⟩
    have hroom1 : heap1.cells.val.length + 16 < Usize.max := by
      have h1 : heap1.cells.val.length ≤ heap.cells.val.length + 1 := hg.2.2.1
      omega
    have hΦ1 := Lemma.Link.HeapSpec.heapExtends_frame hg.1 hΦ
    have hvs1 : ValuesRep ctx.program.exprs.nodes.val heap1 vs xs :=
      List.Forall₂.imp (fun _ _ h => Lemma.Link.HeapSpec.heapExtends_value hg.1 h) hvs
    obtain ⟨⟨raw,h,⟨⟩⟩,call,o,eq,trace,hg2,hr⟩ := spec_imp_exists
      (lb_fold_loop_history hpre1 hroom1 frame Φ .Add vs xs T
      (by simpa [opIr] using hside) dims hΦ1 hvs1 z x0 hzr none 0#usize x0 (by simp) (by simp) rfl
      (FFold.zeroOf_ofElem hx0))
    dsimp only at eq trace hg2 hr
    subst raw
    simp only [eval.lists.try_fold_out,directFold] at call ⊢
    rw [call]
    simp only [bind_ok,uncurry,plan.types.copied,spec_ok]
    refine ⟨fun _ _ => ⟨z,heap1,rfl,hg.2.1,hpre1.2.2.2.2.1,trace⟩,?_⟩
    refine ⟨?_, ?_⟩
    · have := hg.trans hg2
      exact this.mono (by omega)
    · simp only [sumOut, hx0, Option.bind_some]
      simpa [opIr] using hr

theorem lb_sum_out_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hpre : PurePre ctx heap c) (hroom : heap.cells.val.length + 18 ≤ Usize.max)
    (frame : Usize) (Φ : Frame) (ty : ir.syntax.Elem) (T : Elem) (vs : Slice Usize)
    (xs : List Value)
    (hside : FoldSide .add T xs) (dims : ∀ x : Value, x.OfElem T → F1.DimensionRoom x)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ) (hT : ElemRep ty T)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) :
    eval.lists.sum_out ctx heap frame ty vs ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 (4 * xs.length + 1) ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (sumOut c Φ T xs) ⦄ :=
  spec_mono (lb_sum_out_history hpre hroom frame Φ ty T vs xs hside dims hΦ hT hvs) (fun _ facts => facts.2)

theorem lb_product_out_history {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hpre : PurePre ctx heap c) (hroom : heap.cells.val.length + 18 ≤ Usize.max)
    (frame : Usize) (Φ : Frame) (vs : Slice Usize) (xs : List Value)
    (T : Elem) (hside : FoldSide .mul T xs)
    (dims : ∀ x : Value, x.OfElem T → F1.DimensionRoom x)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) :
    eval.lists.product_out ctx heap frame vs ⦃ r =>
      ((vs.val.length = 0 ∧ ∃ o, r.1 = some o ∧
        eval.outcomes.raise ctx heap frame .ListNotEmpty = ok (o,r.2)) ∨
        ∃ i s, vs.index_usize 0#usize = ok i ∧ s.val = vs.val.drop 1 ∧
          FoldTrace ctx heap frame .Mul i s none 0#usize r) ∧
      Grew ctx.program.exprs.nodes.val heap r.2 (4 * xs.length + 3) ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (productOut c Φ xs) ⦄ := by
  have hlv := hvs.length_eq
  simp only [List.length_map] at hlv
  simp only [eval.lists.product_out,eval.lists.try_product_out,Std.bind_assoc]
  step with core.slice.Slice.is_empty_spec as ⟨b, hb⟩
  by_cases hemp : b = true
  · simp only [hemp, ↓reduceIte]
    have hv0 : vs.val.length = 0 := by
      have : (vs.length = 0) = True := by simpa [hemp] using hb.symm
      simpa [Slice.length] using this
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst hxs
    have hl2 : heap.cells.val.length + 4 ≤ Usize.max := by omega
    have hsr := s1_raise (c := c) (Φ := Φ) (nodes := ctx.program.exprs.nodes.val) hpre.1
      hpre.2.2.2.2.2 rfl hpre.2.2.1 hpre.2.1.1 hl2 hpre.2.2.2.2.1 hΦ (req := eval.heap.Requirement.ListNotEmpty)
      (rr := Requirement.listNotEmpty) trivial (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens])
    obtain ⟨⟨o,heap'⟩,raised,hext,hwf',hl,hcs,hrep⟩ := spec_imp_exists hsr
    simp only [plan.occurrences.Direct.Insts.Lemma_irEvalListsFoldBuffer.reject,raised,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied,spec_ok]
    refine ⟨.inl ⟨hv0,o,rfl,rfl⟩,⟨hext, hwf', by simp; omega, fun _ => hcs⟩, ?_⟩
    have hp : productOut c Φ [] = some (c.raise Φ Requirement.listNotEmpty) := rfl
    rw [hp]
    exact hrep
  · have hbf : b = false := by simpa using hemp
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨x0, rest, hxs⟩ : ∃ x0 rest, xs = x0 :: rest := by
      cases xs with
      | nil =>
        exfalso
        have : vs.val.length = 0 := by omega
        have h2 : (vs.length = 0) = True := by simpa [Slice.length] using this
        rw [h2] at hb
        exact hemp (by simpa using hb)
      | cons x r => exact ⟨x, r, rfl⟩
    subst hxs
    have hpos : 0 < vs.val.length := by simp at hlv; omega
    step as ⟨i0, hi0⟩
    simp only [core.slice.index.SliceIndexRangeUsizeSlice.index]
    have hcond : (1#usize) ≤ Slice.len vs ∧ Slice.len vs ≤ Slice.length vs := by
      have := Slice.len_val vs
      constructor
      · scalar_tac
      · scalar_tac
    rw [ite_eq_left hcond, bind_ok]
    set s : Slice Usize := Slice.from (vs.val.slice (1#usize).val (Slice.len vs).val)
      (by scalar_tac) with hsdef
    have hsv : s.val = vs.val.drop 1 := by
      simp [hsdef, Slice.from_val, List.slice]
    have hx0 : ValueRep ctx.program.exprs.nodes.val heap i0.val x0 := by
      have h := lb_elem_rep hvs (j := 0) (by simp) hpos
      simp only [List.getElem_cons_zero] at h
      rw [hi0]
      simpa using h
    have hvr : ValuesRep ctx.program.exprs.nodes.val heap s rest := by
      unfold ValuesRep at hvs ⊢
      rw [hsv]
      cases hvl : vs.val with
      | nil => rw [hvl] at hpos; simp at hpos
      | cons y ys =>
        rw [hvl] at hvs
        simp only [List.map_cons] at hvs
        cases hvs with
        | cons _ h2 => simpa using h2
    have hlenv : s.val.length = rest.length := by
      have := hvr.length_eq; simpa using this
    have hroom1 : heap.cells.val.length + 16 < Usize.max := by omega
    have hside' : FoldSide (opIr .Mul) T rest :=
      ⟨hside.1, hside.2.1, fun x hx => hside.2.2 x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨⟨raw,h,⟨⟩⟩,call,o,eq,trace,hg2,hr⟩ := spec_imp_exists
      (lb_fold_loop_history hpre hroom1 frame Φ .Mul s rest T hside' dims hΦ hvr
      i0 x0 hx0 none 0#usize x0 (by simp) (by simp) rfl (hside.2.2 x0 List.mem_cons_self))
    dsimp only at eq trace hg2 hr
    subst raw
    simp only [eval.lists.try_fold_out,directFold] at call ⊢
    rw [call]
    simp only [bind_ok,uncurry,plan.types.copied,spec_ok]
    refine ⟨.inr ⟨i0,s,?_,hsv,trace⟩,?_⟩
    · simp [Slice.index_usize,hi0,List.getElem?_eq_getElem hpos]
    refine ⟨?_, ?_⟩
    · exact hg2.mono (by simp; omega)
    · simpa [productOut, opIr] using hr

theorem lb_product_out_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hpre : PurePre ctx heap c) (hroom : heap.cells.val.length + 18 ≤ Usize.max)
    (frame : Usize) (Φ : Frame) (vs : Slice Usize) (xs : List Value)
    (T : Elem) (hside : FoldSide .mul T xs)
    (dims : ∀ x : Value, x.OfElem T → F1.DimensionRoom x)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) :
    eval.lists.product_out ctx heap frame vs ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 (4 * xs.length + 3) ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (productOut c Φ xs) ⦄ :=
  spec_mono (lb_product_out_history hpre hroom frame Φ vs xs T hside dims hΦ hvs) (fun _ facts => facts.2)

end Lemma.Link.Lists
