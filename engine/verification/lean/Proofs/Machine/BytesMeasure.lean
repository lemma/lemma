module
public import Proofs.Machine.BytesGraphWide
public import Proofs.Machine.BytesRawGather
public import Proofs.F1.Dims

/-! A measure lookup recomputes the sparse dimension. The planner narrows
that result before the evaluator widens it again for the next merge. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.Meas
open Lemma.Proofs Lemma.Ir

namespace Lemma.Machine.GlobalBytes

abbrev Narrow := alloc.vec.Vec (Usize × I64)
abbrev Expanded := alloc.vec.Vec (Usize × I128)

abbrev trimBody (w : Sparse) (z : Narrow × Bool × Usize) :=
  plan.measures.narrow_dim_loop.body w.deref z.1 z.2.1 z.2.2

def TrimPath (w : Sparse) (v : Narrow) :=
  History (trimBody w) (fun z _ => z.1.val.length ≤ z.2.2.val ∧ z.2.2.val ≤ w.val.length ∧
    GraphRoom z.1.val.length 16) (alloc.vec.Vec.new _,true,0#usize) (v,true) ∧
  GraphRoom v.val.length 16

theorem trimPath {w : Sparse} {v} (le : w.val.length ≤ nameLimit)
    (call : plan.measures.narrow_dim w.deref = ok (some v)) : TrimPath w v := by
  unfold plan.measures.narrow_dim at call
  obtain ⟨⟨d,b⟩,run,call⟩ := (bind_eq_ok ..).mp call
  cases b <;> simp only [Std.uncurry_apply_pair,Bool.false_eq_true,↓reduceIte,
    Result.ok.injEq,Option.some.injEq,reduceCtorEq] at call
  subst d
  refine historyOfCall (body := trimBody w) (t := (v,true)) (s := (alloc.vec.Vec.new _,true,0#usize)) (fun z : Narrow × Bool × Usize =>
    z.1.val.length ≤ z.2.2.val ∧ z.2.2.val ≤ w.val.length)
    (fun y => GraphRoom y.1.val.length 16) run (by simp) ?_
  rintro ⟨u,b,i⟩ ⟨len,hi⟩ r body
  dsimp only at len hi
  have room := nameRoom ((len.trans hi).trans le) (show 16 ≤ 40 by decide)
  refine ⟨⟨len,hi,room⟩,?_⟩
  dsimp only [trimBody,plan.measures.narrow_dim_loop.body] at body
  split at body
  · split at body
    · have lt : i.val < w.val.length := by simpa using (show i.val < w.deref.val.length by scalar_tac)
      obtain ⟨⟨m,x⟩,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨o,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨v,k⟩,put,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have step : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
      change v.val.length ≤ j.val ∧ j.val ≤ w.val.length
      cases o with
      | none => cases Result.ok_injective put; omega
      | some =>
        obtain ⟨t,push,eq⟩ := (bind_eq_ok ..).mp put
        cases Result.ok_injective eq
        rw [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
        omega
    · cases Result.ok_injective body; exact room
  · cases Result.ok_injective body; exact room

abbrev expandBody (d : Narrow) (z : RawCursor (Usize × I128)) :=
  eval.context.Ctx.dimension_of_measure_loop.body d z.1 z.2

def MeasurePath (ctx : eval.context.Ctx) (m : Usize) (d : Expanded) :=
  ∃ P w v, ProgramRep ctx.program P ∧ WideWork ctx.program P m w ∧
    plan.measures.narrow_dim w.deref = ok (some v) ∧ TrimPath w v ∧
    v.val.length = w.val.length ∧
    eval.context.Ctx.dimension_of_measure_loop v (alloc.vec.Vec.new _) 0#usize = ok d ∧
    CountedPushPath (expandBody v) v.val.length 32 (alloc.vec.Vec.new _) d

def DimensionEnv (ctx : eval.context.Ctx) : Prop :=
  ∃ c : Ctx, ProgramRep ctx.program c.prog ∧ c.prog.Encodable ∧
    DimRoom c.prog.measures.length ∧ ∀ i, c.prog.MeasureOk i

theorem measurePath {ctx : eval.context.Ctx} {c : Ctx} {m d}
    (rep : ProgramRep ctx.program c.prog) (good : c.prog.Encodable)
    (space : DimRoom c.prog.measures.length)
    (call : ctx.dimension_of_measure m = ok d) : MeasurePath ctx m d := by
  have hn := good.2.1.2.1
  have hc := good.2.1.2.2.1
  obtain ⟨w,wide,hw,-⟩ := spec_imp_exists (dim_wide_proof rep space hn hc m)
  have work := wideWork rep good space wide hw
  have le := work.2.1.1.trans hn.le
  unfold eval.context.Ctx.dimension_of_measure plan.measures.dim at call
  rw [wide,bind_ok] at call
  obtain ⟨opt,trim,call⟩ := (bind_eq_ok ..).mp call
  cases opt with
  | none => simp at call
  | some v =>
    have rel := narrow_dim_spec w.deref
      (fun p h => (hw.2 p (by simpa using h)).2.1)
      (fun p h => small_wide space hw p (by simpa using h))
    rw [trim,WP.spec_ok] at rel
    have size : v.val.length = w.val.length := by simpa using rel.length_eq.symm
    refine ⟨c.prog,w,v,rep,work,trim,trimPath le trim,size,call,
      pushPathWide (by simpa [size,nameLimit] using le) (by decide) call ?_⟩
    intro u i r body
    dsimp only [expandBody,eval.context.Ctx.dimension_of_measure_loop.body] at body
    split at body
    · obtain ⟨⟨x,y⟩,-,body⟩ := (bind_eq_ok ..).mp body
      simp only [Std.uncurry_apply_pair,lift,bind_ok] at body
      obtain ⟨v,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
    · cases Result.ok_injective body
      exact ⟨by scalar_tac,rfl⟩

end Lemma.Machine.GlobalBytes
