module
public import Proofs.Query.RustDecide
public import Proofs.Steps.KeyedProbe

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryDecide

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Ir.Execution Merge eval.query.decide

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {M : Type} {c : SortHost M} {prior : List Event} {state : M}
    {keys parts : Slice Usize} {vs : List Value} {g i : Usize}

def PointAt (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    Option Usize → Option Value → Prop
  | none, none => True
  | some id, some v => ValueRep nodes heap id.val v
  | _, _ => False

theorem first_point_loop_spec (hp : PartsRepL nodes heap parts.val vs)
    (len : keys.val.length = parts.val.length) (g i : Usize) (seen : Bool) :
    first_point_loop heap keys parts g seen none i ⦃ r =>
      let suffix := remaining keys vs g i.val
      r.1 = (seen || !suffix.isEmpty) ∧ PointAt nodes heap r.2 (suffix.find? isPoint) ⦄ := by
  unfold first_point_loop
  rw [loop.eq_1]
  dsimp only
  rw [first_point_loop.body]
  by_cases lt : i < keys.len
  · obtain ⟨k,id,v,index,read,rep,step⟩ :=
      remaining_step (i := i) hp len g (by scalar_tac)
    obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hj : j.val = i.val + 1 := by simpa using eq
    simp only [lt,ite_true,core.option.Option.is_none,Option.isNone,index,bind_ok,step,← hj]
    by_cases same : k = g
    · obtain ⟨b,range,rfl⟩ := spec_imp_exists (is_range_spec id rep)
      cases pt : isPoint v
      · simp only [same,ite_true,read,range,pt,Bool.not_false,bind_ok,uncurry,inc]
        exact spec_mono (first_point_loop_spec hp len g j true) (by
          rintro ⟨a,p⟩ ⟨h1,h2⟩; simpa [pt] using And.intro h1 h2)
      · simp only [same,ite_true,read,range,pt,Bool.not_true,Bool.false_eq_true,ite_false,
          bind_ok,uncurry,inc]
        rw [loop.eq_1]
        by_cases more : j < keys.len <;>
          simp [first_point_loop.body,more,core.option.Option.is_none,pt,PointAt,rep]
    · simp only [same,ite_false,bind_ok,uncurry,inc]
      exact first_point_loop_spec hp len g j seen
  · have done := remaining_empty (vs := vs) (g := g) (i := i) (keys := keys) (by scalar_tac)
    simp [lt,done,PointAt]
termination_by keys.val.length - i.val
decreasing_by all_goals scalar_tac

end Lemma.Link.QueryDecide
