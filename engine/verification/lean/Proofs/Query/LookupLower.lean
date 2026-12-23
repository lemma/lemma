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

def LowerAt (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    Option Usize → Option Sc → Prop
  | none, none => True
  | some id, some x => ScalarAt nodes heap id x
  | _, _ => False

theorem raise_lower_spec {part : Usize} {v : Value} (hv : ValueRep nodes heap part.val v)
    {acc : Option Usize} {a : Option Sc} (before : LowerAt nodes heap acc a)
    (live : c.Live 0 prior state) :
    raise_lower c.limbs heap acc part state ⦃ r =>
      c.Post 0 prior (fun id => LowerAt nodes heap id (candStep a v)) r ⦄ := by
  unfold raise_lower
  cases hv with
  | bool hc | num hc | amt hc | text hc | list hc | inst hc | keyed hc =>
    rw [kd_index_cell _ _ hc,bind_ok]
    rw [spec_ok]
    exact ⟨live,before⟩
  | @range _ lo hi x y hc hx hy =>
    obtain ⟨kind,hk,kindEq⟩ := spec_imp_exists (kd_sc_kind_spec heap lo x nodes hx)
    simp only [kd_index_cell _ _ hc,bind_ok,hk,candStep]
    cases scalar : scOf x with
    | none =>
      cases kind <;> simp [scalar] at kindEq
      cases a <;> simp [core.option.Option.is_none,SortHost.Post,live,before]
    | some l =>
      cases kind <;> simp [scalar] at kindEq
      simp only [core.option.Option.is_none]
      have low : ScalarAt nodes heap lo l := ⟨x,hx,scalar⟩
      cases acc with
      | none =>
        cases a <;> simp [LowerAt] at before
        simp [SortHost.Post,live,LowerAt,low]
      | some id =>
        cases a with
        | none => exact False.elim before
        | some z =>
          have old : ScalarAt nodes heap id z := before
          obtain ⟨w,rep,point⟩ := old
          obtain ⟨o,_,cmp,order⟩ := s1_op_cmp_checked heap id lo w x nodes rep hx
          have rel := compared_as order
          simp [opCmp,point,scalar] at rel
          obtain ⟨⟨r,t⟩,run,post⟩ := spec_imp_exists (SortHost.comparison live cmp)
          cases r with
          | Err reason =>
            simpa [run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from,SortHost.Post] using post
          | Ok val =>
            obtain ⟨active,rfl⟩ := post
            rcases val with _ | (_ | _ | _) <;>
              simp [run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,rel,
                kdToOrd,SortHost.Post,active,LowerAt,low,show ScalarAt nodes heap id z from before]

theorem lower_loop_spec {state : M} (hp : PartsRepL nodes heap parts.val vs)
    (len : keys.val.length = parts.val.length) (g i : Usize)
    {acc : Option Usize} {a : Option Sc} (before : LowerAt nodes heap acc a)
    (live : c.Live 0 prior state) :
    lower_candidate_loop c.limbs heap keys parts g state acc i ⦃ r =>
      c.Post 0 prior (fun id =>
        LowerAt nodes heap id ((remaining keys vs g i.val).foldl candStep a)) r ⦄ := by
  unfold lower_candidate_loop
  rw [loop.eq_1]
  dsimp only
  rw [lower_candidate_loop.body]
  by_cases done : i ≥ keys.len
  · rw [remaining_empty (by scalar_tac)]
    simp [done,SortHost.Post,live,before]
  obtain ⟨k,part,v,index,read,rep,step⟩ :=
    remaining_step (i := i) hp len g (by scalar_tac)
  obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have hj : j.val = i.val + 1 := by simpa using eq
  simp only [done,ite_false,index,bind_ok,step,← hj]
  by_cases same : k = g
  · obtain ⟨⟨out,next⟩,call,post⟩ := spec_imp_exists (raise_lower_spec rep before live)
    simp only [same,ite_true,read,bind_ok,call,uncurry]
    cases out with
    | Err reason =>
      simpa [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,SortHost.Post] using post
    | Ok value =>
      obtain ⟨active,selected⟩ := post
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,inc,List.foldl_cons]
      exact lower_loop_spec hp len g j selected active
  · simp only [same,ite_false,inc,bind_ok]
    exact lower_loop_spec hp len g j before live
termination_by keys.val.length - i.val
decreasing_by all_goals scalar_tac

end Lemma.Link.QueryDecide
