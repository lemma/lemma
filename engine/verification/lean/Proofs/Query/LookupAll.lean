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

theorem all_match_loop_spec {state : M} (hp : PartsRepL nodes heap parts.val vs)
    (len : keys.val.length = parts.val.length) (g i : Usize)
    {id : Usize} {x : Sc} (scalar : ScalarAt nodes heap id x) (live : c.Live 0 prior state) :
    all_match_loop c.limbs heap keys parts g id state i ⦃ r =>
      c.Post 0 prior (· = (remaining keys vs g i.val).all (partMatchesB · x)) r ⦄ := by
  unfold all_match_loop
  rw [loop.eq_1]
  dsimp only
  rw [all_match_loop.body]
  by_cases done : i ≥ keys.len
  · rw [remaining_empty (by scalar_tac)]
    simp [done,SortHost.Post,live]
  obtain ⟨k,part,v,index,read,rep,step⟩ :=
    remaining_step (i := i) hp len g (by scalar_tac)
  obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have hj : j.val = i.val + 1 := by simpa using eq
  simp only [done,ite_false,index,bind_ok,step,← hj]
  by_cases same : k = g
  · obtain ⟨⟨out,next⟩,call,post⟩ := spec_imp_exists (matches_value_spec rep scalar live)
    simp only [same,ite_true,read,bind_ok,call,uncurry]
    cases out with
    | Err reason =>
      simpa [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,SortHost.Post] using post
    | Ok value =>
      obtain ⟨active,matchIff⟩ := post
      have meaning : value = partMatchesB v x := by
        rw [Bool.eq_iff_iff,matchIff,Decide.partMatchesB_iff]
      cases value
      · simp [core.result.Result.Insts.CoreOpsTry.branch,← meaning,SortHost.Post,active]
      · simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,ite_true,inc,
          List.all_cons,← meaning,Bool.true_and]
        exact all_match_loop_spec hp len g j scalar active
  · simp only [same,ite_false,inc,bind_ok]
    exact all_match_loop_spec hp len g j scalar live
termination_by keys.val.length - i.val
decreasing_by all_goals scalar_tac

end Lemma.Link.QueryDecide
