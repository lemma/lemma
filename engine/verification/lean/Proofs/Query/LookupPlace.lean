module
public import Proofs.Query.LookupPoint
public import Proofs.Query.LookupLower
public import Proofs.Query.LookupAll

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryDecide

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Ir.Execution Merge eval.query.decide

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {M : Type} {c : SortHost M} {prior : List Event} {state : M}
    {keys parts : Slice Usize} {vs : List Value} {g i : Usize}

theorem test_scalar_spec (hp : PartsRepL nodes heap parts.val vs)
    (len : keys.val.length = parts.val.length) (g : Usize)
    {id : Usize} {v : Value} (hv : ValueRep nodes heap id.val v)
    (live : c.Live 0 prior state) :
    (do
      let o ← eval.orders.sc_kind heap id
      if core.option.Option.is_some o then
        all_match c.limbs heap keys parts g id state
      else ok (core.result.Result.Ok false,state)) ⦃ r =>
        c.Post 0 prior (fun b => b = match scOf v with
          | some x => (remaining keys vs g 0).all (partMatchesB · x)
          | none => false) r ⦄ := by
  obtain ⟨kind,hk,kindEq⟩ := spec_imp_exists (kd_sc_kind_spec heap id v nodes hv)
  cases scalar : scOf v with
  | none =>
    cases kind <;> simp [scalar] at kindEq
    simp [hk,core.option.Option.is_some,SortHost.Post,live]
  | some x =>
    cases kind <;> simp [scalar] at kindEq
    simp only [hk,bind_ok,core.option.Option.is_some]
    exact all_match_loop_spec hp len g 0#usize (id := id) (x := x) ⟨v,hv,scalar⟩ live

theorem place_matches_spec (hp : PartsRepL nodes heap parts.val vs)
    (len : keys.val.length = parts.val.length) (g : Usize)
    {r : eval.query.table.Rep} {a : ARep} (h : RepRep nodes heap r a)
    (live : c.Live 0 prior state) :
    place_matches c.limbs heap r keys parts g state ⦃ res =>
      c.Post 0 prior (· = placeMatches a (remaining keys vs g 0)) res ⦄ := by
  cases r <;> cases a <;> simp only [RepRep] at h
  · obtain ⟨⟨seen,point⟩,read,flag,found⟩ := spec_imp_exists
      (first_point_loop_spec hp len g 0#usize false)
    generalize hsel : remaining keys vs g 0 = rows
    change seen = (false || !(remaining keys vs g 0).isEmpty) at flag
    change PointAt nodes heap point ((remaining keys vs g 0).find? isPoint) at found
    simp only [place_matches,first_point,read,bind_ok,uncurry,placeMatches,freeCandidate_eq]
    rw [hsel] at flag found
    cases empty : rows.isEmpty with
    | true =>
      simp [empty] at flag
      simp [flag,SortHost.Post,live]
    | false =>
      simp [empty] at flag
      simp only [flag,ite_true,Bool.false_or]
      cases point with
      | some id =>
        cases val : rows.find? isPoint with
        | none => simp [val,PointAt] at found
        | some v =>
          simp only [val,PointAt] at found
          have test := test_scalar_spec hp len g found live
          rw [hsel] at test
          exact test
      | none =>
        have noPoint : rows.find? isPoint = none := by
          cases val : rows.find? isPoint <;> simp_all only [PointAt]
        obtain ⟨⟨out,next⟩,call,post⟩ := spec_imp_exists
          (lower_loop_spec hp len g 0#usize (a := none) (acc := none) trivial live)
        simp only [lower_candidate,call,uncurry,bind_ok,noPoint]
        cases out with
        | Err reason =>
          simpa [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,SortHost.Post] using post
        | Ok lower =>
          obtain ⟨active,rep⟩ := post
          change LowerAt nodes heap lower ((remaining keys vs g 0).foldl candStep none) at rep
          rw [hsel] at rep
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
          cases lower <;> cases val : rows.foldl candStep none <;>
            simp only [val,LowerAt] at rep
          · simp [SortHost.Post,active]
          · obtain ⟨v,hv,scalar⟩ := rep
            have test := test_scalar_spec hp len g hv active
            rw [scalar,hsel] at test
            exact test
  · exact test_scalar_spec hp len g h live
  · simp [place_matches,placeMatches,SortHost.Post,live]

end Lemma.Link.QueryDecide
