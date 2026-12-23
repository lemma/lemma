module
public import Proofs.Query.LookupPlace

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryDecide

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Ir.Execution Merge eval.query.decide

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {M : Type} {c : SortHost M} {prior : List Event} {state : M}
    {keys parts : Slice Usize} {vs : List Value} {g i : Usize}

def EveryGroup (aps : List ARep) (keys : Slice Usize) (vs : List Value) (n : Nat) : Prop :=
  ∀ j a, n ≤ j → aps[j]? = some a →
    placeMatches a (selVals j ((keys.val.map (·.val)).zip vs)) = true

variable {places : Slice eval.query.table.Rep} {aps : List ARep}

theorem lookup_loop_spec {state : M} (hpl : List.Forall₂ (RepRep nodes heap) places.val aps)
    (hp : PartsRepL nodes heap parts.val vs) (len : keys.val.length = parts.val.length)
    (g : Usize) (live : c.Live 0 prior state) :
    lookup_row_loop c.limbs heap places keys parts state g ⦃ r =>
      c.Post 0 prior (fun b => b = true ↔ EveryGroup aps keys vs g.val) r ⦄ := by
  unfold lookup_row_loop
  rw [loop.eq_1]
  dsimp only
  rw [lookup_row_loop.body]
  have length := hpl.length_eq
  by_cases done : g ≥ places.len
  · simp only [done,ite_true,bind_ok,spec_ok,SortHost.Post]
    refine ⟨live,iff_of_true trivial ?_⟩
    intro j a le eq
    have := (List.getElem?_eq_some_iff.mp eq).1
    scalar_tac
  obtain ⟨r,hr⟩ : ∃ r, places.val[g.val]? = some r :=
    ⟨_,List.getElem?_eq_getElem (by scalar_tac)⟩
  obtain ⟨a,ha,rep⟩ := Lemma.Ir.forall₂_getElem? hpl hr
  obtain ⟨⟨out,next⟩,call,post⟩ := spec_imp_exists (place_matches_spec hp len g rep live)
  simp only [done,ite_false,typ_slice_index places g r hr,bind_ok,call,uncurry]
  cases out with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,SortHost.Post] using post
  | Ok val =>
    obtain ⟨active,matched⟩ := post
    have rest : EveryGroup aps keys vs g.val ↔
        val = true ∧ EveryGroup aps keys vs (g.val + 1) := by
      rw [matched,remaining,List.drop_zero,List.drop_zero]
      constructor
      · intro all
        exact ⟨all _ _ le_rfl ha, fun j a' le => all j a' (by omega)⟩
      · rintro ⟨here,later⟩ j a' le entry
        rcases le.eq_or_lt with rfl | lt
        · cases ha.symm.trans entry
          exact here
        · exact later j a' lt entry
    cases val with
    | false =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,SortHost.Post,active,rest]
    | true =>
      obtain ⟨j,inc,eq⟩ := usize_add_ok (x := g) (y := 1#usize) (by scalar_tac)
      have hj : j.val = g.val + 1 := by simpa using eq
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,ite_true,inc,
        rest,true_and,← hj]
      exact lookup_loop_spec hpl hp len j active
termination_by places.val.length - g.val
decreasing_by scalar_tac

theorem lookup_row_checked (hpl : List.Forall₂ (RepRep nodes heap) places.val aps)
    (keys : Slice Usize) (hp : PartsRepL nodes heap parts.val vs)
    (live : c.Live 0 prior state) :
    lookup_row c.limbs heap places keys parts state ⦃ r =>
      c.Post 0 prior (· = lookupRow aps (keys.val.map (·.val)) vs) r ⦄ := by
  unfold lookup_row
  have count := hp.length_eq
  by_cases len : keys.val.length = parts.val.length
  · have eq : keys.len = parts.len := by scalar_tac
    simp [eq]
    refine spec_mono (lookup_loop_spec hpl hp len 0#usize live) ?_
    rintro ⟨r,s⟩ post
    cases r with
    | Err => exact post
    | Ok b =>
      obtain ⟨active,correct⟩ := post
      refine ⟨active,?_⟩
      dsimp only
      rw [Bool.eq_iff_iff,lookupRow_iff,List.length_map,len,count]
      simpa [EveryGroup] using correct
  · have ne : keys.len ≠ parts.len := by scalar_tac
    have fail : lookupRow aps (keys.val.map (·.val)) vs = false := by
      apply Bool.eq_false_iff.mpr
      intro eq
      exact len (by simpa [count] using ((lookupRow_iff ..).mp eq).1)
    simp [ne,fail,SortHost.Post,live]

theorem lookup_row_spec (places : Slice eval.query.table.Rep) {aps : List ARep}
    (hpl : List.Forall₂ (RepRep nodes heap) places.val aps) (keys : Slice Usize)
    (parts : Slice Usize) {vs : List Value} (hp : PartsRepL nodes heap parts.val vs) :
    lookup_row SortHost.direct.limbs heap places keys parts () =
      ok (.Ok (lookupRow aps (keys.val.map (·.val)) vs),()) := by
  obtain ⟨v,run,rfl⟩ := SortHost.result (lookup_row_checked hpl keys hp
    (SortHost.begin_call (c := SortHost.direct) (prior := []) (s := ()) trivial))
  exact run

end Lemma.Link.QueryDecide
