module
public import Proofs.Query.ConditionMemo

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness.Work PlanRoom

variable [DecidableEq Place] {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π y : Place}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word parent frame : Usize} {bound : Nat}
  {users : Rows} {v : Votes} {i : Usize} {parts : Slice Usize} {xs : List Place}

theorem strict_edges {users : Rows} {v : Votes} {i : Usize} {xs : List Place}
    {state : M} {prior : List Event} (input : QueryInputs ctx h c memo es root π)
    (reg : Registered (es.map Entry.place) v users)
    (owner : (es.map Entry.place)[parent.val]? = some y)
    (mapped : List.Forall₂ (fun id q =>
      PlaceRep ctx.program.exprs.nodes.val h ⟨frame,id⟩ q ∧ HasEntry es q)
      (parts.val.drop i.val) xs)
    (slots : SlotsAt Usize host m live word) (width : m.bits = Usize.numBits)
    (small : ∀ q, (users q).length + xs.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (bytes : bound * word.val < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    Votes.strict_loop (plan.typing.Slot.Blanket _ host) v memo parent frame parts state i ⦃ r =>
      Written m live prior (fun dst => Registered (es.map Entry.place) dst
        (xs.foldl (link y) users) ∧ dst.left = v.left) r ⦄ := by
  unfold Votes.strict_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i.val < parts.val.length
  case neg =>
    have stop : ¬ i < Slice.len parts := by simpa using lt
    rw [List.drop_eq_nil_of_le (by omega)] at mapped
    cases mapped
    simp only [Votes.strict_loop.body,stop,↓reduceIte,bind_ok,spec_ok,List.foldl_nil]
    exact ⟨WorldEnded.granted (writes := []) (by simp [Addressable]) (by simpa using active)
      (by simpa using paid) rfl,fun _ => ⟨reg,rfl⟩⟩
  have more : i < Slice.len parts := by simpa using lt
  rw [List.drop_eq_getElem_cons lt] at mapped
  cases mapped with
  | @cons _ x _ rest head tail =>
    obtain ⟨id,lookup,atId⟩ := locate_entry input head.1 head.2
    have cap : i.val < Usize.max := by scalar_tac
    obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have succ : j.val = i.val + 1 := by scalar_tac
    rw [← succ] at tail
    simp only [Votes.strict_loop.body,more,↓reduceIte,slice_index_ok (List.getElem?_eq_getElem lt),
      lookup,bind_ok,List.foldl_cons]
    simp only [List.length_cons,← Nat.add_assoc] at small
    obtain ⟨xs,fit,s,d,⟨call,next,eq,here,pass⟩ | ⟨reason,call,stop⟩⟩ :=
      edge_step reg input.total.1.1 atId owner slots width
        (by have := small x; omega) room bytes active paid
    case inr =>
      simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact ⟨WorldEnded.stopped paid fit stop rfl,by nofun⟩
    simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,add]
    refine Written.prepend fit paid ?_
    rw [← eq]
    exact strict_edges input next owner tail slots width (link_bound small) room bytes here pass
termination_by parts.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution.Conditions
