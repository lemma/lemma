module
public import Proofs.Query.ConditionGateCall

/-! The direct edge writer uses the same reverse-index invariant as
checked evaluation. Each successful push consumes one vote. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness PatternWitness.Work plan.occurrences.Direct.Insts

variable [DecidableEq Place] {places : List Place} {users : Rows} {v : Votes}
  {child parent : Usize} {x y : Place}

theorem direct_edge (reg : Registered places v users) (unique : places.Nodup)
    (key : places[child.val]? = some x) (owner : places[parent.val]? = some y)
    (small : (users x).length < Usize.max) :
    ∃ dst, Votes.edge (Lemma_irPlanTypingSlot _) v child parent () = ok (.Ok (),dst,()) ∧
      Registered places dst (link y users x) ∧ dst.left = v.left := by
  obtain ⟨a,get,rep⟩ := reg _ _ key
  rw [deref_val] at get
  have len := rep.length_eq
  rw [List.length_reverse] at len
  obtain ⟨dst,push,added⟩ := gv_push_ok a parent (by omega)
  refine ⟨_,?_,reg.store unique key owner get added,rfl⟩
  simp only [Votes.edge,vec_index_mut_ok get,bind_ok,uncurry,Lemma_irPlanTypingSlot.store,push]

theorem direct_choice (reg : Registered places v users) (unique : places.Nodup)
    (test : places[child.val]? = some x) (owner : places[parent.val]? = some y)
    {yes no : Usize} {a b : Place} (yesKey : places[yes.val]? = some a)
    (noKey : places[no.val]? = some b) (decision : Option Bool)
    (size : v.left.val.length = places.length)
    (small : ∀ q, (users q).length + 4 ≤ Usize.max) :
    ∃ dst, Votes.choice (Lemma_irPlanTypingSlot _) v parent child yes no decision () =
        ok (.Ok (),dst,()) ∧
      Registered places dst ((edges (Gate.choice decision.isSome (decision.getD false) x a b).inputs).foldl
        (link y) users) ∧
      dst.left = if decision.isSome then v.left else v.left.set parent 2#usize := by
  obtain ⟨d1,call1,reg1,eq1⟩ := direct_edge reg unique test owner (by have := small x; omega)
  have f1 := link_bound (y := y) (x := x) (bound := 3) small
  simp only [Votes.choice,call1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases decision with
  | some value =>
    cases value
    · obtain ⟨d,call,r,eq⟩ := direct_edge reg1 unique noKey owner (by have := f1 b; omega)
      exact ⟨d,call,r,eq.trans eq1⟩
    · obtain ⟨d,call,r,eq⟩ := direct_edge reg1 unique yesKey owner (by have := f1 a; omega)
      exact ⟨d,call,r,eq.trans eq1⟩
  | none =>
    obtain ⟨d2,call2,reg2,eq2⟩ := direct_edge reg1 unique test owner (by have := f1 x; omega)
    have f2 := link_bound (y := y) (x := x) (bound := 2) f1
    obtain ⟨d3,call3,reg3,eq3⟩ := direct_edge reg2 unique yesKey owner (by have := f2 a; omega)
    have f3 := link_bound (y := y) (x := a) (bound := 1) f2
    obtain ⟨d4,call4,reg4,eq4⟩ := direct_edge reg3 unique noKey owner (by have := f3 b; omega)
    have cap : parent.val < d4.left.val.length := by
      rw [eq4,eq3,eq2,eq1,size]
      exact (List.getElem?_eq_some_iff.mp owner).1
    refine ⟨{d4 with left := d4.left.set parent 2#usize},?_,reg4,?_⟩
    · simp only [call2,call3,call4,uncurry,bind_ok,
        vec_index_mut_ok (List.getElem?_eq_getElem cap)]
    · simp [eq4,eq3,eq2,eq1]

theorem direct_strict {users : Rows} {v : Votes} {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
    {c : Ctx} {es : List Entry} {root : outcome.Place} {π : Place}
    {frame : Usize} {parts : Slice Usize} {i : Usize} {xs : List Place}
    (input : QueryInputs ctx h c memo es root π)
    (reg : Registered (es.map Entry.place) v users)
    (owner : (es.map Entry.place)[parent.val]? = some y)
    (mapped : List.Forall₂ (fun id q =>
      PlaceRep ctx.program.exprs.nodes.val h ⟨frame,id⟩ q ∧ HasEntry es q)
      (parts.val.drop i.val) xs)
    (small : ∀ q, (users q).length + xs.length ≤ Usize.max) :
    ∃ dst, Votes.strict_loop (Lemma_irPlanTypingSlot _) v memo parent frame parts () i =
      ok (.Ok (),dst,()) ∧
      Registered (es.map Entry.place) dst (xs.foldl (link y) users) ∧ dst.left = v.left := by
  unfold Votes.strict_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i.val < parts.val.length
  case neg =>
    have stop : ¬ i < Slice.len parts := by simpa using lt
    rw [List.drop_eq_nil_of_le (by omega)] at mapped
    cases mapped
    exact ⟨v,by simp [Votes.strict_loop.body,stop],reg,rfl⟩
  have more : i < Slice.len parts := by simpa using lt
  rw [List.drop_eq_getElem_cons lt] at mapped
  cases mapped with
  | @cons _ x _ rest head tail =>
    obtain ⟨id,lookup,atId⟩ := locate_entry input head.1 head.2
    obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have succ : j.val = i.val + 1 := by scalar_tac
    rw [← succ] at tail
    simp only [List.length_cons,← Nat.add_assoc] at small
    obtain ⟨d,call,next,eq⟩ := direct_edge reg input.total.1.1 atId owner (by have := small x; omega)
    obtain ⟨dst,done,out,left⟩ := direct_strict input next owner tail (link_bound small)
    refine ⟨dst,?_,out,left.trans eq⟩
    simp only [Votes.strict_loop.body,more,↓reduceIte,slice_index_ok (List.getElem?_eq_getElem lt),
      lookup,bind_ok,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,add]
    exact done
termination_by parts.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution.Conditions
