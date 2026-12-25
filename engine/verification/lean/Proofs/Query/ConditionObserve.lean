module
public import Proofs.Query.ConditionLog

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks QueryRequired PatternWitness ScalarSchedule

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π : Place} {d : Region c}
  {M : Type} {host : storage.Storage M} {state : M}
  {parent : Usize} {ids : Indices} {answers : Answers}
  {row : outcome.Entry} {node : ir.program.Node} {e : Entry}

def observe (memo : outcome.Memo) (ids : Indices) (frame : Usize) (node : ir.program.Node) :
    Result (Option Usize) := do
  match node with
  | .Choose _ bs _ =>
    if bs.len = 1#usize then
      let arm ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Branch)
        bs 0#usize
      let j ← entry memo ⟨frame,arm.condition⟩
      let g ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) ids j
      ok (some g)
    else ok none
  | _ => ok none

theorem no_observation (memo : outcome.Memo) (ids : Indices) (frame : Usize) (r : Regular node) :
    observe memo ids frame node = ok none := by
  cases node <;> try rfl
  case Choose => simp only [observe,show _ ≠ 1#usize from r,↓reduceIte]

theorem observe_choice (input : QueryInputs ctx h c memo es root π)
    {Φ : Frame} {test yes no : Expr} {ty : Ty} {result : Outcome} {reads : List Place}
    (get : es[parent.val]? = some ⟨⟨Φ,.choose no [(test,yes)] ty⟩,result,reads⟩)
    (place : PlaceRep ctx.program.exprs.nodes.val h row.place ⟨Φ,.choose no [(test,yes)] ty⟩)
    (active : d.active ⟨Φ,.choose no [(test,yes)] ty⟩)
    (len : ids.val.length = es.length) (roots : Rooted c.prog es ids.val) :
    ∃ node pick, ctx.program.exprs.nodes.val[row.place.expr.val]? = some node ∧
      observe memo ids row.place.frame node = ok pick ∧ NextGuard d es parent.val pick := by
  have inside : HasEntry es ⟨Φ,.choose no [(test,yes)] ty⟩ := ⟨_,List.mem_of_getElem? get,rfl⟩
  have owner : (es.map Entry.place)[parent.val]? = some ⟨Φ,.choose no [(test,yes)] ty⟩ := by simp [get]
  obtain ⟨scope,expr⟩ := place
  dsimp only at expr scope
  cases expr with
  | @choose _ d bs _ _ _ _ form hd branches _ =>
    have single : bs.len = 1#usize := by
      apply UScalar.eq_of_val_eq
      exact s1_branches_length branches
    generalize hb : bs.val = l at branches
    cases branches with
    | @cons arm _ _ _ _ ht hy tail =>
      cases tail
      have first : bs.val[(0#usize).val]? = some arm := by rw [hb]; rfl
      obtain ⟨it,rt,kt⟩ := locate_entry input (p := ⟨row.place.frame,arm.condition⟩)
        (ρ := ⟨Φ,test⟩) ⟨scope,ht⟩ (part_entry input.total inside
          (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))
      rw [List.getElem?_map] at kt
      obtain ⟨a,ga,ea⟩ := Option.map_eq_some_iff.mp kt
      obtain ⟨k,id,anchor⟩ := roots it.val (by rw [len]; exact (List.getElem?_eq_some_iff.mp ga).1) a ga
      rw [ea] at anchor
      refine ⟨_,some k,form,?_,?_⟩
      · simp only [observe,single,↓reduceIte,vec_index_ok first,bind_ok,rt,vec_index_ok id]
      intro j
      constructor
      · rintro ⟨x,g,atX,_,atGuard,terminal,Ψ,u,v,w,t,choice,via⟩
        rw [owner] at atX
        cases atX
        cases choice
        have eq := terminal_eq anchor via terminal
        have same := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp eq).1
          input.total.1.1).mp (eq.trans atGuard.symm)
        exact congrArg some same
      · intro same
        have eq : k.val = j := Option.some.inj same
        subst j
        obtain ⟨g,loc,onTest,last⟩ := anchor
        exact ⟨_,_,owner,active,loc,last,_,_,_,_,_,rfl,onTest⟩

theorem observe_entry (input : QueryInputs ctx h c memo es root π)
    (get : es[parent.val]? = some e)
    (place : PlaceRep ctx.program.exprs.nodes.val h row.place e.place)
    (active : d.active e.place)
    (len : ids.val.length = es.length) (roots : Rooted c.prog es ids.val) :
    ∃ node pick, ctx.program.exprs.nodes.val[row.place.expr.val]? = some node ∧
      observe memo ids row.place.frame node = ok pick ∧ NextGuard d es parent.val pick := by
  rcases e with ⟨⟨Φ,x⟩,result,reads⟩
  dsimp only at place active
  have loc : (es.map Entry.place)[parent.val]? = some ⟨Φ,x⟩ := by simp [get]
  by_cases other : Other x
  · obtain ⟨n,atN,r⟩ := regular_node other place.2
    refine ⟨_,none,atN,no_observation _ _ _ r,?_⟩
    intro k
    simp only [Option.map_none,reduceCtorEq,iff_false]
    rintro ⟨_,_,atX,_,_,_,_,_,_,_,_,same,_⟩
    rw [loc] at atX
    cases atX
    cases same
    exact other
  unfold Other at other
  split at other
  · have expr := place.2
    cases expr with
    | «name» form =>
      refine ⟨_,none,form,rfl,?_⟩
      intro k
      simp only [Option.map_none,reduceCtorEq,iff_false]
      rintro ⟨_,_,atX,_,_,_,_,_,_,_,_,same,_⟩
      rw [loc] at atX
      cases atX
      cases same
  · exact observe_choice input get place active len roots
  · contradiction

end Lemma.Ir.Execution.Conditions
