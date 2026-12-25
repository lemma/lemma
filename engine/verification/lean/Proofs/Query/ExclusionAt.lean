module
public import Proofs.Query.ExclusionChoice

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks QueryRequired PatternWitness PatternWitness.Work PlanRoom

variable {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π g : Place}
  {M : Type} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {parent : Usize} {bound : Nat}
  {users : Rows} {v : Votes} {row : outcome.Entry}
  {put : plan.typing.Slot M Usize} {frame : cells.FrameBuffer M}
  {cut : Cut} {facts : Facts} {has : Place → Bool} {Φ : Frame}
  [DecidableEq Place]

private def Skipped : Expr → Prop
  | .prim _ _ | .name _ | .choose _ [_] _ => False
  | _ => True

omit [DecidableEq Place] in
private theorem skipped_call {x : Expr} (skip : Skipped x)
    (raw : memo.entries.val[parent.val]? = some row)
    (expr : ExprRep ctx.program.exprs.nodes.val row.place.expr.val x) :
    Votes.exclude_at put frame v ctx h memo parent cut state = ok (.Ok (),v,h,state) := by
  have other : Other x := by unfold Other; split <;> first | contradiction | trivial
  obtain ⟨node,form,regular⟩ := regular_node other expr
  have ordinary : ∀ op args, node ≠ .Prim op args := by
    rintro op args rfl
    cases expr <;> try contradiction
    all_goals
      have impossible := Option.some.inj (form.symm.trans (by assumption))
      contradiction
  simp only [Votes.exclude_at,vec_index_ok raw,vec_index_ok form,bind_ok]
  cases node <;> try rfl
  case Name => cases regular
  case Prim => exact (ordinary _ _ rfl).elim
  case Choose => simp only [Regular] at regular; simp only [regular,↓reduceIte]

theorem VoteWrites.exclude_at {e : Entry} (ops : VoteWrites put frame m live bound)
    (input : QueryInputs ctx h c memo es root π)
    (get : es[parent.val]? = some e)
    (off : (!has e.place || facts.blocked g cut.value e.place) = false)
    (free : FlagsFor (es.map Entry.place) cut.free.val (fun q => !has q))
    (flags : FlagsFor (es.map Entry.place) cut.same.val (facts.aligned g))
    (reg : Registered (es.map Entry.place) v users)
    (size : v.left.val.length = (es.map Entry.place).length)
    (small : ∀ q, (users q).length + allowance e.place ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    Votes.exclude_at put frame v ctx h memo parent cut state ⦃ r =>
      Applied m live prior (ExcludedAt (es.map Entry.place) v users parent e.place
        (facts.requires c.prog g cut.value has e.place)) h r ⦄ := by
  obtain ⟨row,raw,rep⟩ := (Lemma.Machine.memoRep_get input.memo).2 _ _ get
  have place := rep.1
  have owner : (es.map Entry.place)[parent.val]? = some e.place := by simp [get]
  have few : ∀ q, (users q).length + 4 ≤ bound :=
    fun q => (Nat.add_le_add_left (le_max_left _ _) _).trans (small q)
  simp only [Facts.requires,off,Bool.false_eq_true,↓reduceIte]
  rcases e with ⟨⟨Φ,x⟩,result,reads⟩
  dsimp only at place owner small ⊢
  by_cases skip : Skipped x
  · rw [skipped_call skip raw place.2,spec_ok]
    split <;> first | contradiction | exact dormant_exclusion reg active paid
  unfold Skipped at skip
  split at skip
  · rename_i op args
    obtain ⟨scope,expr⟩ := place
    cases expr with
    | @prim _ op ids _ form parts =>
      have mapped := mapped_parts input get (row := row) ⟨scope,.prim form parts⟩ form (ids := ids) rfl
      have cap : parent.val < v.left.val.length := by
        rw [size]
        exact (List.getElem?_eq_some_iff.mp owner).1
      have mapped' : List.Forall₂ (fun id q =>
          PlaceRep ctx.program.exprs.nodes.val h ⟨row.place.frame,id⟩ q ∧ HasEntry es q)
          ids.deref.val (args.map fun a => ⟨Φ,a⟩) := by rw [deref_val]; exact mapped
      obtain ⟨⟨r,dst,t⟩,call,post,done⟩ := spec_imp_exists
        (ops.strict (v := {v with left := v.left.set parent ids.len}) input reg owner mapped'
          (fun q => by rw [List.length_map]; exact (Nat.add_le_add_left (le_max_right _ _) _).trans (small q))
          active paid)
      simp only [Votes.exclude_at,vec_index_ok raw,vec_index_ok form,bind_ok,
        vec_index_mut_ok (List.getElem?_eq_getElem cap),uncurry,call,spec_ok]
      refine ⟨rfl,post,fun eq => ⟨(done eq).1,.inr ⟨ids.len,(done eq).2,?_⟩⟩⟩
      simpa [votes,Work.pending,Link.ids] using parts.length_eq
  · rename_i l
    have inside : HasEntry es ⟨Φ,.name l⟩ := ⟨_,List.mem_of_getElem? get,rfl⟩
    obtain ⟨scope,expr⟩ := place
    obtain ⟨inst,read,hinst⟩ := spec_imp_exists (gv_frame_instance scope)
    have step := input.total.1.2 _ _ get
    cases step with
    | «name» hd hm hit =>
      cases expr with
      | @«name» _ u _ form label =>
        have child := name_entry input.total inside hd hm
        obtain ⟨q,hq,call⟩ := ops.reads state input hinst label hd hm child
        obtain ⟨id,lookup,key⟩ := locate_entry input hq child
        obtain ⟨ws,fit,s,d,paidEdge⟩ := ops.edge reg input.total.1.1 key owner
          (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) (few _)) active paid
        simp only [Votes.exclude_at,hd,Option.bind_some,hm,Option.map_some,vec_index_ok raw,
          vec_index_ok form,read,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,lookup]
        rcases paidEdge with ⟨save,rows,same,here,pass⟩ | ⟨reason,save,stop⟩
        · simp only [save,uncurry,bind_ok,spec_ok]
          exact ⟨rfl,WorldEnded.granted fit here pass rfl,fun _ => ⟨rows,.inl ⟨same,rfl⟩⟩⟩
        · simp only [save,uncurry,bind_ok,spec_ok]
          exact ⟨rfl,WorldEnded.stopped paid fit stop rfl,by nofun⟩
  · exact ops.choose input get raw place free flags reg size few active paid
  · contradiction

end Lemma.Ir.Execution.Conditions
