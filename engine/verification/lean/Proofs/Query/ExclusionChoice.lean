module
public import Proofs.Query.ExclusionGate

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

theorem dormant_exclusion {places : List Place} {y : Place}
    (reg : Registered places v users) (active : live state prior) (paid : Passed m prior) :
    Applied m live prior (ExcludedAt places v users parent y none) h (.Ok (),v,h,state) :=
  ⟨rfl,WorldEnded.granted (writes := []) (by simp [Addressable]) (by simpa using active)
    (by simpa using paid) rfl,fun _ => ⟨reg,.inl ⟨rfl,rfl⟩⟩⟩

set_option maxHeartbeats 950000 in
theorem VoteWrites.choose (ops : VoteWrites put frame m live bound)
    (input : QueryInputs ctx h c memo es root π)
    {test yes no : Expr} {ty : Ty} {result : Outcome} {reads : List Place}
    (get : es[parent.val]? = some ⟨⟨Φ,.choose no [(test,yes)] ty⟩,result,reads⟩)
    (raw : memo.entries.val[parent.val]? = some row)
    (place : PlaceRep ctx.program.exprs.nodes.val h row.place ⟨Φ,.choose no [(test,yes)] ty⟩)
    (free : FlagsFor (es.map Entry.place) cut.free.val (fun q => !has q))
    (flags : FlagsFor (es.map Entry.place) cut.same.val (facts.aligned g))
    (reg : Registered (es.map Entry.place) v users)
    (size : v.left.val.length = (es.map Entry.place).length)
    (small : ∀ q, (users q).length + 4 ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    Votes.exclude_at put frame v ctx h memo parent cut state ⦃ r =>
      Applied m live prior (ExcludedAt (es.map Entry.place) v users parent
        ⟨Φ,.choose no [(test,yes)] ty⟩
        (if has ⟨Φ,test⟩ then none else
          if facts.aligned g ⟨Φ,test⟩ then some [⟨Φ,if cut.value then yes else no⟩]
          else some [⟨Φ,yes⟩,⟨Φ,no⟩])) h r ⦄ := by
  have inside : HasEntry es ⟨Φ,.choose no [(test,yes)] ty⟩ := ⟨_,List.mem_of_getElem? get,rfl⟩
  have owner : (es.map Entry.place)[parent.val]? = some ⟨Φ,.choose no [(test,yes)] ty⟩ := by simp [get]
  obtain ⟨scope,expr⟩ := place
  dsimp only at expr scope
  cases expr with
  | @choose _ d bs _ _ _ _ form hd branches _ =>
    have len : bs.len = 1#usize := by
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
      obtain ⟨iy,ry,ky⟩ := locate_entry input (p := ⟨row.place.frame,arm.value⟩)
        (ρ := ⟨Φ,yes⟩) ⟨scope,hy⟩ (part_entry input.total inside
          (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))
      obtain ⟨id,rd,kd⟩ := locate_entry input (p := ⟨row.place.frame,d⟩)
        (ρ := ⟨Φ,no⟩) ⟨scope,hd⟩ (part_entry input.total inside
          (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))
      simp only [Votes.exclude_at,vec_index_ok raw,vec_index_ok form,len,
        vec_index_ok first,rt,bind_ok,slice_index_ok (free _ _ kt)]
      cases empty : has ⟨Φ,test⟩
      case true =>
        simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,spec_ok]
        exact dormant_exclusion reg active paid
      simp only [Bool.not_false,Bool.false_eq_true,↓reduceIte,ry,rd,bind_ok,
        slice_index_ok (flags _ _ kt)]
      cases same : facts.aligned g ⟨Φ,test⟩ with
      | true =>
        have one : ∀ {i : Usize} {x : Place}, (es.map Entry.place)[i.val]? = some x →
            ∃ writes, Addressable m.bits writes ∧ ∃ next dst,
              (Votes.edge put v i parent state = ok (.Ok (),dst,next) ∧
                Registered (es.map Entry.place) dst (link ⟨Φ,.choose no [(test,yes)] ty⟩ users x) ∧
                dst.left = v.left ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
              ∃ reason, Votes.edge put v i parent state = ok (.Err reason,dst,next) ∧
                GrowthStop m (prior ++ writes) reason :=
          fun {_ x} key => ops.edge reg input.total.1.1 key owner (by have := small x; omega) active paid
        cases cut.value
        · obtain ⟨ws,fit,s,d,⟨call,rows,eq,here,pass⟩ | ⟨reason,call,stop⟩⟩ := one kd
          · simp only [Bool.false_eq_true,↓reduceIte,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
            exact ⟨rfl,WorldEnded.granted fit here pass rfl,fun _ => ⟨rows,.inl ⟨eq,rfl⟩⟩⟩
          · simp only [Bool.false_eq_true,↓reduceIte,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
            exact ⟨rfl,WorldEnded.stopped paid fit stop rfl,by nofun⟩
        · obtain ⟨ws,fit,s,d,⟨call,rows,eq,here,pass⟩ | ⟨reason,call,stop⟩⟩ := one ky
          · simp only [↓reduceIte,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
            exact ⟨rfl,WorldEnded.granted fit here pass rfl,fun _ => ⟨rows,.inl ⟨eq,rfl⟩⟩⟩
          · simp only [↓reduceIte,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
            exact ⟨rfl,WorldEnded.stopped paid fit stop rfl,by nofun⟩
      | false =>
        have cap : parent.val < v.left.val.length := by
          rw [size]
          exact (List.getElem?_eq_some_iff.mp owner).1
        obtain ⟨xs,fit,s,d,⟨call,rows,eq,here,pass⟩ | ⟨reason,call,stop⟩⟩ :=
          ops.edge (v := {v with left := v.left.set parent 2#usize}) reg input.total.1.1 ky owner
            (by have := small ⟨Φ,yes⟩; omega) active paid
        case inr =>
          simp only [Bool.false_eq_true,↓reduceIte,vec_index_mut_ok (List.getElem?_eq_getElem cap),
            uncurry,bind_ok,call,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
          exact ⟨rfl,WorldEnded.stopped paid fit stop rfl,by nofun⟩
        obtain ⟨ys,space,t,out,⟨save,next,same,alive,grants⟩ | ⟨reason,save,stop⟩⟩ :=
          ops.edge rows input.total.1.1 kd owner (by
            have := link_bound (bound := 3) (y := ⟨Φ,.choose no [(test,yes)] ty⟩) (x := ⟨Φ,yes⟩) small ⟨Φ,no⟩
            omega) here pass
        · simp only [Bool.false_eq_true,↓reduceIte,vec_index_mut_ok (List.getElem?_eq_getElem cap),
            uncurry,bind_ok,call,save,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
          exact ⟨rfl,(WorldEnded.granted space alive grants rfl).prepend fit paid,
            fun _ => ⟨next,.inr ⟨2#usize,same.trans eq,rfl⟩⟩⟩
        · simp only [Bool.false_eq_true,↓reduceIte,vec_index_mut_ok (List.getElem?_eq_getElem cap),
            uncurry,bind_ok,call,save,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
          exact ⟨rfl,(WorldEnded.stopped pass space stop rfl).prepend fit paid,by nofun⟩

end Lemma.Ir.Execution.Conditions
