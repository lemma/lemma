module
public import Proofs.Query.ConditionGateCall
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks QueryRequired PatternWitness.Work PlanRoom

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π : Place}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word parent slot : Usize} {bound : Nat}
  {users : Rows} {v : Votes} {row : outcome.Entry} {node : ir.program.Node}
  {split : query.conditions.Split}

open PatternWitness
variable [DecidableEq Place] {e : Entry} {Φ : Frame}
  {base aligned : Place → Bool} {b : Bool}

def Built (places : List Place) (v : Votes) (users : Rows) (i : Usize) (y : Place)
    (rule : Gate) (dst : Votes) :=
  Registered places dst ((edges rule.inputs).foldl (link y) users) ∧
  dst.left = if Work.pending [] rule.inputs - rule.slack = 2 then v.left.set i 2#usize else v.left

theorem any_built {ps : List Place} :
    Built (es.map Entry.place) v users parent π (.any ps) =
      fun dst => Registered (es.map Entry.place) dst (ps.foldl (link π) users) ∧ dst.left = v.left := by
  cases ps with
  | nil => rfl
  | cons a xs =>
    have count : ∀ l : List Place, Work.pending [] (some l) = l.length := by
      intro l
      simp [Work.pending]
    funext dst
    simp [Built,Gate.any,count,edges]

theorem name_gate (input : QueryInputs ctx h c memo es root π)
    {l : Nat} {result : Outcome} {reads : List Place}
    (get : es[parent.val]? = some ⟨⟨Φ,.name l⟩,result,reads⟩)
    (raw : memo.entries.val[parent.val]? = some row)
    (place : PlaceRep ctx.program.exprs.nodes.val h row.place ⟨Φ,.name l⟩)
    (off : base ⟨Φ,.name l⟩ = false) (reg : Registered (es.map Entry.place) v users)
    (slots : SlotsAt Usize host m live word) (width : m.bits = Usize.numBits)
    (small : ∀ q, (users q).length < bound) (room : bound + 2 ≤ Usize.max)
    (bytes : bound * word.val < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    Votes.gate (plan.typing.Slot.Blanket _ host) (cells.FrameBuffer.Blanket host)
        v ctx h memo parent split state ⦃ r =>
      Applied m live prior (Built (es.map Entry.place) v users parent ⟨Φ,.name l⟩
        (gate c.prog base aligned b ⟨Φ,.name l⟩)) h r ⦄ := by
  have inside : HasEntry es ⟨Φ,.name l⟩ := ⟨_,List.mem_of_getElem? get,rfl⟩
  have owner : (es.map Entry.place)[parent.val]? = some ⟨Φ,.name l⟩ := by simp [get]
  obtain ⟨scope,expr⟩ := place
  dsimp only at expr scope
  obtain ⟨inst,read,hinst⟩ := spec_imp_exists (gv_frame_instance scope)
  have step := input.total.1.2 _ _ get
  cases step with
  | «name» hd hm hit =>
    cases expr with
    | @«name» _ u _ form label =>
      have child := name_entry input.total inside hd hm
      obtain ⟨q,hq,call⟩ := named input hinst label hd hm child host state
      obtain ⟨id,lookup,key⟩ := locate_entry input hq child
      obtain ⟨ws,fit,s,d,paidEdge⟩ := edge_step reg input.total.1.1 key owner slots width
        (small _) room bytes active paid
      unfold Votes.gate
      simp only [gate,off,Bool.false_eq_true,↓reduceIte,hd,Option.bind_some,hm,any_built,
        List.foldl_cons,List.foldl_nil,vec_index_ok raw,vec_index_ok form,read,call,
        uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,lookup]
      rcases paidEdge with ⟨save,rows,same,here,pass⟩ | ⟨reason,save,stop⟩
      · simp only [save,uncurry,bind_ok,spec_ok]
        exact ⟨rfl,WorldEnded.granted fit here pass rfl,fun _ => ⟨rows,same⟩⟩
      · simp only [save,uncurry,bind_ok,spec_ok]
        exact ⟨rfl,WorldEnded.stopped paid fit stop rfl,by nofun⟩

def FlagsFor (places : List Place) (flags : List Bool) (f : Place → Bool) :=
  ∀ (i : Nat) (q : Place), places[i]? = some q → flags[i]? = some (f q)

theorem choose_gate (input : QueryInputs ctx h c memo es root π)
    {test yes no : Expr} {ty : Ty} {result : Outcome} {reads : List Place}
    (get : es[parent.val]? = some ⟨⟨Φ,.choose no [(test,yes)] ty⟩,result,reads⟩)
    (raw : memo.entries.val[parent.val]? = some row)
    (place : PlaceRep ctx.program.exprs.nodes.val h row.place ⟨Φ,.choose no [(test,yes)] ty⟩)
    (off : base ⟨Φ,.choose no [(test,yes)] ty⟩ = false)
    (flags : FlagsFor (es.map Entry.place) split.same.val aligned)
    (reg : Registered (es.map Entry.place) v users)
    (size : v.left.val.length = (es.map Entry.place).length)
    (slots : SlotsAt Usize host m live word) (width : m.bits = Usize.numBits)
    (small : ∀ q, (users q).length + 4 ≤ bound) (room : bound + 2 ≤ Usize.max)
    (bytes : bound * word.val < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    Votes.gate (plan.typing.Slot.Blanket _ host) (cells.FrameBuffer.Blanket host)
        v ctx h memo parent split state ⦃ r =>
      Applied m live prior (Built (es.map Entry.place) v users parent ⟨Φ,.choose no [(test,yes)] ty⟩
        (gate c.prog base aligned split.value ⟨Φ,.choose no [(test,yes)] ty⟩)) h r ⦄ := by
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
      unfold Votes.gate
      simp only [gate,off,Bool.false_eq_true,↓reduceIte,vec_index_ok raw,vec_index_ok form,len,
        vec_index_ok first,rt,ry,rd,bind_ok,slice_index_ok (flags _ _ kt)]
      cases same : aligned ⟨Φ,test⟩ with
      | false =>
        obtain ⟨⟨r,dst,t⟩,call,post⟩ := spec_imp_exists
          (choice reg input.total.1.1 kt owner ky kd none size slots width small room bytes active paid)
        simp only [Bool.false_eq_true,↓reduceIte,call,uncurry,bind_ok,spec_ok]
        exact ⟨rfl,post⟩
      | true =>
        obtain ⟨⟨r,dst,t⟩,call,post⟩ := spec_imp_exists
          (choice reg input.total.1.1 kt owner ky kd (some split.value) size slots width small room bytes active paid)
        simp only [↓reduceIte,call,uncurry,bind_ok,spec_ok]
        exact ⟨rfl,post⟩

end Lemma.Ir.Execution.Conditions
